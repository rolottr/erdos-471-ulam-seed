#!/usr/bin/env python3
"""Check v0.3.0 commitments, then replay selected windows with Python integers."""
import argparse
import hashlib
import math
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "proth_ladder"
EXPECTED = DATA / "manifests"
LOW, HIGH, D = 415 * 10**18, 10**27, 4 * 10**18
STEP = D - 20000
STRIDE, WINDOW = 10**6, 128
CLASSES = sorted((r, q) for q, a in [(39, 2), (51, 1)]
                 for r in range(q) if r % 3 == a and math.gcd(r, q) == 1)
PRIMES = [q for q in range(2, 2001) if all(q % i for i in range(2, math.isqrt(q)+1))]
PRODUCT = math.prod(PRIMES)
BASES = [a for a in PRIMES if a <= 199]

# Bytes at 820939554ddb7dfa7fc25964deaabd519e7e3eb3. In particular
# h_proth_ladder quantifies over all integers in the open interval.
PINS = {
    "Solution.lean": "542719b3e1b22899cf5fefe523106208a3cee4ba57d72c859ca0ffb3c3a69389",
    "Erdos471/ProthCover.lean": "70c6652fadd56890e43cdaf233677662a0a5cdf8947b003988e5f32dab97d400",
    "Challenge.lean": "014110f143ac5f0cd9446a719f1f1906550c182ce9b39e1e1ebebe81d0be2ba6",
    "proth_ladder/summary.tsv": "3f7d7e4df013bc74eb68d8bd357ba864d322fe11b2030ab59479f85f8f4800db",
    "proth_ladder/residues.inc": "70452d6186ef848e7dace90f42cafd1b28831f406f076fb8851a0ccce7c10da0",
    "proth_ladder/verify_checkpoints.py": "9eca0cb4ab8b0519797cfaafe619f30f31397ecb058bd3e8b11bde13ce22f085",
}
CHECKPOINTS = "7ae5dcf22588a7cae8f8510507723ed41cb02fd5ec04a74537b396bf38dc2104"


class Violation(ValueError):
    pass


def require(ok, *info):
    if not ok:
        raise Violation(" ".join(map(str, info)))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(x):
    return b"".join(v.to_bytes(16, "little") for v in x)


def prove(x, cls):
    p, m, k, a = x
    r, q = cls
    require(LOW-D < p < HIGH+STEP and p % q == r and 35 <= m < 90 and
            0 < k < 2**m and k % 2 == 1 and p == k * 2**m + 1 and
            a in BASES and pow(a, k << (m-1), p) == p-1, "Proth witness", cls, x)


def successor(prev, cls):
    """Enumerate the lattice directly. No Montgomery or reciprocity code."""
    r, q = cls
    unit = 1 << ((prev.bit_length()+1)//2)
    t = (prev+STEP-1)//unit
    t -= (t - (r-1)*pow(unit, -1, q)) % q
    for v in range(t, (prev-1)//unit, -q):
        p = v*unit + 1
        if math.gcd(p, PRODUCT) != 1:
            continue
        m = ((p-1) & (1-p)).bit_length()-1
        k = (p-1) >> m
        if k >= 1 << m:
            continue
        for a in BASES:
            value = pow(a, (p-1)//2, p)
            if value == p-1:
                return p, m, k, a
            if value != 1:
                break
    raise Violation(f"no successor above {prev} in {cls}")


def replay(segment):
    cls, i, x, j, last, expected = segment
    block = hashlib.sha256()
    for _ in range(i, j):
        prev = x[0]
        x = successor(prev, cls)
        require(0 < x[0]-prev <= STEP and x[0] % cls[1] == cls[0], "gap/residue", cls, i)
        block.update(encode(x))
    require(x == last and block.hexdigest() == expected, "replay", cls, i, j)


def checkpoint(row, cls, index):
    i, p, m, k, a, prefix, state, block = row.decode("ascii").strip().split("\t")
    x = tuple(map(int, (p, m, k, a)))
    require(int(i) == index and len(prefix) == len(state) == len(block) == 64, "checkpoint", i)
    prove(x, cls)
    return x, prefix, block


def span(i, x, j, y, minimum, maximum):
    require(i <= j and (j-i)*minimum <= y[0]-x[0] <= (j-i)*maximum and
            (i < j or x == y), "distance", i, j)


def verify_shard(sid, row, cp, audits):
    cls = CLASSES[sid]
    r, first, last, count, minimum, maximum, exceptions, digest = row.decode().split()
    count, minimum, maximum = map(int, (count, minimum, maximum))
    require(int(r) == cls[0] and exceptions == "0" and 0 < minimum <= maximum <= STEP,
            "summary", sid)
    indices = sorted(set(range(0, count, STRIDE)) | {count-1})
    require(len(cp) == len(audits) == len(indices), "row count", sid)
    chain = "0"*64
    clips, segments = [], []
    for j, cp_line, audit_line in zip(indices, cp, audits):
        x, prefix, block = checkpoint(cp_line, cls, j)
        index, claimed, *fields = audit_line.decode("ascii").rstrip("\n").split("\t")
        payload = "\t".join(fields)
        chain = sha((chain+"\n").encode() + cp_line + (payload+"\n").encode())
        require(index == str(j) and claimed == chain, "chain", sid, j)
        if not j:
            require(not fields and x == successor(LOW-D, cls) and x[0] == int(first)
                    and LOW-D < x[0] <= LOW-20000 and prefix == block == sha(encode(x)),
                    "origin", sid)
        else:
            span(i, prev, j, x, minimum, maximum)
            segments.append((cls, i, prev, j, x, block))
            require(len(fields) == 11, "audit length", sid, j)
            n = min(STRIDE, (HIGH-prev[0]+STEP-1)//STEP)
            size = min(WINDOW, n)
            left = i + int(old_prefix[:16], 16) % (n-size+1)
            right = left + size
            require(int(fields[0]) == left and int(fields[5]) == right and
                    i <= left < right <= j, "audit position", sid, j)
            start, end = tuple(map(int, fields[1:5])), tuple(map(int, fields[6:10]))
            prove(start, cls)
            prove(end, cls)
            span(i, prev, left, start, minimum, maximum)
            span(left, start, right, end, minimum, maximum)
            span(right, end, j, x, minimum, maximum)
            clips.append((cls, left, start, right, end, fields[10]))
        require((x[0] >= HIGH) == (j == count-1), "crossing", sid, j)
        i, prev, old_prefix = j, x, prefix
    require(x[0] == int(last) and prefix == digest, "last", sid)
    return segments, clips


def verify(results=None):
    for name, digest in PINS.items():
        require(sha((ROOT/name).read_bytes()) == digest, "v0.3.0 pin", name)
    require([r for r, _ in CLASSES] == list(map(int, (DATA/"residues.inc").read_text().split(","))),
            "residues")
    rows = (DATA/"summary.tsv").read_bytes().splitlines(keepends=True)[1:]
    runs = (DATA/"reproduction.tsv").read_text().splitlines()
    require(runs[0].split() == "id residue modulus wall_ns count sha256 chain_tip".split(),
            "reproduction header")
    require(len(rows) == len(CLASSES) == len(runs)-1 == 28, "class count")
    complete, clips = [], []
    original = hashlib.sha256()
    filenames = set()
    for sid, ((r, q), row) in enumerate(zip(CLASSES, rows)):
        cp_name = f"class_{r}.checkpoints.tsv"
        cp = (DATA/"checkpoints"/cp_name).read_bytes()
        original.update(cp)
        audit_name = f"shard_{sid}.audit.tsv"
        audit = (EXPECTED/audit_name).read_bytes()
        files = {cp_name: cp, f"class_{r}.summary": row, audit_name: audit}
        manifest = "".join(f"{sha(v)}  {k}\n" for k, v in files.items()).encode()
        name = f"shard_{sid}.sha256"
        require((EXPECTED/name).read_bytes() == manifest, "manifest", sid)
        files[name] = manifest
        filenames.update(files)
        if results is not None:
            for file, content in files.items():
                require((results/file).read_bytes() == content, "regeneration mismatch", file)
        audit_rows = audit.splitlines()
        segments, samples = verify_shard(sid, row, cp.splitlines(keepends=True), audit_rows)
        index, residue, modulus, ns, count, digest, tip = runs[sid+1].split()
        require((int(index), int(residue), int(modulus)) == (sid, r, q) and int(ns) > 0
                and count == row.decode().split()[3] and digest == row.decode().split()[-1]
                and tip == audit_rows[-1].decode().split()[1], "reproduction row", sid)
        complete.extend(segments)
        clips.extend(samples)
    if results is not None:
        require({f.name for f in results.iterdir()} == filenames, "unexpected artifact set")
    require(original.hexdigest() == CHECKPOINTS, "v0.3.0 checkpoint pin")
    total = sum(int(row.split()[3]) for row in rows)
    require(total == 7041767591 and len(complete) == 7056, "totals")
    print(f"PASS 28 classes, {total} committed rungs, 7084 checkpoints, {len(clips)} audit windows")
    if results is not None:
        print("PASS 28 regenerated shard outputs match all committed bytes")
    return complete, clips


def fast_segment(sid, start):
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"regenerate"
        subprocess.run(["c++", "-std=c++20", "-O3", str(DATA/"regenerate.cpp"), "-o", str(exe)],
                       check=True)
        subprocess.run([str(exe), "--class-id", str(sid), "--dir", str(DATA/"checkpoints"),
                        "--segment", str(start)], check=True)


def control(fault):
    cls = CLASSES[0]
    row = (DATA/"checkpoints"/"class_1.checkpoints.tsv").read_bytes().splitlines()[0]
    if fault:
        fields = row.split(b"\t")
        fields[4] = b"2"  # quadratic residue for this prime
        row = b"\t".join(fields)
    x, _, _ = checkpoint(row, cls, 0)
    require(x == successor(LOW-D, cls), "control origin")


def self_test():
    child = subprocess.run([sys.executable, "-O", __file__, "--fault"], capture_output=True, text=True)
    require(child.returncode == 10 and child.stderr.startswith("VIOLATION: Proth witness"),
            "planted witness was not rejected by the witness check")
    print(child.stderr.strip())
    control(False)
    print("CONTROL_OK")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, help="directory with all 28 regenerated shards")
    parser.add_argument("--samples", type=int, default=0, help="number of short Python replays")
    parser.add_argument("--seed", type=int, default=471)
    parser.add_argument("--python-segments", type=int, default=0, help="random full block replays (slow)")
    parser.add_argument("--segment", nargs=2, type=int, metavar=("CLASS_ID", "START"),
                        help="compile C++20 and replay this entire block from its left checkpoint")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--self-test", action="store_true")
    group.add_argument("--fault", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.fault:
        return control(True)
    if args.self_test:
        return self_test()
    segments, clips = verify(args.results)
    for count, pool, label in [(args.samples, clips, "windows"), (args.python_segments, segments, "blocks")]:
        require(0 <= count <= len(pool), "invalid sample count", count)
        chosen = random.Random(args.seed).sample(pool, count)
        for block in chosen:
            replay(block)
            if label == "blocks":
                print("PASS Python full segment", block[0], block[1], block[3], block[5], flush=True)
        if chosen:
            print("PASS Python", count, label, sum(b[3]-b[1] for b in chosen), "steps, seed", args.seed)
    if args.segment:
        sid, start = args.segment
        require(0 <= sid < 28 and any(s[0] == CLASSES[sid] and s[1] == start for s in segments),
                "unknown segment")
        fast_segment(sid, start)


if __name__ == "__main__":
    try:
        main()
    except Violation as exc:
        print("VIOLATION:", exc, file=sys.stderr)
        sys.exit(10)
