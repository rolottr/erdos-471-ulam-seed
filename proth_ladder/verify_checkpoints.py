#!/usr/bin/env python3
"""Check all saved proofs and independently regenerate selected intervals."""
import argparse
import hashlib
import random
import re
import sys
from math import gcd, prod
from pathlib import Path

LOW, HIGH = 415 * 10**18, 10**27
WIDTH = 4 * 10**18
STEP = WIDTH - 20000
R = list(map(int, Path(__file__).with_name("residues.inc").read_text().split(",")))
PRIMES = [q for q in range(2, 2001) if all(q % i for i in range(2, int(q**.5)+1))]
SIEVE = prod(PRIMES)
BASES = [q for q in PRIMES if q <= 199]


def check(ok, *info):
    if not ok:
        raise ValueError(info)


def modulus(r):
    return 39 if r % 3 == 2 else 51


def cover():
    a = {r for r in range(39) if r % 3 == 2 and r % 13}
    b = {r for r in range(51) if r % 3 == 1 and r % 17}
    check(len(a) == 12 and len(b) == 16 and len(R) == 28 and set(R) == a | b)
    units = {n for n in range(663) if gcd(n, 663) == 1}
    check(len(units) == 384)
    for n in units:
        family, p, q = (a, 13, 3) if n % 3 == 1 else (b, 3, 17)
        matches = [r for r in family if (n-r-13) % p == 0 and (n-r-17) % q == 0]
        check(len(matches) == 1 and modulus(matches[0]) == p*q, n)
    print("PASS 12 mod 39 and 16 mod 51 cover all 384 units mod 663")


def prove(x, r):
    p, m, k, a = x
    check(LOW-WIDTH < p < HIGH+STEP and p % modulus(r) == r and 1 <= m < 90
          and 0 < k < 2**64 and k % 2 and (k << m)+1 == p and 2 <= a <= 199, x)
    check(k < 1 << m and pow(a, (p-1)//2, p) == p-1, x)


def successor(prev, r):
    # The lowest possible exponent throughout the window suffices.
    # Test the strict Proth bound after removing every factor of two.
    m0 = (prev.bit_length()+1)//2
    unit = 1 << m0
    q = modulus(r)
    k0 = (r-1)*pow(unit, -1, q) % q
    t = (prev+STEP-1)//unit
    t -= (t-k0) % q
    while t*unit+1 > prev:
        p = t*unit+1
        t -= q
        if gcd(SIEVE, p) != 1:
            continue
        m = ((p-1) & -(p-1)).bit_length()-1
        k = (p-1) >> m
        if k >= 1 << m:
            continue
        for a in BASES:
            v = pow(a, (p-1)//2, p)
            if v == p-1:
                return p, m, k, a
            if v != 1:
                break
    raise ValueError(("empty Proth interval", prev, r))


def samples():
    rows = [line.split() for line in sys.stdin]
    check(len(rows) == 1024)
    for i, row in enumerate(rows):
        r = R[i % len(R)]
        prev, *x = map(int, row)
        check(prev == LOW+(HIGH-STEP-LOW)*i//1023)
        prove(x, r)
        check(tuple(x) == successor(prev, r), i, x)
    print("PASS Python pow, canonical search at 1024 heights across all 28 classes")


def encode(x):
    return b"".join(v.to_bytes(16, "little") for v in x)


def is_hash(s):
    return re.fullmatch("[a-f0-9]{64}", s)


def summaries(directory):
    header, *rows = (directory / "summary.tsv").read_text().splitlines()
    check(header.split("\t") == "r first_p last_p count min_gap max_gap exceptions sha256".split())
    fields = [line.split("\t") for line in rows]
    check([int(row[0]) for row in fields] == sorted(R), "summary class list")
    return {int(row[0]): row for row in fields}


def load(directory, r, mode, table):
    path = directory / f"class_{r}"
    if table is None:
        fields = path.with_suffix(".summary").read_text().split()
        check(path.with_suffix(".exceptions.tsv").read_bytes() == b"")
    else:
        fields = table[r]
        path = directory / "checkpoints" / path.name
    sid, first, last, count, low, high, nex = map(int, fields[:-1])
    check(sid == r and 0 < low <= high <= STEP and count > 1)
    base = HIGH*9//10 if mode == "calibration" else LOW-WIDTH
    check(base < first <= base+STEP and (count-1)*low <= last-first <= (count-1)*high)
    if mode == "production":
        check(HIGH <= last < HIGH+STEP)
    if mode == "small":
        check(count == 100)
    check(nex == 0)
    points = {}
    stride = 20 if mode == "small" else 10**6
    expected = set(range(0, count, stride)) | {count-1}
    if mode == "calibration":
        expected.add(1000)
    for line in path.with_suffix(".checkpoints.tsv").read_text().splitlines():
        idx, p, m, k, a, running, state, block = line.split("\t")
        i = int(idx)
        x = tuple(map(int, (p, m, k, a)))
        check(i in expected and i not in points and all(map(is_hash, (running, state, block))))
        prove(x, r)
        if not i:
            check(first == x[0] and x == successor(base, r))
            check(hashlib.sha256(encode(x)).hexdigest() == running == block)
        else:
            j = next(reversed(points))
            check(j < i and (i-j)*low <= x[0]-points[j][0][0] <= (i-j)*high)
            if mode == "production" and i != count-1:
                check(x[0] < HIGH)
        points[i] = (x, running, block)
    check(set(points) == expected and points[count-1][1] == fields[-1])
    check(points[count-1][0][0] == last)
    return points, (low, high)


def replay(r, data, intervals, full):
    points, bounds = data
    h = hashlib.sha256(encode(points[0][0]))
    low, high = STEP, 0
    for left, right in intervals:
        block = hashlib.sha256()
        x = points[left][0]
        for i in range(left+1, right+1):
            prev = x[0]
            x = successor(prev, r)
            gap = x[0]-prev
            check(0 < gap <= STEP and x[0] % modulus(r) == r and x[2] < 1 << x[1])
            low, high = min(low, gap), max(high, gap)
            block.update(encode(x))
            h.update(encode(x))
        check(x == points[right][0] and block.hexdigest() == points[right][2], r, right)
        if full or left == 0:
            check(h.hexdigest() == points[right][1])
    if full:
        check(bounds == (low, high))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=Path(__file__).resolve().parent)
    parser.add_argument("--mode", choices=["small", "calibration", "production"], default="production")
    parser.add_argument("--samples", action="store_true")
    parser.add_argument("--cover", action="store_true")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--segments", type=int, default=0)
    parser.add_argument("--seed", type=int, default=471)
    args = parser.parse_args()
    cover()
    if args.samples:
        samples()
        return
    if args.cover:
        return
    residues = R if args.mode == "production" else R[:16 if args.mode == "calibration" else 1]
    table = summaries(args.directory) if (args.directory / "summary.tsv").exists() else None
    if table is not None:
        check(args.mode == "production")
        files = {f.name for f in (args.directory / "checkpoints").glob("class_*.checkpoints.tsv")}
        check(files == {f"class_{r}.checkpoints.tsv" for r in R})
    data = {r: load(args.directory, r, args.mode, table) for r in residues}
    intervals = [(r, i, j) for r, (points, _) in data.items()
                 for i, j in zip(points, list(points)[1:])]
    print("PASS", len(intervals)+len(data), "checkpoints in", len(data), "classes", flush=True)
    if args.mode == "production" and table is None:
        actual = (args.directory/"exceptions.tsv").read_bytes()
        check(actual == b"".join((args.directory/f"class_{r}.exceptions.tsv").read_bytes() for r in R))
    if args.full:
        for r in residues:
            replay(r, data[r], [(i, j) for c, i, j in intervals if c == r], True)
        print("PASS full replay")
    else:
        chosen = random.Random(args.seed).sample(intervals, args.segments)
        if args.mode == "calibration":
            chosen += [(r, 0, 1000) for r in residues]
        for r, i, j in chosen:
            replay(r, data[r], [(i, j)], False)
            print("PASS segment", r, i, j)


if __name__ == "__main__":
    main()
