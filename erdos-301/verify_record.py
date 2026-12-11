#!/usr/bin/env python3
"""
Independent exact rational-arithmetic verifier for Erdős Problem #301 divisor-block upper bound.
Verifies:
  1. Every witness subset W_M(d) is strictly valid (no 1/a = sum_{i>=2} 1/b_i).
  2. Exact profile completeness across M in {10080, 110880, 131040, 720720}.
  3. Exact rational computation of delta_1441440 = 55/252, W_1441440 = 157701/160160,
     and C_1441440 = 192041/244608 (~0.78509697).
"""
import math
import re
import bisect
from fractions import Fraction
from pathlib import Path

def get_divisors(n):
    divs = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            divs.append(i)
            if i * i != n:
                divs.append(n // i)
        i += 1
    divs.sort()
    return divs

def factorize(n):
    fac = {}
    d = 2
    t = n
    while d * d <= t:
        while t % d == 0:
            fac[d] = fac.get(d, 0) + 1
            t //= d
        d += 1
    if t > 1:
        fac[t] = fac.get(t, 0) + 1
    return fac

def exact_delta(M):
    res = Fraction(1, 1)
    for p, e in factorize(M).items():
        res *= Fraction(p - 1, p) / (1 - Fraction(1, p ** (e + 1)))
    return res

def verify_witness_exact(M, d_max, witness):
    assert len(witness) == len(set(witness)), "Duplicate in witness"
    for x in witness:
        assert 1 <= x <= d_max and M % x == 0, f"Invalid element {x} for M={M}, d_max={d_max}"
    sd = sorted(witness)
    L = 1
    for x in sd:
        L = math.lcm(L, x)
    ws = [L // x for x in sd]
    max_w = ws[0]
    mask = (1 << (max_w + 1)) - 1
    dp = 1
    for x, w in zip(reversed(sd), reversed(ws)):
        if (dp >> w) & 1:
            return False, f"Violation: 1/{x} is a sum of >=2 larger denominators in witness"
        dp = (dp | (dp << w)) & mask
    return True, "OK"

def parse_profile_file(path):
    prof = {}
    wits = {}
    wit_re = re.compile(r"WIT=\[([0-9,]+)\]")
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line.startswith("PROF "):
                continue
            parts = line.split()
            d, F, h = int(parts[1]), int(parts[2]), int(parts[3])
            prof[d] = (F, h)
            m = wit_re.search(line)
            if m:
                wits[d] = [int(x) for x in m.group(1).split(",")]
    return prof, wits

def compute_bound_exact(target_M, profiles_h):
    all_m = get_divisors(target_M)
    divs_of = {m: get_divisors(m) for m in all_m}
    h_arr = {}
    for m in all_m:
        ds = divs_of[m]
        arr = [0] * len(ds)
        ex = profiles_h.get(m, {})
        fac = factorize(m)
        splits = []
        for p, e in fac.items():
            m0 = m // (p ** e)
            for a in range(1, e + 1):
                splits.append(((p ** (a - 1)) * m0, (p ** (e - a)) * m0, p ** a))
        best = 0
        for idx, d in enumerate(ds):
            val = best
            if d in ex and ex[d] > val:
                val = ex[d]
            for m1, m2, shift in splits:
                ds1 = divs_of[m1]
                i1 = bisect.bisect_right(ds1, d) - 1
                v1 = h_arr[m1][i1] if i1 >= 0 else 0
                t2 = d // shift
                if t2 >= 1:
                    ds2 = divs_of[m2]
                    i2 = bisect.bisect_right(ds2, t2) - 1
                    v2 = h_arr[m2][i2] if i2 >= 0 else 0
                else:
                    v2 = 0
                if v1 + v2 > val:
                    val = v1 + v2
            arr[idx] = val
            best = val
        h_arr[m] = arr

    ds = divs_of[target_M]
    arr = h_arr[target_M]
    W = Fraction(0, 1)
    prev = 0
    jumps = []
    for d, h in zip(ds, arr):
        if h > prev:
            W += Fraction(h - prev, d)
            jumps.append((d, h - prev, h))
            prev = h
    delM = exact_delta(target_M)
    C = Fraction(1, 1) - delM * W
    return C, delM, W, jumps

def main():
    base = Path(__file__).resolve().parent / "profiles"
    required = [
        (10080, 10080, base / "verif_10080.txt"),
        (110880, 180, base / "verif_110880.txt"),
        (131040, 234, base / "verif_131040.txt"),
        (720720, 91, base / "verif_720720.txt"),
    ]
    profiles_h = {}
    for M, max_d, p in required:
        prof, wits = parse_profile_file(p)
        ds = [d for d in get_divisors(M) if d <= max_d]
        for idx, d in enumerate(ds):
            assert d in prof, f"Missing d={d} in {p}"
            F, h = prof[d]
            assert F + h == idx + 1, f"Inconsistent F+h for M={M}, d={d}"
        profiles_h[M] = {d: prof[d][1] for d in ds}

        wit_ok = 0
        for d, w in wits.items():
            if d <= max_d:
                ok, msg = verify_witness_exact(M, d, w)
                assert ok, f"Witness failed M={M} d={d}: {msg}"
                assert len(w) == prof[d][0], f"Witness size mismatch M={M} d={d}"
                wit_ok += 1
        print(f"M={M:>7d} (d<={max_d:>5d}, K={len(ds):>2d}): VERIFIED, {wit_ok} witnesses checked")

    C, delM, W, jumps = compute_bound_exact(1441440, profiles_h)
    assert delM == Fraction(55, 252)
    assert W == Fraction(157701, 160160)
    assert C == Fraction(192041, 244608)
    print(f"\nTarget M = 1441440 (2^5 * 3^2 * 5 * 7 * 11 * 13):")
    print(f"  delta_1441440 = {delM} = {float(delM):.12f}")
    print(f"  W_1441440     = {W} = {float(W):.12f}")
    print(f"  C_1441440     = {C} = {float(C):.12f}")
    print(f"  Total jump points = {len(jumps)}, final h_lb(1441440) = {jumps[-1][2]}")

if __name__ == "__main__":
    main()
