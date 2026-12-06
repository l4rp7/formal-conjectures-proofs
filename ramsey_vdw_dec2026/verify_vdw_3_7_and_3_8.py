#!/usr/bin/env python3
"""
Dual Independent + Official leaps-in-bounds Verifier for:
  - van-der-waerden-3-7 >= 70361 (prior record: 48812, SAT@Delft 2011)
  - van-der-waerden-3-8 >= 494286 (prior record: 238401, Herwig et al. 2007)

Author: Shlok Bendkule (l4rp7) | ORCID: 0009-0004-8376-4387
Date: 2026-12-05
"""
import hashlib
import lzma
import os
import time


# --- Verifier A: Exact official leaps-in-bounds bitmask verifier ---
# Verbatim logic from daniel-munro/leaps-in-bounds: scripts/certificates/families/van_der_waerden.py
def has_monochromatic_ap_official(colors: str, k: int) -> bool:
    n = len(colors)
    for color in set(colors):
        mask = sum(1 << i for i, c in enumerate(colors) if c == color)
        for d in range(1, (n - 1) // (k - 1) + 1):
            ap_starts = mask
            for i in range(1, k):
                ap_starts &= mask >> (i * d)
                if not ap_starts:
                    break
            if ap_starts:
                return True
    return False


# --- Verifier B: Independent reversed-bit verifier ---
def verify_independent_python(colors: str, r: int, k: int, expected_val: int) -> bool:
    if len(colors) != expected_val - 1:
        raise AssertionError(f"Length {len(colors)} != {expected_val - 1}")
    allowed = {str(i) for i in range(r)}
    if not set(colors).issubset(allowed):
        raise AssertionError(f"Invalid characters: {set(colors) - allowed}")
    rev = colors[::-1]
    n = len(rev)
    for c in sorted(allowed):
        bits = int("".join("1" if ch == c else "0" for ch in rev), 2)
        for d in range(1, (n - 1) // (k - 1) + 1):
            m = bits
            shift = d
            for _ in range(1, k):
                m &= (bits >> shift)
                if not m:
                    break
                shift += d
            if m:
                return False
    return True


def check_file(path: str, r: int, k: int, expected_val: int) -> None:
    if path.endswith(".xz"):
        with lzma.open(path, "rt", encoding="utf-8") as f:
            raw = f.read()
    else:
        with open(path, "r", encoding="utf-8") as f:
            raw = f.read()
    colors = "".join(ch for ch in raw if not ch.isspace())
    sha = hashlib.sha256(colors.encode("ascii")).hexdigest()
    print(f"\n=== Verifying {os.path.basename(path)} ===")
    print(f"Claim: W({r}, {k}) >= {expected_val} (coloring length = {len(colors)}, SHA-256 = {sha[:16]}...)")

    t0 = time.time()
    bad_official = has_monochromatic_ap_official(colors, k)
    t1 = time.time()
    print(f"  [Official leaps-in-bounds verifier] has_monochromatic_ap = {bad_official} ({t1 - t0:.2f}s)")
    assert not bad_official, "FAILED official verifier!"

    t2 = time.time()
    ok_indep = verify_independent_python(colors, r, k, expected_val)
    t3 = time.time()
    print(f"  [Independent reversed-bit verifier] valid = {ok_indep} ({t3 - t2:.2f}s)")
    assert ok_indep, "FAILED independent verifier!"
    print(f"  PASS: W({r}, {k}) >= {expected_val} verified by BOTH verifiers!")


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    check_file(os.path.join(here, "van-der-waerden-3-7-lower-70361.txt.xz"), 3, 7, 70361)
    check_file(os.path.join(here, "van-der-waerden-3-8-lower-494286.txt.xz"), 3, 8, 494286)
