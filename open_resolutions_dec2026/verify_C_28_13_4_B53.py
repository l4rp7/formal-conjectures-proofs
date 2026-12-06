#!/usr/bin/env python3
"""
Independent Exhaustive Verifier for Covering Design C(28, 13, 4) <= 53
Author: Shlok (l4rp7)
Date: December 5, 2026
Prior LJCR Record: C(28, 13, 4) <= 54 (K. Fadlaoui, 2008)
"""

import hashlib
import itertools
import math
import sys
from collections import Counter


def schonheim_bound(v: int, k: int, t: int) -> int:
    val = 1
    for i in range(t - 1, -1, -1):
        val = math.ceil((v - i) * val / (k - i))
    return val


def verify_blocks(blocks, v=28, k=13, t=4):
    seen_blocks = set()
    for idx, b in enumerate(blocks):
        if len(b) != k:
            raise ValueError(f"Block {idx} has size {len(b)}, expected {k}")
        if len(set(b)) != k:
            raise ValueError(f"Block {idx} has duplicate elements: {b}")
        if min(b) < 1 or max(b) > v:
            raise ValueError(f"Block {idx} has out-of-range element: {b}")
        tb = tuple(sorted(b))
        if tb in seen_blocks:
            raise ValueError(f"Duplicate block detected: {tb}")
        seen_blocks.add(tb)

    expected = math.comb(v, t)
    covered = set()
    for b in seen_blocks:
        for sub in itertools.combinations(b, t):
            covered.add(sub)
    uncovered = expected - len(covered)
    return len(seen_blocks), len(covered), expected, uncovered


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "C_28_13_4_B53_blocks.txt"
    with open(path, "rb") as fb:
        sha256 = hashlib.sha256(fb.read()).hexdigest()
    with open(path, "r", encoding="utf-8") as f:
        blocks = [list(map(int, line.split())) for line in f if line.strip() and not line.startswith("#")]

    v, k, t = 28, 13, 4
    lb = schonheim_bound(v, k, t)
    num_blocks, cov_cnt, total_cnt, uncov_cnt = verify_blocks(blocks, v, k, t)

    assert num_blocks == 53, f"Expected 53 blocks, got {num_blocks}"
    assert uncov_cnt == 0, f"FAIL: {uncov_cnt} uncovered 4-subsets!"
    assert num_blocks >= lb, f"Impossible: B < Schonheim bound {lb}"

    # Negative control: delete last block and confirm uncovered > 0
    _, _, _, neg_uncov = verify_blocks(blocks[:-1], v, k, t)
    assert neg_uncov > 0, "Negative control failed!"

    deg = Counter(x for b in blocks for x in b)
    print(f"=== EXHAUSTIVE VERIFICATION PASS ===")
    print(f"Author: Shlok (l4rp7)")
    print(f"Parameters: C({v}, {k}, {t}) <= {num_blocks} (Prior LJCR: 54, K. Fadlaoui 2008)")
    print(f"Schonheim Lower Bound: L({v}, {k}, {t}) = {lb}")
    print(f"Covered {t}-subsets: {cov_cnt} / {total_cnt} (0 uncovered)")
    print(f"Point degree range: min={min(deg.values())}, max={max(deg.values())}")
    print(f"Negative control (52 blocks): {neg_uncov} uncovered (caught as expected)")
    print(f"SHA-256 ({path}): {sha256}")


if __name__ == "__main__":
    main()
