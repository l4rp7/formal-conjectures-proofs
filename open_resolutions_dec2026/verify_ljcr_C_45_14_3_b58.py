#!/usr/bin/env python3
"""
Exact verifier for the La Jolla Covering Repository (LJCR) covering design
C(45, 14, 3) <= 58. Verifies all C(45, 3) = 14,190 triples are covered.

Author: Shlok (l4rp7)
Date: 2026-12-04
"""

from itertools import combinations
from math import comb
from pathlib import Path


def verify() -> None:
    data_path = Path(__file__).with_name("ljcr_C_45_14_3_b58.txt")
    blocks: list[tuple[int, ...]] = []
    for raw in data_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        nums = tuple(sorted(int(x) for x in line.split()))
        assert len(nums) == 14, f"Block length {len(nums)} != 14: {nums}"
        assert len(set(nums)) == 14, f"Duplicate elements in block: {nums}"
        assert all(1 <= x <= 45 for x in nums), f"Out-of-range element in block: {nums}"
        blocks.append(nums)

    assert len(blocks) == 58, f"Expected 58 blocks, found {len(blocks)}"

    covered: set[tuple[int, int, int]] = set()
    for blk in blocks:
        for triple in combinations(blk, 3):
            covered.add(triple)

    total_triples = comb(45, 3)
    uncovered = total_triples - len(covered)
    print(f"Blocks: {len(blocks)}, Total triples: {total_triples}, Covered: {len(covered)}, Uncovered: {uncovered}")
    assert total_triples == 14190
    assert uncovered == 0, f"Found {uncovered} uncovered triples!"
    print("LJCR C(45, 14, 3) <= 58 VERIFIED (0 uncovered triples).")


if __name__ == "__main__":
    verify()
