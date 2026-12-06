#!/usr/bin/env python3
"""
Independent Exhaustive Verifier for [80, 9, 52]_5 Linear Code over GF(5)
Author: Shlok Bendkule (l4rp7) | ORCID: 0009-0004-8376-4387
Date: 2026-12-05

Verifies rank(G) == 9 over GF(5) and exact minimum Hamming weight d == 52
across ALL 5^9 - 1 = 1,953,124 nonzero codewords.
"""
import numpy as np

G = np.array([
    [3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 1, 4, 0, 1, 2, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 3, 2, 1, 2, 0, 1, 1, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 4, 4, 1, 3, 0, 1, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1],
    [0, 3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 1, 4, 0, 1, 2, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 3, 2, 1, 2, 0, 1, 1, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 4, 4, 1, 3, 0, 1, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1],
    [1, 0, 3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 1, 4, 0, 1, 2, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 3, 2, 1, 2, 0, 1, 0, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 4, 4, 1, 3, 0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1],
    [2, 1, 0, 3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 1, 4, 0, 1, 1, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 3, 2, 1, 2, 0, 1, 0, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 4, 4, 1, 3, 0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 1],
    [1, 2, 1, 0, 3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 1, 4, 0, 0, 1, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 3, 2, 1, 2, 0, 1, 0, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 4, 4, 1, 3, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3],
    [0, 1, 2, 1, 0, 3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 1, 4, 2, 0, 1, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 3, 2, 1, 3, 0, 1, 0, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 4, 4, 1, 3, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3],
    [4, 0, 1, 2, 1, 0, 3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 1, 1, 2, 0, 1, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 3, 2, 1, 3, 0, 1, 0, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 4, 4, 3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3],
    [1, 4, 0, 1, 2, 1, 0, 3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 2, 1, 2, 0, 1, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 3, 4, 1, 3, 0, 1, 0, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 4, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 3],
    [3, 1, 4, 0, 1, 2, 1, 0, 3, 2, 2, 4, 4, 1, 2, 2, 4, 4, 1, 4, 3, 2, 1, 2, 0, 1, 1, 0, 3, 1, 2, 4, 2, 2, 4, 4, 2, 4, 2, 0, 4, 4, 1, 3, 0, 1, 0, 0, 2, 4, 0, 3, 0, 3, 1, 2, 4, 3, 3, 2, 3, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3],
], dtype=np.int64)


def verify():
    assert G.shape == (9, 80), f"Unexpected shape {G.shape}"
    assert np.all((G >= 0) & (G < 5)), "Entries must be in GF(5)"

    M = G.copy()
    inv5 = {1: 1, 2: 3, 3: 2, 4: 4}
    rank = 0
    for col in range(80):
        piv = next((r for r in range(rank, 9) if M[r, col] % 5 != 0), None)
        if piv is None:
            continue
        M[[rank, piv]] = M[[piv, rank]]
        M[rank] = (M[rank] * inv5[int(M[rank, col] % 5)]) % 5
        for r in range(9):
            if r != rank and M[r, col] % 5 != 0:
                M[r] = (M[r] - M[r, col] * M[rank]) % 5
        rank += 1
    assert rank == 9, f"Expected rank 9, got {rank}"

    idx4 = np.array(np.meshgrid(*([np.arange(5)] * 4), indexing="ij")).reshape(4, -1).T
    idx5 = np.array(np.meshgrid(*([np.arange(5)] * 5), indexing="ij")).reshape(5, -1).T
    C_top = (idx4 @ G[:4]) % 5
    C_bot = (idx5 @ G[4:]) % 5

    wt_counts = np.zeros(81, dtype=np.int64)
    total = 0
    for i in range(625):
        cws = (C_bot + C_top[i]) % 5
        wts = np.count_nonzero(cws, axis=1)
        if i == 0:
            assert wts[0] == 0
            wts = wts[1:]
        total += len(wts)
        wt_counts += np.bincount(wts, minlength=81)

    min_wt = int(np.nonzero(wt_counts)[0][0])
    assert total == 5**9 - 1 == 1953124
    assert min_wt == 52
    assert wt_counts[:52].sum() == 0

    print("PASS: [80, 9, 52]_5 independently verified!")
    print(f"  Rank over GF(5): {rank} / 9")
    print(f"  Nonzero codewords checked: {total:,} / {5**9 - 1:,}")
    print(f"  Exact minimum Hamming weight: d = {min_wt}")
    print(f"  Codewords of weight < 52: {wt_counts[:52].sum()}")
    print(f"  Low-weight spectrum: A_52={wt_counts[52]}, A_53={wt_counts[53]}, A_54={wt_counts[54]}, A_55={wt_counts[55]}")


if __name__ == "__main__":
    verify()
