#!/usr/bin/env python3
"""
Exact exhaustive Python verifier for [84, 9, 55]_5 and punctured [83, 9, 54]_5
linear codes over GF(5), enumerating all (5^9 - 1) / 4 = 488,281 projective
codewords (representing all 1,953,124 nonzero codewords).

Author: Shlok (l4rp7)
Date: 2026-12-04
"""

import numpy as np

ROWS = [
    "233204130234144212010421442243142232433110444441322440132140100241334223232121243210",
    "023320413023414421201042144224314223243311044444132244013214010024133422323212124321",
    "202332041302341442120204214422431422324331004444413224401321401202413342232321212432",
    "020233204130234144212220421442243142232433200444441322440132140420241334223232121243",
    "402023320413023414421122042144224314223243020044444132244013214142024133422323212124",
    "240202332041302341442112204214422431422324302004444413224401321314202413342232321212",
    "424020233204130234144311220421442243142232230200444441322440132431420241334223232121",
    "342402023320413023414431122042144224314223423020044444132244013243142024133422323212",
    "334240202332041302341143112204214422431422142302004444413224401424314202413342232321",
]


def gf5_rank(mat: np.ndarray) -> int:
    m = mat.astype(np.int64).copy() % 5
    rows, cols = m.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if m[i, c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            m[[r, pivot]] = m[[pivot, r]]
        inv = pow(int(m[r, c]), -1, 5)
        m[r] = (m[r] * inv) % 5
        for i in range(rows):
            if i != r and m[i, c] != 0:
                m[i] = (m[i] - m[i, c] * m[r]) % 5
        r += 1
        if r == rows:
            break
    return r


def exhaustive_projective_check(G: np.ndarray) -> tuple[int, int, int, int, int]:
    k, n = G.shape
    assert k == 9 and n == 84

    # Enumerate all projective vectors in (F_5^9 \ {0}) / F_5^*
    # A canonical representative has leading nonzero entry equal to 1 at index p in 0..8.
    total_proj = 0
    min_w84 = n + 1
    cnt_min84 = 0
    min_w83 = n + 1
    cnt_min83 = 0

    for p in range(k):
        rem = k - 1 - p
        num_vecs = 5 ** rem
        total_proj += num_vecs

        # Build message matrix in chunks to keep memory low and speed high
        chunk_size = 65536
        for start in range(0, num_vecs, chunk_size):
            end = min(start + chunk_size, num_vecs)
            idx = np.arange(start, end, dtype=np.int64)
            msgs = np.zeros((end - start, k), dtype=np.uint8)
            msgs[:, p] = 1
            for j in range(rem):
                msgs[:, p + 1 + j] = (idx % 5).astype(np.uint8)
                idx //= 5

            cw = (msgs.astype(np.uint16) @ G.astype(np.uint16)) % 5
            w84 = np.count_nonzero(cw, axis=1)
            w83 = np.count_nonzero(cw[:, :83], axis=1)

            cmin84 = int(w84.min())
            if cmin84 < min_w84:
                min_w84 = cmin84
                cnt_min84 = int(np.sum(w84 == cmin84))
            elif cmin84 == min_w84:
                cnt_min84 += int(np.sum(w84 == cmin84))

            cmin83 = int(w83.min())
            if cmin83 < min_w83:
                min_w83 = cmin83
                cnt_min83 = int(np.sum(w83 == cmin83))
            elif cmin83 == min_w83:
                cnt_min83 += int(np.sum(w83 == cmin83))

    # Multiply projective counts by 4 (|F_5^*|) for full code weight counts A_d
    return total_proj, min_w84, cnt_min84 * 4, min_w83, cnt_min83 * 4


def verify() -> None:
    assert len(ROWS) == 9
    assert all(len(r) == 84 for r in ROWS)
    G = np.array([[int(ch) for ch in r] for r in ROWS], dtype=np.uint8)

    r84 = gf5_rank(G)
    r83 = gf5_rank(G[:, :83])
    assert r84 == 9, f"Expected rank 9 for [84,9]_5, got {r84}"
    assert r83 == 9, f"Expected rank 9 for [83,9]_5, got {r83}"

    total_proj, d84, a55, d83, a54 = exhaustive_projective_check(G)
    print(f"Checked {total_proj:,} projective codewords (all {total_proj * 4:,} nonzero codewords).")
    print(f"[84, 9]_5: rank={r84}, d={d84}, A_{d84}={a55}")
    print(f"[83, 9]_5: rank={r83}, d={d83}, A_{d83}={a54}")

    assert total_proj == 488281
    assert d84 == 55 and a55 == 2100, f"Unexpected [84,9]_5 result: d={d84}, A_d={a55}"
    assert d83 == 54 and a54 == 1372, f"Unexpected [83,9]_5 result: d={d83}, A_d={a54}"
    print("ALL CODETABLES GF(5) RECORDS VERIFIED.")


if __name__ == "__main__":
    verify()
