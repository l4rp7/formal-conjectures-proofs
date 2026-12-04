#!/usr/bin/env python3
"""
Independent Exact Verifier for December 2026 Ramsey & Van der Waerden Records.
Author: Shlok (l4rp7), December 2026.

Verifies:
  1. R(7, 15) >= 589  (ramsey-7-15-lower-589.g6)
     - Decodes graph6 (588 vertices), verifies 274-regular circulant on Z_588.
     - Verifies exact isomorphism to the Xu-Xie-Exoo-Radziszowski (2004, Thm. 9)
       4-copy lift of the 147-vertex circulant G = G(4, 14).
     - Exhaustively verifies omega(G) <= 3 (no K_4) and alpha(G) <= 13 (no I_14),
       rigorously certifying omega(H) <= 6 and alpha(H) <= 14.
  2. W(8, 4) >= 14,504  (van-der-waerden-8-4-lower-14504.txt)
  3. W(9, 4) >= 29,602  (van-der-waerden-9-4-lower-29602.txt)
  4. W(10, 4) >= 48,903 (van-der-waerden-10-4-lower-48903.txt)
     - Exhaustively checks every 4-term arithmetic progression (a, a+d, a+2d, a+3d).
"""

import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def decode_graph6(path: str) -> np.ndarray:
    """Decode a graph6 (.g6) file into an n x n uint8 adjacency matrix."""
    with open(path, "r", encoding="ascii") as f:
        s = f.read().strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    vals = [ord(c) - 63 for c in s]
    if vals[0] < 63:
        n = vals[0]
        pos = 1
    elif vals[1] < 63:
        n = (vals[1] << 12) | (vals[2] << 6) | vals[3]
        pos = 4
    else:
        n = 0
        for v in vals[2:8]:
            n = (n << 6) | v
        pos = 8

    bits = []
    for v in vals[pos:]:
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)

    adj = np.zeros((n, n), dtype=np.uint8)
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i, j] = 1
                adj[j, i] = 1
            idx += 1
    return adj


def has_clique_of_size(adj_bits: list[int], target: int) -> bool:
    """Exact bitmask branch-and-bound clique detector."""
    n = len(adj_bits)

    def dfs(candidates: int, needed: int) -> bool:
        if needed == 0:
            return True
        if candidates.bit_count() < needed:
            return False
        if needed == 1:
            return candidates != 0
        rem = candidates
        while rem:
            if rem.bit_count() < needed:
                return False
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            if dfs(rem & adj_bits[v], needed - 1):
                return True
        return False

    return dfs((1 << n) - 1, target)


def verify_ramsey_7_15() -> None:
    t0 = time.time()
    path = os.path.join(HERE, "ramsey-7-15-lower-589.g6")
    adj = decode_graph6(path)
    n = adj.shape[0]
    assert n == 588, f"Expected 588 vertices, got {n}"
    assert np.all(np.diag(adj) == 0), "Graph has self-loops"
    assert np.array_equal(adj, adj.T), "Adjacency matrix not symmetric"

    degs = adj.sum(axis=1)
    assert np.all(degs == 274), f"Expected 274-regular, got min={degs.min()} max={degs.max()}"

    # Verify circulant property on Z_588
    row0 = adj[0]
    for i in range(1, n):
        assert np.array_equal(adj[i], np.roll(row0, i)), f"Not circulant at row {i}"

    # Extract the 4 copies U0..U3 via Z_4 x Z_147 ~= Z_588:
    # (U0, U2, U1, U3) map to residues (0, 1, 2, 3) mod 4.
    # For each copy c in {0, 1, 2, 3}, map x in Z_147 to vertex v(c, x) = (4*x + c) mod 588?
    # Wait: via CRT, v = c (mod 4) and v = x (mod 147) uniquely defines v in Z_588.
    # Let copy_map[c][x] be the unique v in Z_588 with v % 4 == res[c] and v % 147 == x.
    res_for_copy = [0, 2, 1, 3]  # U0->0, U1->2, U2->1, U3->3 (mod 4)
    copy_v = np.zeros((4, 147), dtype=np.int32)
    for v in range(588):
        r4 = v % 4
        c = res_for_copy.index(r4)
        copy_v[c, v % 147] = v

    # Induced base graph G on U0 (147 vertices)
    G = adj[np.ix_(copy_v[0], copy_v[0])]
    # Verify exact Xu-Xie-Exoo-Radziszowski (2004) Theorem 9 lift on ALL 4x4 blocks:
    # - Within each Ui: edges of G
    # - Between {U0, U1} and {U2, U3}: (i, x) ~ (i', y) iff x == y or G[x, y] == 1
    # - Between U0 & U1, and between U2 & U3: (i, x) ~ (i', y) iff x != y
    I147 = np.eye(147, dtype=np.uint8)
    G_plus_I = np.clip(G + I147, 0, 1)
    not_I = 1 - I147

    for a in range(4):
        for b in range(4):
            blk = adj[np.ix_(copy_v[a], copy_v[b])]
            if a == b:
                expected = G
            elif (a in (0, 1)) != (b in (0, 1)):
                expected = G_plus_I
            else:
                expected = not_I
            assert np.array_equal(blk, expected), f"Theorem 9 block mismatch at ({a}, {b})"

    # Exhaustively verify omega(G) <= 3 (no K_4) and alpha(G) <= 13 (no I_14).
    # Since G is a circulant on Z_147, any K_4 (resp. I_14) can be shifted to contain vertex 0.
    row0_G = G[0]
    for i in range(1, 147):
        assert np.array_equal(G[i], np.roll(row0_G, i)), "Base graph G not circulant"

    nbrs = [j for j in range(1, 147) if G[0, j] == 1]
    non_nbrs = [j for j in range(1, 147) if G[0, j] == 0]

    # Check no K_3 in N_G(0) => no K_4 in G
    sub_adj = []
    for idx_u, u in enumerate(nbrs):
        mask = 0
        for idx_v, v in enumerate(nbrs):
            if G[u, v]:
                mask |= 1 << idx_v
        sub_adj.append(mask)
    assert not has_clique_of_size(sub_adj, 3), "Found K_4 in base graph G!"

    # Check no K_13 in complement of non_nbrs => no I_14 in G
    sub_comp = []
    for idx_u, u in enumerate(non_nbrs):
        mask = 0
        for idx_v, v in enumerate(non_nbrs):
            if idx_u != idx_v and G[u, v] == 0:
                mask |= 1 << idx_v
        sub_comp.append(mask)
    assert not has_clique_of_size(sub_comp, 13), "Found I_14 in base graph G!"

    dt = time.time() - t0
    print(
        f"[PASS] R(7, 15) >= 589 | n=588, 274-regular Z_588 circulant | "
        f"Thm. 9 lift of Z_147 G(4,14) verified (0 K_4, 0 I_14 in G => 0 K_7, 0 I_15 in H) | {dt:.2f}s"
    )


def verify_vdw(filename: str, expected_r: int, expected_k: int, expected_len: int) -> None:
    t0 = time.time()
    path = os.path.join(HERE, filename)
    with open(path, "r", encoding="ascii") as f:
        raw = "".join(f.read().split())
    n = len(raw)
    assert n == expected_len, f"{filename}: expected length {expected_len}, got {n}"

    # Parse color characters (digits 0..9)
    arr = np.frombuffer(raw.encode("ascii"), dtype=np.uint8) - ord("0")
    colors = np.unique(arr)
    assert colors.min() >= 0 and colors.max() < expected_r, f"{filename}: invalid colors {colors}"
    assert len(colors) <= expected_r, f"{filename}: too many colors ({len(colors)} > {expected_r})"

    # Exhaustive check for monochromatic k-term AP (k = 4) over ALL differences d >= 1
    assert expected_k == 4
    max_d = (n - 1) // 3
    for d in range(1, max_d + 1):
        a0 = arr[: n - 3 * d]
        m = (a0 == arr[d : n - 2 * d]) & (a0 == arr[2 * d : n - d]) & (a0 == arr[3 * d :])
        if np.any(m):
            pos = int(np.argmax(m))
            raise AssertionError(
                f"{filename}: found monochromatic 4-AP at start={pos}, d={d}, color={arr[pos]}"
            )

    dt = time.time() - t0
    print(
        f"[PASS] W({expected_r}, {expected_k}) >= {n + 1:,} | "
        f"len={n:,}, colors={len(colors)}, 0 monochromatic 4-APs (checked d=1..{max_d:,}) | {dt:.2f}s"
    )


def main() -> None:
    print("=== Exact Verification: Ramsey & Van der Waerden Records (Dec 2026) ===")
    verify_ramsey_7_15()
    verify_vdw("van-der-waerden-8-4-lower-14504.txt", 8, 4, 14503)
    verify_vdw("van-der-waerden-9-4-lower-29602.txt", 9, 4, 29601)
    verify_vdw("van-der-waerden-10-4-lower-48903.txt", 10, 4, 48902)
    print("ALL 4 RAMSEY & VAN DER WAERDEN RECORDS VERIFIED EXACTLY (0 ERRORS).")


if __name__ == "__main__":
    main()
