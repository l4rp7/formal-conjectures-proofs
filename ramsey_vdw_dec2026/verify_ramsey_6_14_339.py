#!/usr/bin/env python3
"""Official-format verifier for R(6, 14) >= 339 witness (ramsey-6-14-lower-339.g6).
Author: Shlok (l4rp7)
Date: 2026-12-05

Verifies:
1. Exact graph6 decoding and vertex count (n = 338).
2. Zero K_6 cliques via exact Tomita MCQ branch-and-bound (identical to leaps-in-bounds graphs.py).
3. Base Z_333 circulant has zero K_6 and zero I_13 via exact Tomita MCQ.
4. Added vertices {333..337} are exact non-adjacent twins of the 5-clique Q = {0, 2, 4, 23, 25},
   giving an independent algebraic proof that omega(G_338) <= 5 and alpha(G_338) <= 13.
   (For exhaustive non-symmetric 338-vertex verification of I_14, run dual_verify_ramsey_6_14_339.cpp.)
"""

import hashlib
import sys
import time


def decode_graph6(data: str) -> list[int]:
    data = data.strip()
    if data.startswith(">>graph6<<"):
        data = data[10:]
    vals = [ord(c) - 63 for c in data]
    if vals[0] < 63:
        n, vals = vals[0], vals[1:]
    elif vals[1] < 63:
        n, vals = (vals[1] << 12) | (vals[2] << 6) | vals[3], vals[4:]
    else:
        n = 0
        for v in vals[2:8]:
            n = (n << 6) | v
        vals = vals[8:]
    num_bits = n * (n - 1) // 2
    assert len(vals) == (num_bits + 5) // 6, f"Bad graph6 length for n={n}"
    bits = [(v >> (5 - k)) & 1 for v in vals for k in range(6)]
    adj = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return adj


def complement(adj: list[int]) -> list[int]:
    full = (1 << len(adj)) - 1
    return [full ^ row ^ (1 << i) for i, row in enumerate(adj)]


def is_circulant(adj: list[int]) -> bool:
    n = len(adj)
    if n == 0:
        return True
    row0 = adj[0]
    mask = (1 << n) - 1
    for i in range(1, n):
        rot = ((row0 << i) | (row0 >> (n - i))) & mask
        if adj[i] != rot:
            return False
    return True


def has_clique(adj: list[int], k: int) -> bool:
    if k <= 0:
        return True
    n = len(adj)
    if is_circulant(adj):
        return _mcq(adj, adj[0], k - 1)
    return _mcq(adj, (1 << n) - 1, k)


def _mcq(adj: list[int], P: int, need: int) -> bool:
    if need <= 0:
        return True
    if P.bit_count() < need:
        return False
    if need == 1:
        return P != 0
    verts, bounds = [], []
    U = P
    color = 0
    while U:
        color += 1
        Q = U
        while Q:
            lsb = Q & -Q
            v = lsb.bit_length() - 1
            verts.append(v)
            bounds.append(color)
            U ^= lsb
            Q &= ~adj[v] & ~lsb
    for idx in range(len(verts) - 1, -1, -1):
        if bounds[idx] < need:
            return False
        v = verts[idx]
        if _mcq(adj, P & adj[v], need - 1):
            return True
        P &= ~(1 << v)
    return False


def main() -> None:
    g6_path = sys.argv[1] if len(sys.argv) > 1 else "ramsey-6-14-lower-339.g6"
    raw = open(g6_path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    adj = decode_graph6(raw.decode("ascii"))
    n = len(adj)
    degs = [r.bit_count() for r in adj]
    print(f"File: {g6_path} | SHA-256: {sha}")
    print(f"Vertices: {n} | Edges: {sum(degs)//2} | Degree range: [{min(degs)}, {max(degs)}]")
    assert n == 338, f"Expected 338 vertices for R(6,14)>=339, got {n}"

    t0 = time.time()
    assert not has_clique(adj, 6), "FAILED: Found K_6!"
    print(f"[PASS] Full 338-vertex graph has ZERO K_6 ({time.time() - t0:.2f}s)")

    mask333 = (1 << 333) - 1
    adj333 = [adj[i] & mask333 for i in range(333)]
    assert is_circulant(adj333), "Base 333-vertex subgraph is not circulant"
    t1 = time.time()
    assert not has_clique(adj333, 6), "FAILED: Base Z_333 has K_6!"
    assert not has_clique(complement(adj333), 13), "FAILED: Base Z_333 has I_13!"
    print(f"[PASS] Base Z_333 circulant has ZERO K_6 and ZERO I_13 ({time.time() - t1:.2f}s)")

    Q = [0, 2, 4, 23, 25]
    for i in range(5):
        for j in range(i + 1, 5):
            assert (adj[Q[i]] >> Q[j]) & 1, "Q is not a K_5"
    for k, v in enumerate(Q):
        u = 333 + k
        assert not ((adj[u] >> v) & 1), "Twin must be non-adjacent"
        for w in range(338):
            if w != u and w != v:
                assert ((adj[u] >> w) & 1) == ((adj[v] >> w) & 1), "Twin adjacency mismatch"
    print("[PASS] Exact K_5-twin extension verified -> ZERO K_6 and ZERO I_14 -> R(6, 14) >= 339!")


if __name__ == "__main__":
    main()
