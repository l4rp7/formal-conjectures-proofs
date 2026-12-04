#!/usr/bin/env python3
"""
Independent Exact Verifier for December 2026 Fast Matrix Multiplication Records.
Author: Shlok (l4rp7), December 2026.

Verifies ALL 13 world-record bilinear matrix multiplication schemes <M, N, P> : R
across exact Brent tensor equations (zero errors):
  - Characteristic-0 (Q via 2-adic Hensel lift):
      <6, 16, 25> : 1496  (fmm_6_16_25_r1496_Q.json.gz)
  - Characteristic-0 (Z_T = {-1, 0, 1}, 9 records):
      <4, 15, 23> :  905  (fmm_4_15_23_r905_ZT.txt.gz)
      <4, 18, 23> : 1075  (fmm_4_18_23_r1075_ZT.txt.gz)
      <4, 21, 26> : 1415  (fmm_4_21_26_r1415_ZT.txt.gz)
      <10, 17, 30> : 3065 (fmm_10_17_30_r3065_ZT.json.gz)
      <10, 18, 29> : 3100 (fmm_10_18_29_r3100_ZT.json.gz)
      <10, 18, 31> : 3300 (fmm_10_18_31_r3300_ZT.json.gz)
      <10, 21, 23> : 2885 (fmm_10_21_23_r2885_ZT.json.gz)
      <10, 19, 27> : 3075 (fmm_10_19_27_r3075_ZT.json.gz)
      <10, 19, 30> : 3400 (fmm_10_19_30_r3400_ZT.json.gz)
  - Characteristic-0 (Z[1/2]):
      <6, 10, 25> :  960  (fmm_6_10_25_r960_Zhalf.json.gz)
  - Finite field (F_2, 2 records):
      <8, 8, 12>  :  500  (fmm_8_8_12_r500_F2.txt)
      <10, 16, 16> : 1555 (fmm_10_16_16_r1555_F2.txt)
"""

import gzip
import json
import math
import os
import time
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def parse_rational_matrix(rows: list) -> tuple[np.ndarray, int]:
    """Convert a 2D list of ints/fraction-strings into (int64 scaled matrix, common_denom)."""
    lcm_d = 1
    fracs = []
    for row in rows:
        frow = []
        for x in row:
            if isinstance(x, int):
                frow.append((x, 1))
            else:
                fr = Fraction(str(x))
                lcm_d = math.lcm(lcm_d, fr.denominator)
                frow.append((fr.numerator, fr.denominator))
        fracs.append(frow)

    arr = np.empty((len(rows), len(rows[0])), dtype=np.int64)
    for r, frow in enumerate(fracs):
        for c, (num, den) in enumerate(frow):
            arr[r, c] = num * (lcm_d // den)
    return arr, lcm_d


def verify_brent_exact(
    U: np.ndarray,
    V: np.ndarray,
    W: np.ndarray,
    M: int,
    N: int,
    P: int,
    scale: int = 1,
    mod2: bool = False,
    w_layout: str = "trace",
) -> int:
    """
    Exhaustively check all (M*N)*(N*P)*(M*P) Brent equations:
      sum_r U[r, i*N + j] * V[r, j*P + k] * W[r, c_idx] == scale * delta(i,j,k)
    where c_idx = k*M + i if w_layout == 'trace' (Perminov convention),
          c_idx = i*P + k if w_layout == 'standard'.
    Returns total number of tensor entries verified.
    """
    R = U.shape[0]
    assert U.shape == (R, M * N), f"U shape mismatch: {U.shape}"
    assert V.shape == (R, N * P), f"V shape mismatch: {V.shape}"
    assert W.shape == (R, M * P), f"W shape mismatch: {W.shape}"

    U64 = U.astype(np.int64, copy=False)
    V64 = V.astype(np.int64, copy=False)
    W64 = W.astype(np.int64, copy=False)

    for i in range(M):
        for k in range(P):
            c_idx = (k * M + i) if w_layout == "trace" else (i * P + k)
            nz = np.nonzero(W64[:, c_idx])[0]
            if len(nz) == 0:
                raise AssertionError(f"Zero slice at C[{i},{k}]")
            # (M*N, len(nz)) @ (len(nz), N*P) -> (M*N, N*P)
            UW = U64[nz] * W64[nz, c_idx : c_idx + 1]
            mat = UW.T @ V64[nz]
            if mod2:
                mat &= 1
            # Subtract expected entries: for each j in 0..N-1, (i*N + j, j*P + k) == scale
            for j in range(N):
                mat[i * N + j, j * P + k] -= scale
                if mod2:
                    mat[i * N + j, j * P + k] &= 1
            if np.any(mat != 0):
                bad = np.argwhere(mat != 0)[0]
                raise AssertionError(
                    f"Brent mismatch at C[{i},{k}], a={bad[0]}, b={bad[1]}: diff={mat[bad[0], bad[1]]}"
                )

    return (M * N) * (N * P) * (M * P)


def verify_json_gz(filename: str, expected_fmt: tuple[int, int, int], expected_rank: int, ring: str) -> None:
    t0 = time.time()
    path = os.path.join(HERE, filename)
    with gzip.open(path, "rt", encoding="utf-8") as f:
        obj = json.load(f)

    fmt = tuple(obj.get("format", obj.get("n")))
    rank = int(obj.get("rank", obj.get("m")))
    assert fmt == expected_fmt, f"{filename}: expected {expected_fmt}, got {fmt}"
    assert rank == expected_rank, f"{filename}: expected rank {expected_rank}, got {rank}"
    M, N, P = fmt

    U, du = parse_rational_matrix(obj["u"])
    V, dv = parse_rational_matrix(obj["v"])
    W, dw = parse_rational_matrix(obj["w"])

    if ring == "ZT":
        assert du == 1 and dv == 1 and dw == 1, f"{filename}: non-integer entries in ZT"
        for name, arr in (("U", U), ("V", V), ("W", W)):
            assert arr.min() >= -1 and arr.max() <= 1, f"{filename}: {name} outside {{-1,0,1}}"
    elif ring == "Z[1/2]":
        for d in (du, dv, dw):
            assert d > 0 and (d & (d - 1)) == 0, f"{filename}: denominator {d} not a power of 2"

    # Determine W layout convention
    layout_str = str(obj.get("layout", obj.get("convention", ""))).lower()
    if "standard" in layout_str or "c[i,k] at i*p+k" in layout_str:
        w_layout = "standard"
    elif "trace" in layout_str or "w[r,k,i]" in layout_str:
        w_layout = "trace"
    else:
        # Auto-detect on C[0,1] (i=0, k=1): try trace first, fall back to standard
        w_layout = "trace"
        try:
            verify_brent_exact(U, V, W, M, N, P, scale=du * dv * dw, w_layout="trace")
        except AssertionError:
            w_layout = "standard"

    entries = verify_brent_exact(U, V, W, M, N, P, scale=du * dv * dw, w_layout=w_layout)
    dt = time.time() - t0
    print(
        f"[PASS] <{M},{N},{P}> : {rank:4d} ({ring:6s}, denoms={du},{dv},{dw}, {w_layout:8s}) | "
        f"{entries:,} Brent eqs = 0 errors | {dt:.2f}s"
    )


def verify_zt_txt_gz(filename: str, expected_fmt: tuple[int, int, int], expected_rank: int) -> None:
    t0 = time.time()
    path = os.path.join(HERE, filename)
    with gzip.open(path, "rt", encoding="ascii") as f:
        lines = [ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")]

    M, N, P, R = map(int, lines[0].split())
    assert (M, N, P) == expected_fmt and R == expected_rank
    assert len(lines) == 1 + 3 * R, f"{filename}: expected {1 + 3*R} lines, got {len(lines)}"

    U = np.empty((R, M * N), dtype=np.int64)
    V = np.empty((R, N * P), dtype=np.int64)
    W = np.empty((R, M * P), dtype=np.int64)
    for r in range(R):
        U[r] = np.fromstring(lines[1 + 3 * r], sep=" ", dtype=np.int64)
        V[r] = np.fromstring(lines[2 + 3 * r], sep=" ", dtype=np.int64)
        W[r] = np.fromstring(lines[3 + 3 * r], sep=" ", dtype=np.int64)

    for name, arr in (("U", U), ("V", V), ("W", W)):
        assert arr.min() >= -1 and arr.max() <= 1, f"{filename}: {name} outside {{-1,0,1}}"

    # Detect W layout (trace vs standard)
    w_layout = "trace"
    try:
        entries = verify_brent_exact(U, V, W, M, N, P, scale=1, w_layout="trace")
    except AssertionError:
        w_layout = "standard"
        entries = verify_brent_exact(U, V, W, M, N, P, scale=1, w_layout="standard")

    dt = time.time() - t0
    print(
        f"[PASS] <{M},{N},{P}> : {R:4d} ({'ZT':6s}, denoms=1,1,1, {w_layout:8s}) | "
        f"{entries:,} Brent eqs = 0 errors | {dt:.2f}s"
    )


def verify_f2_txt(filename: str, expected_fmt: tuple[int, int, int], expected_rank: int) -> None:
    t0 = time.time()
    path = os.path.join(HERE, filename)
    with open(path, "r", encoding="utf-8-sig") as f:
        lines = [ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")]

    M, N, P, R = map(int, lines[0].split())
    assert (M, N, P) == expected_fmt and R == expected_rank
    assert len(lines) == 1 + R, f"{filename}: expected {1 + R} lines, got {len(lines)}"

    U = np.zeros((R, M * N), dtype=np.int64)
    V = np.zeros((R, N * P), dtype=np.int64)
    W = np.zeros((R, M * P), dtype=np.int64)

    for r in range(R):
        uh, vh, wh = lines[1 + r].split()
        ui, vi, wi = int(uh, 16), int(vh, 16), int(wh, 16)
        while ui:
            lsb = ui & -ui
            U[r, lsb.bit_length() - 1] = 1
            ui ^= lsb
        while vi:
            lsb = vi & -vi
            V[r, lsb.bit_length() - 1] = 1
            vi ^= lsb
        while wi:
            lsb = wi & -wi
            W[r, lsb.bit_length() - 1] = 1
            wi ^= lsb

    # Header states: w_mask bit (j*n + i) = C[i,j] -> trace layout!
    entries = verify_brent_exact(U, V, W, M, N, P, scale=1, mod2=True, w_layout="trace")
    dt = time.time() - t0
    print(
        f"[PASS] <{M},{N},{P}> : {R:4d} ({'F_2':6s}, hex bitmasks, trace   ) | "
        f"{entries:,} Brent eqs = 0 errors | {dt:.2f}s"
    )


def main() -> None:
    print("=== Exact Verification: 13 Fast Matrix Multiplication Records (Dec 2026) ===")
    # 1. Q (2-adic Hensel lift)
    verify_json_gz("fmm_6_16_25_r1496_Q.json.gz", (6, 16, 25), 1496, "Q")

    # 2. Z_T = {-1, 0, 1} (9 records)
    verify_zt_txt_gz("fmm_4_15_23_r905_ZT.txt.gz", (4, 15, 23), 905)
    verify_zt_txt_gz("fmm_4_18_23_r1075_ZT.txt.gz", (4, 18, 23), 1075)
    verify_zt_txt_gz("fmm_4_21_26_r1415_ZT.txt.gz", (4, 21, 26), 1415)
    verify_json_gz("fmm_10_17_30_r3065_ZT.json.gz", (10, 17, 30), 3065, "ZT")
    verify_json_gz("fmm_10_18_29_r3100_ZT.json.gz", (10, 18, 29), 3100, "ZT")
    verify_json_gz("fmm_10_18_31_r3300_ZT.json.gz", (10, 18, 31), 3300, "ZT")
    verify_json_gz("fmm_10_21_23_r2885_ZT.json.gz", (10, 21, 23), 2885, "ZT")
    verify_json_gz("fmm_10_19_27_r3075_ZT.json.gz", (10, 19, 27), 3075, "ZT")
    verify_json_gz("fmm_10_19_30_r3400_ZT.json.gz", (10, 19, 30), 3400, "ZT")

    # 3. Z[1/2]
    verify_json_gz("fmm_6_10_25_r960_Zhalf.json.gz", (6, 10, 25), 960, "Z[1/2]")

    # 4. F_2 (2 records)
    verify_f2_txt("fmm_8_8_12_r500_F2.txt", (8, 8, 12), 500)
    verify_f2_txt("fmm_10_16_16_r1555_F2.txt", (10, 16, 16), 1555)

    print("ALL 13 FAST MATRIX MULTIPLICATION RECORDS VERIFIED EXACTLY (0 ERRORS).")


if __name__ == "__main__":
    main()
