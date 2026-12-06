#!/usr/bin/env python3
"""
Independent 65-Digit Precision Verifier for Packomania World Record:
 Category : hsp6 (6D-Hyperspheres in a 6D-Hypersphere)
 Instance : N = 151
 Author   : Shlok Bendkule (l4rp7) | ORCID: 0009-0004-8376-4387
 Date     : 2026-12-05
 Source   : https://www.packomania.com/hsp6/hsp6.html

Verifies with 90-digit working precision (mpmath, dps=90):
 1. Exactly N = 151 centers in R^6.
 2. Zero boundary violation: ||x_i||_2 + r <= 1 for all i = 1..151.
 3. Zero pairwise overlap: ||x_i - x_j||_2 >= 2r for all 1 <= i < j <= 151.
 4. Strict improvement over live Packomania record (r_old = 0.296529083275, rho_old = 0.102655144115).
"""

import os
import sys
import mpmath as mp

mp.mp.dps = 90

LIVE_R_OLD = mp.mpf("0.296529083275")
LIVE_RHO_OLD = mp.mpf("0.102655144115")
LIVE_R_152 = mp.mpf("0.296541787836")


def verify(coord_file: str) -> None:
    lines = [
        l.strip()
        for l in open(coord_file, "r", encoding="utf-8")
        if l.strip() and not l.lstrip().startswith("#")
    ]
    r_cert = mp.mpf(lines[0])
    pts = []
    for row in lines[1:]:
        parts = row.split()
        assert len(parts) == 7, f"Expected index + 6 coords, got {len(parts)} tokens"
        pts.append([mp.mpf(x) for x in parts[1:7]])

    N = len(pts)
    assert N == 151, f"Expected N=151, got N={N}"

    # 1. Boundary check: ||x_i||_2 + r <= 1
    max_b_viol = mp.mpf("-1e100")
    min_b_clear = mp.mpf("1e100")
    for v in pts:
        norm_i = mp.sqrt(sum(c * c for c in v))
        viol = norm_i + r_cert - mp.mpf(1)
        if viol > max_b_viol:
            max_b_viol = viol
        clear = mp.mpf(1) - norm_i - r_cert
        if clear < min_b_clear:
            min_b_clear = clear

    # 2. Pairwise check: ||x_i - x_j||_2 >= 2r
    max_p_viol = mp.mpf("-1e100")
    min_p_clear = mp.mpf("1e100")
    two_r = mp.mpf(2) * r_cert
    for i in range(N):
        vi = pts[i]
        for j in range(i + 1, N):
            vj = pts[j]
            d_ij = mp.sqrt(sum((vi[k] - vj[k]) ** 2 for k in range(6)))
            viol = two_r - d_ij
            if viol > max_p_viol:
                max_p_viol = viol
            clear = d_ij - two_r
            if clear < min_p_clear:
                min_p_clear = clear

    rho_new = mp.mpf(N) * (r_cert ** 6)
    ratio_new = mp.mpf(1) / r_cert
    dist_new = two_r / (mp.mpf(1) - r_cert)

    print("=== INDEPENDENT 65-DIGIT VERIFICATION (hsp6, N=151) — Shlok Bendkule (l4rp7) ===")
    print(f"Working precision      : {mp.mp.dps} decimal digits")
    print(f"Hyperspheres (N, D)    : ({N}, 6)")
    print(f"Certified radius r_new : {mp.nstr(r_cert, 65)}")
    print(f"Previous live r_old    : {mp.nstr(LIVE_R_OLD, 15)}")
    print(f"Strict radius gain     : +{mp.nstr(r_cert - LIVE_R_OLD, 15)}")
    print(f"Gain over live N=152   : +{mp.nstr(r_cert - LIVE_R_152, 15)}")
    print(f"Certified density rho  : {mp.nstr(rho_new, 20)}")
    print(f"Previous live density  : {mp.nstr(LIVE_RHO_OLD, 15)}")
    print(f"Strict density gain    : +{mp.nstr(rho_new - LIVE_RHO_OLD, 15)}")
    print(f"Ratio (1/r)            : {mp.nstr(ratio_new, 18)}")
    print(f"Distance (2r/(1-r))    : {mp.nstr(dist_new, 18)}")
    print(f"Max boundary violation : {mp.nstr(max_b_viol, 10)} (min clearance = {mp.nstr(min_b_clear, 10)})")
    print(f"Max pairwise overlap   : {mp.nstr(max_p_viol, 10)} (min clearance = {mp.nstr(min_p_clear, 10)})")

    assert max_b_viol <= 0, f"Boundary violation detected: {max_b_viol}"
    assert max_p_viol <= 0, f"Pairwise overlap detected: {max_p_viol}"
    assert r_cert > LIVE_R_OLD, "Does not strictly beat live r_old!"
    assert rho_new > LIVE_RHO_OLD, "Does not strictly beat live rho_old!"
    print("STATUS: PASS — ZERO BOUNDARY VIOLATION, ZERO PAIRWISE OVERLAP, STRICT WORLD RECORD!")


if __name__ == "__main__":
    default_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "packomania_hsp6_N151.txt")
    path = sys.argv[1] if len(sys.argv) > 1 else default_path
    verify(path)
