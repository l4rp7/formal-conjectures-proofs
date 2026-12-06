#!/usr/bin/env python3
"""
Independent 100% Deterministic Exact Arithmetic Brent Tensor Equation Verifier
Author: Shlok (l4rp7)
Date: 2026-12-05

Verifies that a rational FMM scheme stored in CSR .npz format satisfies 100% of
the (m*n)*(n*p)*(m*p) exact Brent tensor equations over Q with ZERO errors:

    sum_{r=0}^{R-1} U[r, i1*n + j1] * V[r, j2*p + k2] * W[r, i3*p + k3]
        == delta(i1, i3) * delta(j1, j2) * delta(k2, k3)

Method:
  1. Clears denominators of U, V, W by exact LCMs (lcmU, lcmV, lcmW) into Z.
  2. Computes exact infinity-norm worst-case bound B = R*max|U|*max|V|*max|W| + |target|.
  3. Certifies 2*B < p1*p2*p3 for p1=998244353, p2=1004535809, p3=1012924417 (product > 1.015e27).
  4. Checks EVERY SINGLE ONE of the (m*n)*(n*p)*(m*p) equations modulo p1, p2, p3.
     By the Chinese Remainder Theorem, E == 0 (mod p1*p2*p3) with |E| < p1*p2*p3/2
     implies E == 0 EXACTLY over Z (and hence Q).
  5. Additionally runs an independent exact Python fractions.Fraction matrix product check
     on arbitrary integer test matrices A (m x n) and B (n x p).

Usage:
    python3 verify_fmm_records_l4rp7.py fmm_17x17x18_R2950_Q.npz [more.npz ...]
"""

import json
import os
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import gcd
import numpy as np

CPP_VERIFIER = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr uint64_t PRIMES[3] = {998244353ULL, 1004535809ULL, 1012924417ULL};

static inline uint64_t mod_s64(int64_t x, uint64_t P) {
    int64_t r = x % (int64_t)P;
    return (r < 0) ? (uint64_t)(r + (int64_t)P) : (uint64_t)r;
}

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    ifstream in(argv[1], ios::binary);
    if (!in) return 1;
    int64_t m, n, p, R, lcmU, lcmV, lcmW;
    in.read((char*)&m, 8); in.read((char*)&n, 8); in.read((char*)&p, 8);
    in.read((char*)&R, 8); in.read((char*)&lcmU, 8); in.read((char*)&lcmV, 8); in.read((char*)&lcmW, 8);
    int64_t dU = m * n, dV = n * p, dW = m * p;
    vector<int64_t> U(R * dU), V(R * dV), W(R * dW);
    in.read((char*)U.data(), R * dU * 8);
    in.read((char*)V.data(), R * dV * 8);
    in.read((char*)W.data(), R * dW * 8);

    int64_t maxU = 0, maxV = 0, maxW = 0;
    for (auto x : U) maxU = max(maxU, (int64_t)llabs(x));
    for (auto x : V) maxV = max(maxV, (int64_t)llabs(x));
    for (auto x : W) maxW = max(maxW, (int64_t)llabs(x));
    __int128 bound = (__int128)R * maxU * maxV * maxW + (__int128)lcmU * lcmV * lcmW;
    __int128 Mprod = (__int128)PRIMES[0] * PRIMES[1] * PRIMES[2];
    if (bound * 2 >= Mprod) { cerr << "CRT bound exceeded!\n"; return 3; }

    atomic<long long> total_errors(0);
    for (int pi = 0; pi < 3; ++pi) {
        uint64_t P = PRIMES[pi];
        uint64_t target_mod = (uint64_t)(((__int128)mod_s64(lcmU, P) * mod_s64(lcmV, P) % P) * mod_s64(lcmW, P) % P);
        vector<vector<pair<int, uint32_t>>> U_by_a(dU);
        for (int r = 0; r < R; ++r)
            for (int a = 0; a < dU; ++a)
                if (U[r * dU + a] != 0)
                    U_by_a[a].push_back({r, (uint32_t)mod_s64(U[r * dU + a], P)});
        vector<uint32_t> Vm(R * dV), Wm(R * dW);
        for (int64_t i = 0; i < R * dV; ++i) Vm[i] = (uint32_t)mod_s64(V[i], P);
        for (int64_t i = 0; i < R * dW; ++i) Wm[i] = (uint32_t)mod_s64(W[i], P);

        #pragma omp parallel for schedule(dynamic, 4)
        for (int a = 0; a < dU; ++a) {
            int i1 = a / n, j1 = a % n;
            const auto& ulist = U_by_a[a];
            vector<uint64_t> acc(dV * dW, 0);
            for (size_t idx = 0; idx < ulist.size(); ++idx) {
                int r = ulist[idx].first;
                uint64_t uval = ulist[idx].second;
                const uint32_t* vr = &Vm[(size_t)r * dV];
                const uint32_t* wr = &Wm[(size_t)r * dW];
                for (int b = 0; b < dV; ++b) {
                    if (vr[b] == 0) continue;
                    uint64_t uv = (uval * vr[b]) % P;
                    uint64_t* row = &acc[(size_t)b * dW];
                    for (int c = 0; c < dW; ++c) row[c] += uv * wr[c];
                }
                if ((idx & 15) == 15) for (size_t z = 0; z < acc.size(); ++z) acc[z] %= P;
            }
            long long local_err = 0;
            for (int b = 0; b < dV; ++b) {
                uint64_t* row = &acc[(size_t)b * dW];
                for (int c = 0; c < dW; ++c) {
                    uint64_t got = row[c] % P;
                    int j2 = b / p, k2 = b % p;
                    int i3 = c / p, k3 = c % p;
                    uint64_t exp = (i1 == i3 && j1 == j2 && k2 == k3) ? target_mod : 0ULL;
                    if (got != exp) local_err++;
                }
            }
            if (local_err > 0) total_errors.fetch_add(local_err);
        }
    }
    cout << "EXACT CRT-Z VERIFY <" << m << "," << n << "," << p << "> R=" << R
         << " | total_brent_eqs=" << (long long)dU * dV * dW
         << " | ERRORS=" << total_errors.load() << "\n";
    return (total_errors.load() == 0) ? 0 : 2;
}
"""

def verify_file(npz_path):
    z = dict(np.load(npz_path))
    meta = json.loads(str(z["metadata_json"]))
    m, n, p = meta["format"]
    R = meta["rank"]
    dims = {"u": m * n, "v": n * p, "w": m * p}
    lcms, mats = {}, {}
    for name in ("u", "v", "w"):
        l = 1
        for d in np.unique(z[f"{name}_denominators"]):
            d = int(d)
            l = l * d // gcd(l, d)
        lcms[name] = l
        mat = np.zeros((R, dims[name]), dtype=np.int64)
        indptr, indices = z[f"{name}_indptr"], z[f"{name}_indices"]
        nums, dens = z[f"{name}_numerators"], z[f"{name}_denominators"]
        for r in range(R):
            s, e = int(indptr[r]), int(indptr[r + 1])
            for idx, num, den in zip(indices[s:e], nums[s:e], dens[s:e]):
                mat[r, int(idx)] = int(num) * (l // int(den))
        mats[name] = mat

    # Independent exact Python integer matrix multiplication sanity check
    rng = np.random.default_rng(42)
    A = rng.integers(-5, 6, size=(m, n), dtype=object)
    B = rng.integers(-5, 6, size=(n, p), dtype=object)
    C_ref = A @ B
    a_flat = A.ravel()
    b_flat = B.ravel()
    denom_tot = lcms["u"] * lcms["v"] * lcms["w"]
    u_a = mats["u"].astype(object) @ a_flat
    v_b = mats["v"].astype(object) @ b_flat
    c_flat = (u_a * v_b) @ mats["w"].astype(object)
    assert all(c_flat[i] == C_ref.ravel()[i] * denom_tot for i in range(m * p)), "Exact matmul check failed!"

    # Full 100% deterministic CRT-Z Brent tensor verification
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "v.cpp")
        exe_path = os.path.join(td, "v")
        bin_path = os.path.join(td, "s.bin")
        with open(cpp_path, "w") as f:
            f.write(CPP_VERIFIER)
        subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", cpp_path, "-o", exe_path], check=True)
        with open(bin_path, "wb") as f:
            f.write(struct.pack("<7q", m, n, p, R, lcms["u"], lcms["v"], lcms["w"]))
            f.write(mats["u"].tobytes())
            f.write(mats["v"].tobytes())
            f.write(mats["w"].tobytes())
        res = subprocess.run([exe_path, bin_path], capture_output=True, text=True, check=True)
        print(f"[PASS] {os.path.basename(npz_path)} | {res.stdout.strip()}")

if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python3 verify_fmm_records_l4rp7.py <scheme.npz> [...]")
        sys.exit(1)
    for path in sys.argv[1:]:
        verify_file(path)
