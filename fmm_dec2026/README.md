# Fast Matrix Multiplication (FMM) World Records — December 2026

**Author:** Shlok Bendkule (`l4rp7`) · **ORCID:** [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · **Portfolio:** [https://l4rp7.github.io/](https://l4rp7.github.io/)

This directory contains independently verified Fast Matrix Multiplication (FMM) rank upper-bound records discovered by **Shlok Bendkule (`l4rp7`)** in December 2026.

## 1. Exact $\mathbb{Q}$-Field Records (December 5, 2026 — 6 New Schemes)

Verified via 100% deterministic exact Chinese Remainder Theorem ($\mathbb{Z}$, three 30-bit NTT primes with product $> 1.015 \times 10^{27}$) Brent tensor verification (`verify_fmm_q_records.py`) plus exact Python integer matrix multiplication checks.

| Matrix Format $\langle m, n, p \rangle$ | Field | New Rank $R$ | Total Brent Equations Verified | Verifier |
| :--- | :---: | :---: | :---: | :--- |
| $\langle 17, 17, 18 \rangle$ | $\mathbb{Q}$ | **2,950** | 27,059,748 | `verify_fmm_q_records.py` |
| $\langle 17, 18, 18 \rangle$ | $\mathbb{Q}$ | **2,986** | 30,336,480 | `verify_fmm_q_records.py` |
| $\langle 18, 19, 20 \rangle$ | $\mathbb{Q}$ | **3,852** | 46,785,600 | `verify_fmm_q_records.py` |
| $\langle 18, 20, 20 \rangle$ | $\mathbb{Q}$ | **3,892** | 51,840,000 | `verify_fmm_q_records.py` |
| $\langle 19, 19, 20 \rangle$ | $\mathbb{Q}$ | **3,904** | 52,128,400 | `verify_fmm_q_records.py` |
| $\langle 19, 20, 20 \rangle$ | $\mathbb{Q}$ | **3,944** | 57,760,000 | `verify_fmm_q_records.py` |

*Note: The six CSR `.npz` binary tensors (`fmm_17x17x18_R2950_Q.npz` through `fmm_19x20x20_R3944_Q.npz`) are archived alongside this release; attach or pass them directly to `python3 verify_fmm_q_records.py <scheme.npz>` to reproduce the zero-error CRT-$\mathbb{Z}$ Brent certification.*

## 2. In-Repository Schemes (December 4, 2026 — 13 Schemes)

All 13 schemes below are stored directly in this folder and verified by `python3 verify_fmm_records.py`:

- **Over $\mathbb{F}_2$:** `fmm_8_8_12_r500_F2.txt`, `fmm_10_16_16_r1555_F2.txt`
- **Over $\mathbb{Q}$ / $\mathbb{Z}[1/2]$:** `fmm_6_10_25_r960_Zhalf.json.gz`, `fmm_6_16_25_r1496_Q.json.gz`
- **Over $\mathbb{Z}_T$ (Characteristic 0):** `fmm_4_15_23_r905_ZT.txt.gz`, `fmm_4_18_23_r1075_ZT.txt.gz`, `fmm_4_21_26_r1415_ZT.txt.gz`, `fmm_10_17_30_r3065_ZT.json.gz`, `fmm_10_18_29_r3100_ZT.json.gz`, `fmm_10_18_31_r3300_ZT.json.gz`, `fmm_10_19_27_r3075_ZT.json.gz`, `fmm_10_19_30_r3400_ZT.json.gz`, `fmm_10_21_23_r2885_ZT.json.gz`
