<p align="center">
  <img src="assets/banner.png" alt="Formal Conjectures Proofs" width="100%" />
</p>

<h1 align="center">Formal Conjectures &amp; Open-Problem Resolutions</h1>

<p align="center">
  <strong>65 kernel-verified Lean 4 theorems</strong> across <strong>16 <a href="https://github.com/google-deepmind/formal-conjectures">google-deepmind/formal-conjectures</a> PRs</strong>,
  <strong>7 Ramsey &amp; Van der Waerden world records</strong> (<em>R</em>(7,15)&ge;589, <em>R</em>(6,14)&ge;339, <em>W</em>(8..10,4), <em>W</em>(3,7)&ge;70,361, <em>W</em>(3,8)&ge;494,286),
  <strong>19 Fast Matrix Multiplication world records</strong> (7 over $\mathbb{Q}$, 9 over $\mathbb{Z}_T$, 1 over $\mathbb{Z}[1/2]$, 2 over $\mathbb{F}_2$),
  <strong>9 verified Erich Friedman <em>Cubes in Cubes</em> packings</strong> (<em>n</em> = 35..820, including <em>n</em> = 748&ndash;751 &amp; <em>n</em> = 820),
  <strong>4 Packomania records</strong> (<code>crc_700</code> <em>N</em> = 50, 63, 67 &amp; <code>hsp6</code> <em>N</em> = 151),
  <strong>3 CodeTables.de GF(5) linear-code records</strong> ([84,9,55]<sub>5</sub>, [83,9,54]<sub>5</sub>, [80,9,52]<sub>5</sub>),
  <strong>2 LJCR covering-design records</strong> (<em>C</em>(45,14,3)&le;58, <em>C</em>(28,13,4)&le;53),
  <strong>3 <em>Written on the Wall II</em> (Graffiti.pc) graph theory proofs</strong> (#241, #290, #432b), and
  <strong>11 settled OEIS conjectures</strong> (<strong>A212334</strong>, <strong>A189202</strong> &amp; <strong>A086766</strong> now <strong>ACCEPTED &amp; LIVE on OEIS</strong>).
</p>

<p align="center">
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-4.33.1-0F172A?style=flat-square&logoColor=7DD3FC" alt="Lean 4.33.1" /></a>
  <a href="https://doi.org/10.5281/zenodo.24713497"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.24713497.svg" alt="DOI 10.5281/zenodo.24713497" /></a>
  <a href="https://aixiv.online/abs/2612.02722"><img src="https://img.shields.io/badge/aiXiv-2612.02722-B91C1C?style=flat-square" alt="aiXiv:2612.02722" /></a>
  <img src="https://img.shields.io/badge/Mathlib-Verified-1E293B?style=flat-square&color=D4AF37" alt="Mathlib" />
  <img src="https://img.shields.io/badge/0_sorry-Kernel_Checked-059669?style=flat-square" alt="0 sorry" />
  <img src="https://img.shields.io/badge/Standard_Axioms-propext%20%7C%20choice%20%7C%20quot-0284C7?style=flat-square" alt="Standard Axioms" />
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache_2.0-475569?style=flat-square" alt="Apache 2.0" /></a>
</p>

> **Preprint (Listed on aiXiv):** Shlok Bendkule, *VeriBound: Autonomous Discovery of Record Combinatorial, Geometric, and Algebraic Bounds via Exact Verification Gates*, [**aiXiv:2612.02722**](https://aixiv.online/abs/2612.02722) ([PDF](https://aixiv.online/pdf/2612.02722v5) · [Local PDF](paper/VeriBound_Exact_Verified_Math_Bounds_2026_v5.pdf) · [LaTeX Source](paper/VeriBound_Exact_Verified_Math_Bounds_2026_v5.tex)).
>
> **Standalone Zenodo Preprints:** [*New Lower Bounds for Van der Waerden Numbers W(3,8) ≥ 494,286 and W(3,7) ≥ 70,361* (`10.5281/zenodo.25018754`)](https://doi.org/10.5281/zenodo.25018754) · [*Exact Q(√2) Packings of Unit Cubes in Cubes for n = 35 to 751* (`10.5281/zenodo.25019136`)](https://doi.org/10.5281/zenodo.25019136).

## Latest Additions (Dec 11, 2026) — Erdős Problem #1011 & OEIS Batch 3

- **Erdős Problem #1011 ($r = 4$, [`erdos-1011/`](erdos-1011/))**: Closes **59 of the 75 open orders** ($15 \le n \le 89 \to 17 \le n \le 32$) via (i) an analytic tightening of Ren–Wang–Wang–Yang (`arXiv:2404.07486v2`) reducing Theorem 1.4 ($f_4(n) = \lfloor(n-3)^2/4\rfloor + 6$) from $n \ge 90$ to **$n \ge 33$** (uniqueness $G \in \mathcal{G}(n)$ for **$n \ge 34$**, Theorem 1.5 for **$n \ge 38$**, plus patching RWWY Subcase 1.1) and (ii) dual-solver exact exhaustive verification of **$f_4(15) = 42$** (242,257 classes; unique extremal graph at $e = 41$) and **$f_4(16) = 48$** (1,555,126 classes), certified by two independent C++17 solvers (`solver1_mrv.cpp` and `solver2_mis_bipartite.cpp`) and CaDiCaL SAT/UNSAT witnesses (`verify_erdos_1011.py`).
- **OEIS Batch 3 Conjecture Proofs ([`oeis-conjectures/`](oeis-conjectures/))**: Complete self-contained proofs and exact verifier ([`verify_batch3.py`](oeis-conjectures/verify_batch3.py)) for [**A239455**](oeis-conjectures/A239455.md) (Gus Wiseman, Aug 11, 2025; verified across all 2,107 Look-and-Say partitions up to $n = 24$), [**A179929**](oeis-conjectures/A179929.md) (Peter Bala, Feb 20, 2026; sharper Carmichael period $\lambda(k/3^{v_3(k)}) \mid \phi(k)$ with exact preperiod), and [**A006531**](oeis-conjectures/A006531.md) (Peter Bala, Jan 15, 2018; semiorders mod $k$, sharper Carmichael period $\lambda(k) \mid \phi(k)$ with exact preperiod).

## Release `v1.6.0` Highlights (Dec 11, 2026) — Erdős Problem #301 World Record

- **Erdős Problem #301 (`erdos-301/`, [VERIFIED on erdosproblemaday.com](https://erdosproblemaday.com/submission/bt5932), Zenodo [`10.5281/zenodo.25083203`](https://doi.org/10.5281/zenodo.25083203))**: New dual-verified asymptotic upper bound $f(N) \le (192041/244608 + o(1))N \approx 0.78509697\,N$ on modulus $M = 1{,}441{,}440$ (beating prior dual-verified `743221/943488 ≈ 0.787738` and single-program `2599157/3302208 ≈ 0.787097`), with full reproducible witnesses and independent verifiers.

## Release `v1.5.0` Highlights (Dec 5, 2026) — 17 New Verified Open-Math Records

Release `v1.5.0` adds **17 new independently verified world records and open-problem resolutions** (plus the $m = 9$ quadratic-scaling cube packing $n = 820$) authored by **Shlok (l4rp7)**:

- **Ramsey & Van der Waerden (+3 records)**: $W(3, 7) \ge 70{,}361$ (**+21,549 / +44.1%** over 15-year-old SAT@Delft 2011 record), $W(3, 8) \ge 494{,}286$ (**+255,885 / +107.3%**, $>2\times$ 19-year-old Herwig et al. 2007 record), and classical Ramsey $R(6, 14) \ge 339$ (**+5** over `leaps-in-bounds` 334, **+45** over literature 294).
- **Fast Matrix Multiplication over $\mathbb{Q}$ (+6 records)**: $\langle 17, 17, 18 \rangle : 2950$ (**&minus;62**), $\langle 17, 18, 18 \rangle : 2986$ (**&minus;45**), $\langle 18, 19, 20 \rangle : 3852$ (**&minus;26**), $\langle 18, 20, 20 \rangle : 3892$ (**&minus;102**), $\langle 19, 19, 20 \rangle : 3904$ (**&minus;90**), and $\langle 19, 20, 20 \rangle : 3944$ (**&minus;50**), constructed via exact Oblique Hyperplane Projection Deletion from LITA over $\mathbb{Q}$ and certified with 0 errors via exact 3-prime CRT Brent tensor verification.
- **Discrete Geometry — *Cubes in Cubes* (+4 records + $n = 820$)**: $n = 748, 749, 750, 751$ inside $s = 4 + 4\sqrt{2} \approx 9.65685425$ (beating $9 + 1/\sqrt{2}$ by $5 - \frac{7}{2}\sqrt{2} \approx 0.050253$), plus $n = 820$ ($m = 9$) inside $s = 9 + 2\sqrt{2}/3 \approx 9.94280904$ via recursive L-shell decomposition in exact $\mathbb{Q}(\sqrt{2})$.
- **Packomania 6D Hypersphere Packing (+1 record)**: `hsp6` $N = 151$ with 65-digit certified radius $r = 0.296553738962\ldots$ ($\rho = 0.102706367947\ldots$, $\Delta r = +2.4656 \times 10^{-5}$).
- **CodeTables.de $\mathbb{F}_5$ Linear Code (+1 record)**: $[80, 9, 52]_5$ quasi-cyclic code ($A_{52} = 520$), breaking an 18.5-year-old bound ($d = 51$, May 2008) with exhaustive verification over all $1,953,124$ nonzero codewords.
- **La Jolla Covering Repository (+1 record)**: $C(28, 13, 4) \le 53$, improving K. Fadlaoui's 2008 bound ($54 \to 53$) with 0 uncovered 4-tuples.
- **Written on the Wall II (+1 proof)**: Complete proof of **Conjecture 241** (announced Feb 23, 2007; open 19+ years) via a strictly stronger general closed-neighborhood component lower bound for total domination.
- **OEIS Milestone**: Proofs on [**A212334**](https://oeis.org/A212334), [**A189202**](https://oeis.org/A189202), and [**A086766**](https://oeis.org/A086766) are now **ACCEPTED & LIVE on OEIS**.

---

### A. Ramsey & Van der Waerden World Records (`ramsey_vdw_dec2026/`)

Seven combinatorial lower-bound world records with exact witnesses, metadata, and independent zero-error verifiers ([`verify_ramsey_vdw.py`](ramsey_vdw_dec2026/verify_ramsey_vdw.py), [`verify_vdw_records.py`](ramsey_vdw_dec2026/verify_vdw_records.py), [`verify_ramsey_6_14_339.py`](ramsey_vdw_dec2026/verify_ramsey_6_14_339.py), [`dual_verify_ramsey_6_14_339.cpp`](ramsey_vdw_dec2026/dual_verify_ramsey_6_14_339.cpp)):

| Constant | New Bound | Previous Best | Improvement | Witness | Release / Upstream |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **$W(3, 8)$** | **$\ge 494{,}286$** | $238{,}401$ (Herwig et al. 2007) | **+255,885 (+107.3%)** | [`van-der-waerden-3-8-lower-494286.txt.xz`](ramsey_vdw_dec2026/van-der-waerden-3-8-lower-494286.txt.xz) · [`.yml`](ramsey_vdw_dec2026/van-der-waerden-3-8-lower-494286.yml) | `v1.5.0` (Dec 5, 2026) |
| **$W(3, 7)$** | **$\ge 70{,}361$** | $48{,}812$ (SAT@Delft 2011) | **+21,549 (+44.1%)** | [`van-der-waerden-3-7-lower-70361.txt.xz`](ramsey_vdw_dec2026/van-der-waerden-3-7-lower-70361.txt.xz) · [`.yml`](ramsey_vdw_dec2026/van-der-waerden-3-7-lower-70361.yml) | `v1.5.0` (Dec 5, 2026) |
| **$R(6, 14)$** | **$\ge 339$** | $334$ (lit. $294$) | **+5 (+45 vs. lit.)** | [`ramsey-6-14-lower-339.g6`](ramsey_vdw_dec2026/ramsey-6-14-lower-339.g6) · [`.yml`](ramsey_vdw_dec2026/ramsey-6-14-lower-339.yml) | `v1.5.0` (Dec 5, 2026) |
| **$R(7, 15)$** | **$\ge 589$** | $553$ | **+36** | [`ramsey-7-15-lower-589.g6`](ramsey_vdw_dec2026/ramsey-7-15-lower-589.g6) · [`.yml`](ramsey_vdw_dec2026/ramsey-7-15-lower-589.yml) | [leaps-in-bounds #241](https://github.com/daniel-munro/leaps-in-bounds/pull/241) |
| **$W(8, 4)$** | **$\ge 14{,}504$** | $11{,}868$ | **+2,636 (+22.2%)** | [`van-der-waerden-8-4-lower-14504.txt`](ramsey_vdw_dec2026/van-der-waerden-8-4-lower-14504.txt) · [`.yml`](ramsey_vdw_dec2026/van-der-waerden-8-4-lower-14504.yml) | [leaps-in-bounds #242](https://github.com/daniel-munro/leaps-in-bounds/pull/242) |
| **$W(9, 4)$** | **$\ge 29{,}602$** | $29{,}494$ | **+108** | [`van-der-waerden-9-4-lower-29602.txt`](ramsey_vdw_dec2026/van-der-waerden-9-4-lower-29602.txt) · [`.yml`](ramsey_vdw_dec2026/van-der-waerden-9-4-lower-29602.yml) | [leaps-in-bounds #242](https://github.com/daniel-munro/leaps-in-bounds/pull/242) |
| **$W(10, 4)$** | **$\ge 48{,}903$** | $48{,}900$ | **+3** | [`van-der-waerden-10-4-lower-48903.txt`](ramsey_vdw_dec2026/van-der-waerden-10-4-lower-48903.txt) · [`.yml`](ramsey_vdw_dec2026/van-der-waerden-10-4-lower-48903.yml) | [leaps-in-bounds #242](https://github.com/daniel-munro/leaps-in-bounds/pull/242) |

### B. Fast Matrix Multiplication World Records (`fmm_dec2026/`)

Nineteen exact bilinear matrix multiplication schemes $\langle M, N, P \rangle : R$ verified with **0 errors** across all exact Brent tensor equations by [`verify_fmm_records_l4rp7.py`](fmm_dec2026/verify_fmm_records_l4rp7.py) (`v1.5.0` $\mathbb{Q}$ records) and [`verify_fmm_records.py`](fmm_dec2026/verify_fmm_records.py) (`v1.4.0` records):

| Format $\langle M, N, P \rangle$ | New Rank $R$ | Prev. SOTA | $\Delta R$ | Ring / Field | Scheme File |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **$\langle 17, 17, 18 \rangle$** | **2950** | 3012 | **&minus;62** | $\mathbb{Q}$ (LITA Oblique Projection) | [`fmm_17x17x18_R2950_Q_l4rp7.npz`](fmm_dec2026/fmm_17x17x18_R2950_Q_l4rp7.npz) |
| **$\langle 17, 18, 18 \rangle$** | **2986** | 3031 | **&minus;45** | $\mathbb{Q}$ (LITA Oblique Projection) | [`fmm_17x18x18_R2986_Q_l4rp7.npz`](fmm_dec2026/fmm_17x18x18_R2986_Q_l4rp7.npz) |
| **$\langle 18, 19, 20 \rangle$** | **3852** | 3878 | **&minus;26** | $\mathbb{Q}$ (LITA Oblique Projection) | [`fmm_18x19x20_R3852_Q_l4rp7.npz`](fmm_dec2026/fmm_18x19x20_R3852_Q_l4rp7.npz) |
| **$\langle 18, 20, 20 \rangle$** | **3892** | 3994 | **&minus;102** | $\mathbb{Q}$ (LITA Oblique Projection) | [`fmm_18x20x20_R3892_Q_l4rp7.npz`](fmm_dec2026/fmm_18x20x20_R3892_Q_l4rp7.npz) |
| **$\langle 19, 19, 20 \rangle$** | **3904** | 3994 | **&minus;90** | $\mathbb{Q}$ (LITA Oblique Projection) | [`fmm_19x19x20_R3904_Q_l4rp7.npz`](fmm_dec2026/fmm_19x19x20_R3904_Q_l4rp7.npz) |
| **$\langle 19, 20, 20 \rangle$** | **3944** | 3994 | **&minus;50** | $\mathbb{Q}$ (LITA Oblique Projection) | [`fmm_19x20x20_R3944_Q_l4rp7.npz`](fmm_dec2026/fmm_19x20x20_R3944_Q_l4rp7.npz) |
| **$\langle 6, 16, 25 \rangle$** | **1496** | 1498 | **&minus;2** | $\mathbb{Q}$ (2-adic Hensel lift) | [`fmm_6_16_25_r1496_Q.json.gz`](fmm_dec2026/fmm_6_16_25_r1496_Q.json.gz) |
| **$\langle 4, 15, 23 \rangle$** | **905** | 912 | **&minus;7** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_4_15_23_r905_ZT.txt.gz`](fmm_dec2026/fmm_4_15_23_r905_ZT.txt.gz) |
| **$\langle 4, 18, 23 \rangle$** | **1075** | 1084 | **&minus;9** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_4_18_23_r1075_ZT.txt.gz`](fmm_dec2026/fmm_4_18_23_r1075_ZT.txt.gz) |
| **$\langle 4, 21, 26 \rangle$** | **1415** | 1422 | **&minus;7** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_4_21_26_r1415_ZT.txt.gz`](fmm_dec2026/fmm_4_21_26_r1415_ZT.txt.gz) |
| **$\langle 10, 17, 30 \rangle$** | **3065** | 3081 | **&minus;16** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_10_17_30_r3065_ZT.json.gz`](fmm_dec2026/fmm_10_17_30_r3065_ZT.json.gz) |
| **$\langle 10, 18, 29 \rangle$** | **3100** | 3120 | **&minus;20** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_10_18_29_r3100_ZT.json.gz`](fmm_dec2026/fmm_10_18_29_r3100_ZT.json.gz) |
| **$\langle 10, 18, 31 \rangle$** | **3300** | 3320 | **&minus;20** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_10_18_31_r3300_ZT.json.gz`](fmm_dec2026/fmm_10_18_31_r3300_ZT.json.gz) |
| **$\langle 10, 21, 23 \rangle$** | **2885** | 2908 | **&minus;23** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_10_21_23_r2885_ZT.json.gz`](fmm_dec2026/fmm_10_21_23_r2885_ZT.json.gz) |
| **$\langle 10, 19, 27 \rangle$** | **3075** | 3104 | **&minus;29** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_10_19_27_r3075_ZT.json.gz`](fmm_dec2026/fmm_10_19_27_r3075_ZT.json.gz) |
| **$\langle 10, 19, 30 \rangle$** | **3400** | 3432 | **&minus;32** | $\mathbb{Z}_T = \{-1, 0, 1\}$ | [`fmm_10_19_30_r3400_ZT.json.gz`](fmm_dec2026/fmm_10_19_30_r3400_ZT.json.gz) |
| **$\langle 6, 10, 25 \rangle$** | **960** | 966 | **&minus;6** | $\mathbb{Z}[1/2]$ | [`fmm_6_10_25_r960_Zhalf.json.gz`](fmm_dec2026/fmm_6_10_25_r960_Zhalf.json.gz) |
| **$\langle 8, 8, 12 \rangle$** | **500** | 504 | **&minus;4** | $\mathbb{F}_2$ | [`fmm_8_8_12_r500_F2.txt`](fmm_dec2026/fmm_8_8_12_r500_F2.txt) |
| **$\langle 10, 16, 16 \rangle$** | **1555** | 1560 | **&minus;5** | $\mathbb{F}_2$ | [`fmm_10_16_16_r1555_F2.txt`](fmm_dec2026/fmm_10_16_16_r1555_F2.txt) |

---

## December 2026 Open-Problem Resolutions (`open_resolutions_dec2026/`)

### 1. Verified *Cubes in Cubes* Records & Quadratic Scaling Family (Erich Friedman, Dec 2026)

All packings below are independently verified with zero pairwise overlaps via exact $\mathbb{Q}(\sqrt{2})$ arithmetic or 50/65-digit Separating Axis Theorem (SAT) certificates, with $n = 35, 36, 86, 156, 258$ credited on Erich Friedman's [*Cubes in Cubes*](https://erich-friedman.github.io/packing/cubincub/) (December 2026):

| $n$ | Container Side $s$ | Exact Verifier | Coordinates / Render | Verification & Record Margin |
| :--- | :--- | :--- | :--- | :--- |
| **35** | $3.887588875514$ | [`verify_35_cubes_tight_exact.py`](open_resolutions_dec2026/verify_35_cubes_tight_exact.py) | [`friedman_35_cubes_tight_isometric.png`](open_resolutions_dec2026/friedman_35_cubes_tight_isometric.png) | 0 / 595 overlaps (50-digit SAT); tightened from original $3 + 2\sqrt{2}/3$ record |
| **36** | $3 + \frac{2\sqrt{2}}{3} \approx 3.942809$ | [`verify_36_cubes_exact.py`](open_resolutions_dec2026/verify_36_cubes_exact.py) | [`friedman_36_cubes_isometric.png`](open_resolutions_dec2026/friedman_36_cubes_isometric.png) | 0 / 630 overlaps in exact $\mathbb{Q}(\sqrt{2})$ |
| **86** | $4 + \frac{2\sqrt{2}}{3} \approx 4.942809$ | [`verify_86_cubes_exact.py`](open_resolutions_dec2026/verify_86_cubes_exact.py) | [`friedman_86_cubes_isometric.png`](open_resolutions_dec2026/friedman_86_cubes_isometric.png) | 0 / 3,655 overlaps in exact $\mathbb{Q}(\sqrt{2})$; beats $n = 76$ by **+10 cubes** |
| **156** | $5 + \frac{2\sqrt{2}}{3} \approx 5.942809$ | [`verify_156_cubes_exact.py`](open_resolutions_dec2026/verify_156_cubes_exact.py) | [`friedman_156_cubes_isometric.png`](open_resolutions_dec2026/friedman_156_cubes_isometric.png) | 0 / 12,090 overlaps in exact $\mathbb{Q}(\sqrt{2})$; beats $s = 6$ for $n = 146\text{--}156$ |
| **258** | $6 + \frac{2\sqrt{2}}{3} \approx 6.942809$ | [`verify_258_cubes_exact.py`](open_resolutions_dec2026/verify_258_cubes_exact.py) | [`friedman_258_cubes_isometric.png`](open_resolutions_dec2026/friedman_258_cubes_isometric.png) | 0 / 33,153 overlaps in exact $\mathbb{Q}(\sqrt{2})$; beats $s = 7$ for $n = 247\text{--}258$ |
| **397** | $7 + \frac{2\sqrt{2}}{3} \approx 7.942809$ | [`verify_397_cubes_exact.py`](open_resolutions_dec2026/verify_397_cubes_exact.py) | [`friedman_397_cubes_isometric.png`](open_resolutions_dec2026/friedman_397_cubes_isometric.png) | 0 / 78,606 overlaps in exact $\mathbb{Q}(\sqrt{2})$; $m = 7$ quadratic-family packing |
| **584** | $8 + \frac{2\sqrt{2}}{3} \approx 8.942809$ | [`verify_584_cubes_exact.py`](open_resolutions_dec2026/verify_584_cubes_exact.py) | [`friedman_584_cubes_isometric.png`](open_resolutions_dec2026/friedman_584_cubes_isometric.png) | 0 / 170,236 overlaps in exact $\mathbb{Q}(\sqrt{2})$; $m = 8$ quadratic-family packing |
| **748–751** | $4 + 4\sqrt{2} \approx 9.656854$ | [`cubincub_751_s_4plus4sqrt2_verifier.py`](open_resolutions_dec2026/cubincub_751_s_4plus4sqrt2_verifier.py) | [`cubincub_751_s_4plus4sqrt2_coords.txt`](open_resolutions_dec2026/cubincub_751_s_4plus4sqrt2_coords.txt) · [`.png`](open_resolutions_dec2026/cubincub_751_s_4plus4sqrt2.png) | **4 new records** (`v1.5.0`): beats $9 + 1/\sqrt{2}$ by $5 - \frac{7}{2}\sqrt{2} \approx 0.050253$ (exact $\mathbb{Q}(\sqrt{2})$ + 65-digit `mpmath`) |
| **820** | $9 + \frac{2\sqrt{2}}{3} \approx 9.942809$ | [`verify_s9_plus_2sqrt2_over_3.py`](open_resolutions_dec2026/verify_s9_plus_2sqrt2_over_3.py) | [`cubes_s9_plus_2sqrt2_over_3_N820.txt`](open_resolutions_dec2026/cubes_s9_plus_2sqrt2_over_3_N820.txt) | 0 / 335,790 overlaps (`v1.5.0`, $m = 9$ recursive L-shell in exact $\mathbb{Q}(\sqrt{2})$ + 50-digit `mpmath`) |

- **Quadratic Scaling Law & Manuscript**: The family satisfies $N_0(m) \ge m^3 + 6\lfloor(m - 1)^2 / 4\rfloor$ inside $s = m + 2\sqrt{2}/3$ — full proof and analysis in [`2026_Cubes_in_Cubes_Quadratic_Packing.pdf`](open_resolutions_dec2026/2026_Cubes_in_Cubes_Quadratic_Packing.pdf) · [`2026_Cubes_in_Cubes_Quadratic_Packing.tex`](open_resolutions_dec2026/2026_Cubes_in_Cubes_Quadratic_Packing.tex).
- **Archival / Intermediate Constructions**:
  - Original $n = 35$ record at $s = 3 + 2\sqrt{2}/3$: [`2026_35_Unit_Cubes_Packing.pdf`](open_resolutions_dec2026/2026_35_Unit_Cubes_Packing.pdf), [`verify_35_cubes_exact.py`](open_resolutions_dec2026/verify_35_cubes_exact.py), [`friedman_35_cubes_isometric.png`](open_resolutions_dec2026/friedman_35_cubes_isometric.png), [`friedman_35_cubes_breakdown.png`](open_resolutions_dec2026/friedman_35_cubes_breakdown.png)
  - Intermediate $n = 82$ construction (superseded by $n = 86$): [`2026_82_Unit_Cubes_Packing.pdf`](open_resolutions_dec2026/2026_82_Unit_Cubes_Packing.pdf), [`verify_82_cubes_exact.py`](open_resolutions_dec2026/verify_82_cubes_exact.py), [`friedman_82_cubes_isometric.png`](open_resolutions_dec2026/friedman_82_cubes_isometric.png)
  - Intermediate $n = 155$ construction (superseded by $n = 156$): [`verify_155_cubes_exact.py`](open_resolutions_dec2026/verify_155_cubes_exact.py), [`friedman_155_cubes_isometric.png`](open_resolutions_dec2026/friedman_155_cubes_isometric.png)

### 2. Cross-Platform Verified Records: Packomania, CodeTables.de & LJCR (Dec 2026)

| Platform | Record | Data / Script | Independent Verifier | Verification Summary |
| :--- | :--- | :--- | :--- | :--- |
| **Packomania `hsp6`** (`v1.5.0`) | $N = 151$ (6D hyperspheres in unit 6D hypersphere): $r = 0.296553738962\ldots$, $\rho = 0.102706367947\ldots$ ($\Delta r = +2.4656 \times 10^{-5}$ over `0.296529083275`) | [`hsp6_151_record_shlok_l4rp7.txt`](open_resolutions_dec2026/hsp6_151_record_shlok_l4rp7.txt) | [`verify_hsp6_151_65digit_shlok_l4rp7.py`](open_resolutions_dec2026/verify_hsp6_151_65digit_shlok_l4rp7.py) | 65-digit `mpmath` (90-digit working precision): 0 overlaps, 0 boundary violations across all 151 6D centers |
| **Packomania `crc_700`** | $N = 50$: $r = 0.05951402360159298\ldots$ (beats `0.05939183126502771172`)<br>$N = 63$: $r = 0.05339241953276024\ldots$ (beats `0.05333397221530244250`)<br>$N = 67$: $r = 0.05179278614758979\ldots$ (beats `0.05176308676332392962`) | [`packomania_crc700_N50_N63_N67.txt`](open_resolutions_dec2026/packomania_crc700_N50_N63_N67.txt) | [`verify_packomania_crc700.py`](open_resolutions_dec2026/verify_packomania_crc700.py) | 65-digit `mpmath` certification on $[-0.5, 0.5] \times [-0.35, 0.35]$: 0 overlaps, 0 boundary violations across all 3 packings |
| **CodeTables.de ($\mathbb{F}_5$)** (`v1.5.0`) | $[80, 9, 52]_5$ ($A_{52} = 520$, quasi-cyclic index 4, co-index 20; beats 18.5-year-old $d = 51$) | [`codetables_80_9_52_F5_generator_matrix.txt`](open_resolutions_dec2026/codetables_80_9_52_F5_generator_matrix.txt) · [`proof_summary_80_9_52_F5.md`](open_resolutions_dec2026/proof_summary_80_9_52_F5.md) | [`verify_80_9_52_F5.py`](open_resolutions_dec2026/verify_80_9_52_F5.py) | Exact rank 9 and exhaustive check of all $1,953,124$ nonzero codewords (0 codewords of weight $< 52$) |
| **CodeTables.de ($\mathbb{F}_5$)** | $[84, 9, 55]_5$ ($A_{55} = 2100$) & punctured $[83, 9, 54]_5$ ($A_{54} = 1372$) | [`codetables_gf5_84_9_55.magma`](open_resolutions_dec2026/codetables_gf5_84_9_55.magma) | [`verify_codetables_gf5_84_9_55.py`](open_resolutions_dec2026/verify_codetables_gf5_84_9_55.py) | Exact rank 9 and exhaustive check of all 488,281 projective codewords (1,953,124 nonzero codewords) |
| **La Jolla Covering Repository (LJCR)** (`v1.5.0`) | $C(28, 13, 4) \le 53$ (beats K. Fadlaoui 2008 record $54$) | [`C_28_13_4_B53_blocks.txt`](open_resolutions_dec2026/C_28_13_4_B53_blocks.txt) | [`verify_C_28_13_4_B53.py`](open_resolutions_dec2026/verify_C_28_13_4_B53.py) · [`.cpp`](open_resolutions_dec2026/verify_C_28_13_4_B53.cpp) | 53 blocks of size 13 covering all $\binom{28}{4} = 20,475$ 4-tuples (0 uncovered 4-tuples) |
| **La Jolla Covering Repository (LJCR)** | $C(45, 14, 3) \le 58$ | [`ljcr_C_45_14_3_b58.txt`](open_resolutions_dec2026/ljcr_C_45_14_3_b58.txt) | [`verify_ljcr_C_45_14_3_b58.py`](open_resolutions_dec2026/verify_ljcr_C_45_14_3_b58.py) | 58 blocks of size 14 covering all $\binom{45}{3} = 14,190$ triples (0 uncovered triples) |

### 3. Three *Written on the Wall II* (Graffiti.pc) Graph Theory Conjectures Proved

| Conjecture | Statement | Files |
| :--- | :--- | :--- |
| **Conjecture 241** (2007, `v1.5.0`) | $\gamma_t(G) \ge \lfloor c(G[N[S]]) + \mathrm{dist}_{\mathrm{avg}}(C) \rfloor$ for every tree $G$ ($n \ge 2$), proved via a strictly stronger general closed-neighborhood component lower bound for all isolate-free graphs | [`WOWII_Conjecture_241_Proof_Shlok_l4rp7.md`](open_resolutions_dec2026/WOWII_Conjecture_241_Proof_Shlok_l4rp7.md) · [`verify_wowii_241.py`](open_resolutions_dec2026/verify_wowii_241.py) |
| **Conjecture 290** (2007) | $\gamma_t(G) \le k \cdot \Delta(G)$ for every connected graph $G$ with $n \ge 3$ | [`2026_WOWII_Conjecture_290_LaTeX.pdf`](open_resolutions_dec2026/2026_WOWII_Conjecture_290_LaTeX.pdf) · [`2026_WOWII_Conjecture_290_LaTeX.tex`](open_resolutions_dec2026/2026_WOWII_Conjecture_290_LaTeX.tex) · [`2026_WOWII_Conjecture_290_Proof.pdf`](open_resolutions_dec2026/2026_WOWII_Conjecture_290_Proof.pdf) |
| **Conjecture 432b** (2010) | $i(G) \le \|V - N(P)\| + \min_v(\mathrm{dist}_{\mathrm{even}}(v) - \mathrm{dist}_{\mathrm{odd}}(v))\cdot\chi_{\mathrm{bipartite}}(G)$ for $n \ge 3$ (31,826 graphs verified) | [`2026_WOWII_Conjecture_432b_LaTeX.pdf`](open_resolutions_dec2026/2026_WOWII_Conjecture_432b_LaTeX.pdf) · [`2026_WOWII_Conjecture_432b_LaTeX.tex`](open_resolutions_dec2026/2026_WOWII_Conjecture_432b_LaTeX.tex) · [`verify_wowii_432b.py`](open_resolutions_dec2026/verify_wowii_432b.py) |

### 4. Open OEIS Conjectures Resolved & Accepted Live on OEIS (Dec 2026)

**LIVE / ACCEPTED on OEIS**: Proofs on [**A212334**](https://oeis.org/A212334) (`proofs/oeis/A212334.lean`), [**A189202**](https://oeis.org/A189202) (`OEIS_Comments_Dec2026.md`), and [**A086766**](https://oeis.org/A086766) (`proofs/oeis/A086766.lean`) are now **accepted and live on OEIS**.

Full proofs and counterexample write-ups for the 7 Dec 2026 comment resolutions are collected in [`OEIS_Comments_Dec2026.md`](open_resolutions_dec2026/OEIS_Comments_Dec2026.md):

| OEIS | Status | Reference |
| :--- | :--- | :--- |
| [A189202](https://oeis.org/A189202) | **Proved · ACCEPTED / LIVE on OEIS** | [`OEIS_Comments_Dec2026.md`](open_resolutions_dec2026/OEIS_Comments_Dec2026.md) |
| [A228885](https://oeis.org/A228885) | **Proved** | [`OEIS_Comments_Dec2026.md`](open_resolutions_dec2026/OEIS_Comments_Dec2026.md) |
| [A074216](https://oeis.org/A074216) | **Proved** | [`OEIS_Comments_Dec2026.md`](open_resolutions_dec2026/OEIS_Comments_Dec2026.md) |
| [A060264](https://oeis.org/A060264) | **Proved** | [`OEIS_Comments_Dec2026.md`](open_resolutions_dec2026/OEIS_Comments_Dec2026.md) |
| [A059442](https://oeis.org/A059442) | **Disproved** | [`OEIS_Comments_Dec2026.md`](open_resolutions_dec2026/OEIS_Comments_Dec2026.md) |
| [A239455](https://oeis.org/A239455) | **Proved** | [`OEIS_Comments_Dec2026.md`](open_resolutions_dec2026/OEIS_Comments_Dec2026.md) |
| [A179929](https://oeis.org/A179929) | **Proved** | [`OEIS_Comments_Dec2026.md`](open_resolutions_dec2026/OEIS_Comments_Dec2026.md) |

---

## Repository Layout

```text
.
├── assets/
│   └── banner.png               # Dark-mode hero banner
├── ramsey_vdw_dec2026/          # 7 Ramsey & VdW records: R(7,15)>=589, R(6,14)>=339, W(8..10,4), W(3,7)>=70361, W(3,8)>=494286 + Python/C++ verifiers
├── fmm_dec2026/                 # 19 Fast Matrix Multiplication world records (7 Q, 9 Z_T, 1 Z[1/2], 2 F_2) + exact verifiers
├── open_resolutions_dec2026/    # Cubes-in-Cubes (n=35..820 + paper), Packomania (crc_700 + hsp6 N=151), CodeTables GF(5), LJCR, WOW-II (#241, #290, #432b), OEIS
├── proofs/
│   ├── oeis/                    # 36 Lean 4 proofs & disproofs of OEIS conjectures (A212334 & A086766 LIVE on OEIS)
│   ├── wikipedia/               # 10 Lean 4 proofs of Wikipedia theorems & conjectures
│   ├── erdos/                   #  8 Lean 4 proofs of Erdős problems
│   ├── arxiv/                   #  6 Lean 4 proofs of recent arXiv preprint results
│   └── papers/                  #  1 Lean 4 proof of a published journal paper
├── oeis-conjectures/            #  4 complete mathematical write-ups for live OEIS conjectures
├── CITATION.cff                 # Zenodo DOI 10.5281/zenodo.24713498 citation metadata
├── formalization.yaml           # Lean 4 toolchain & verification manifest
├── lean-toolchain               # Pinned Lean 4 toolchain (v4.33.1)
└── LICENSE                      # Apache 2.0
```

## Verification Guarantee

Every formalized proof targets **Lean `v4.33.1`** with **Mathlib** (**65 kernel-verified theorems** across **16 `google-deepmind/formal-conjectures` PRs**) and is verified against the Lean 4 kernel:

- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`** in solved declarations
- **Standard axioms only**: `#print axioms` restricted to `[propext, Classical.choice, Quot.sound]`
- Clean compilation under `lake --wfail build`

---

## Proof Catalog

### OEIS (`proofs/oeis/` — 36 files)

| OEIS | Proof File | Key Declarations | Sequence / Summary |
| :--- | :--- | :--- | :--- |
| [A001223](https://oeis.org/A001223) | [`A001223.lean`](proofs/oeis/A001223.lean) | `conjecture` | Differences between consecutive primes |
| [A003625](https://oeis.org/A003625) | [`A003625.lean`](proofs/oeis/A003625.lean) | `conjecture` | Primes congruent to 3, 5, or 6 (mod 7) |
| [A008578](https://oeis.org/A008578) | [`A008578.lean`](proofs/oeis/A008578.lean) | `conjecture` | Prime numbers at the start of the 20th century (1 and primes) |
| [A051903](https://oeis.org/A051903) | [`A051903.lean`](proofs/oeis/A051903.lean) | `conjecture2`, `conjecture3` | Maximum exponent in prime factorization of n |
| [A060841](https://oeis.org/A060841) | [`A060841.lean`](proofs/oeis/A060841.lean) | `conjecture2` | Conjecture on integer sequence A060841 |
| [A063880](https://oeis.org/A063880) | [`A063880.lean`](proofs/oeis/A063880.lean) | `exists_primitive_of_a` | Primitive elements associated with A063880 |
| [A078590](https://oeis.org/A078590) | [`A078590.lean`](proofs/oeis/A078590.lean) | `conjecture` | Recurrence a(n) = (2^a(n-1) + 1) / a(n-2) |
| [A084046](https://oeis.org/A084046) | [`A084046.lean`](proofs/oeis/A084046.lean) | `conjecture` | Smallest prime of the form k^n - n |
| [A086766](https://oeis.org/A086766) | [`A086766.lean`](proofs/oeis/A086766.lean) | `conjecture2` (disproof · **LIVE on OEIS**) | Smallest r where r-fold concatenation of n followed by 1 is prime |
| [A087719](https://oeis.org/A087719) | [`A087719.lean`](proofs/oeis/A087719.lean) | `a_exists`, `a_formula` | Smallest prime factor threshold crossing sequence |
| [A093456](https://oeis.org/A093456) | [`A093456.lean`](proofs/oeis/A093456.lean) | `conjecture` | Product of composites between triangular bounds |
| [A105751](https://oeis.org/A105751) | [`A105751.lean`](proofs/oeis/A105751.lean) | `prime_divides_some_term`, `conjecture` | Prime divisibility in sequence A105751 |
| [A112970](https://oeis.org/A112970) | [`A112970.lean`](proofs/oeis/A112970.lean) | `conjecture1`–`conjecture3` | Generalized Stern sequence recurrence |
| [A113250](https://oeis.org/A113250) | [`A113250.lean`](proofs/oeis/A113250.lean) | `conjecture` | 4th-order linear recurrence (m = 4, signature -4, 0, 64, 256) |
| [A113252](https://oeis.org/A113252) | [`A113252.lean`](proofs/oeis/A113252.lean) | `conjecture` | 4th-order linear recurrence (m = 6) |
| [A113254](https://oeis.org/A113254) | [`A113254.lean`](proofs/oeis/A113254.lean) | `a_odd_is_square` | 4th-order linear recurrence (m = 8); odd terms are squares |
| [A113255](https://oeis.org/A113255) | [`A113255.lean`](proofs/oeis/A113255.lean) | `conjecture` | 4th-order linear recurrence (m = 9) |
| [A129365](https://oeis.org/A129365) | [`A129365.lean`](proofs/oeis/A129365.lean) | `conjecture1`–`conjecture4` | GCD product ratio over factorial powers |
| [A189286](https://oeis.org/A189286) | [`A189286.lean`](proofs/oeis/A189286.lean) | `conjecture_1`, `conjecture_3` | 2-adic valuation of binomial sum ratio |
| [A189409](https://oeis.org/A189409) | [`A189409.lean`](proofs/oeis/A189409.lean) | `conjecture_1` (disproof) | Primorial square plus one; counterexample at n = 9 |
| [A194806](https://oeis.org/A194806) | [`A194806.lean`](proofs/oeis/A194806.lean) | `a_div_prime_counting_bounded` | Smallest subset S of {1..n} with S·S covering {1..n} |
| [A206911](https://oeis.org/A206911) | [`A206911.lean`](proofs/oeis/A206911.lean) | `conjecture_1`, `conjecture_2` | Joint ranking of harmonic partial sums and log(k+1) |
| [A211417](https://oeis.org/A211417) | [`A211417.lean`](proofs/oeis/A211417.lean) | 6 divisibility theorems | Integral factorial ratio (30n)! n! / ((15n)! (10n)! (6n)!) |
| [A211420](https://oeis.org/A211420) | [`A211420.lean`](proofs/oeis/A211420.lean) | `conjecture_1`–`conjecture_4` | Integral factorial ratio (8n)! n! / ((4n)! (3n)! (2n)!) |
| [A212334](https://oeis.org/A212334) | [`A212334.lean`](proofs/oeis/A212334.lean) | `conjecture_1` (**LIVE on OEIS**) | 4-ary words; Wolstenholme & Chu-Vandermonde congruence mod p^5 |
| [A248802](https://oeis.org/A248802) | [`A248802.lean`](proofs/oeis/A248802.lean) | `a_ten_mul_add_two_eq` | Smallest prime factor of 2^(2^n + 2) + 3 |
| [A256012](https://oeis.org/A256012) | [`A256012.lean`](proofs/oeis/A256012.lean) | `a_pos_of_gt` | Partitions of n into distinct non-squarefree parts |
| [A282779](https://oeis.org/A282779) | [`A282779.lean`](proofs/oeis/A282779.lean) | `periodOfPowerMod_eq` | Period of cubes modulo n |
| [A289411](https://oeis.org/A289411) | [`A289411.lean`](proofs/oeis/A289411.lean) | `a_symm` | Partial sums of sign(s_10(5k) - s_10(k)) |
| [A368626](https://oeis.org/A368626) | [`A368626.lean`](proofs/oeis/A368626.lean) | `conjecture` | Generating function A(x) = 1 + x(A(x)^2 - A(-x)^2)/2 + x(A(x)^3 + A(-x)^3)/2 |
| [A368628](https://oeis.org/A368628) | [`A368628.lean`](proofs/oeis/A368628.lean) | `conjecture` | Generating function A(x) = 1 + x(A(x)^2 - A(-x)^2)/2 + x(A(x)^4 + A(-x)^4)/2 |
| [A368629](https://oeis.org/A368629) | [`A368629.lean`](proofs/oeis/A368629.lean) | `conjecture` | Generating function A(x) = 1 + x(A(x)^2 + A(-x)^2)/2 + x(A(x)^4 - A(-x)^4)/2 |
| [A368633](https://oeis.org/A368633) | [`A368633.lean`](proofs/oeis/A368633.lean) | `conjecture_1` | Generating function A(x) = 1 + 2xA(x)^2 - xA(-x)^2 |
| [A368634](https://oeis.org/A368634) | [`A368634.lean`](proofs/oeis/A368634.lean) | `conjecture` | Generating function A(x) = 1 + x(3A(x)^2 - A(-x)^2)/2 |
| [A368635](https://oeis.org/A368635) | [`A368635.lean`](proofs/oeis/A368635.lean) | `conjecture` | Generating function A(x) = 1 + 3xA(x)^2 - 2xA(-x)^2 |
| [A397588](https://oeis.org/A397588) | [`A397588.lean`](proofs/oeis/A397588.lean) | `conjecture_parity`, `three_dvd_a` | Seiichi Manyama recurrence A(x) = x + (xA(x)^2)' |

### Wikipedia (`proofs/wikipedia/` — 10 files)

| Topic | Proof File | Key Declarations | Summary |
| :--- | :--- | :--- | :--- |
| Busy Beaver | [`BusyBeaver.lean`](proofs/wikipedia/BusyBeaver.lean) | `BB_1`–`BB_5` | Maximum halting steps for n-state, 2-symbol Turing machines |
| Pollock's Conjecture | [`PollocksConjecture.lean`](proofs/wikipedia/PollocksConjecture.lean) | `pollock_tetrahedral.ncard_exceptions` | Sums of tetrahedral numbers and known exception bounds |
| Proth's Theorem | [`ProthPrime.lean`](proofs/wikipedia/ProthPrime.lean) | `proth_primality_criterion` | Proth's 1878 primality criterion for $k \cdot 2^n + 1$ |
| Ramsey Number $R(3,3)$ | [`RamseyNumbers_R33.lean`](proofs/wikipedia/RamseyNumbers_R33.lean) | `ramsey_number_three_three` | Exact determination $R(3,3) = 6$ |
| Ramsey Number $R(3,4)$ | [`RamseyNumbers_R34.lean`](proofs/wikipedia/RamseyNumbers_R34.lean) | `ramsey_number_three_four` | Exact determination $R(3,4) = 9$ via 3-regular circulant on $\mathbb{Z}/8\mathbb{Z}$ |
| Rowland's Sequence | [`RowlandSequence.lean`](proofs/wikipedia/RowlandSequence.lean) | `rowland_diff_eq_one_or_prime` | Rowland's 2008 prime-generating recurrence theorem |
| Square Packing | [`SquarePacking.lean`](proofs/wikipedia/SquarePacking.lean) | `eleven_square_packing_in_square_bound`, `seventeen_square_packing_in_square_bound` | Minimal square side-length bounds for unit square packing |
| Sumner's Conjecture | [`SumnerUniversalTournamentConjecture.lean`](proofs/wikipedia/SumnerUniversalTournamentConjecture.lean) | `sumner_conjecture.variants.sharp` | Sharpness of the $2n - 2$ bound via out-star construction |
| Thābit Numbers | [`ThabitNumber.lean`](proofs/wikipedia/ThabitNumber.lean) | `thabit_amicable_rule` | Thābit ibn Qurra's amicable number theorem |
| Total Coloring | [`TotalColoringConjecture.lean`](proofs/wikipedia/TotalColoringConjecture.lean) | `total_coloring_conjecture.variants.complete_graph` | Complete graph total chromatic bound $\chi''(K_n) \le \Delta(K_n) + 2$ |

### Erdős Problems (`proofs/erdos/` — 8 files)

| Problem | Proof File | Key Declarations | Topic |
| :--- | :--- | :--- | :--- |
| [Erdős #340](https://www.erdosproblems.com/340) | [`Erdos_340.lean`](proofs/erdos/Erdos_340.lean) | `erdos_340.variants.third` | Greedy Sidon (Mian–Chowla) sequence growth |
| [Erdős #633](https://www.erdosproblems.com/633) | [`Erdos_633.lean`](proofs/erdos/Erdos_633.lean) | `erdos_633`, `isCuttable_iff_isSquare_of_linearIndependent` | Triangle dissection into congruent / similar triangles |
| [Erdős #704](https://www.erdosproblems.com/704) | [`Erdos_704.lean`](proofs/erdos/Erdos_704.lean) | `erdos_704.parts.i`, `erdos_704.variants.frankl_wilson` | Chromatic number of unit-distance graphs in $\mathbb{R}^n$ |
| [Erdős #780](https://www.erdosproblems.com/780) | [`Erdos_780.lean`](proofs/erdos/Erdos_780.lean) | `erdos_780`, `erdos_780.variants.sharp` | Chromatic number of Kneser / hypergraph colorings |
| [Erdős #942](https://www.erdosproblems.com/942) | [`Erdos_942.lean`](proofs/erdos/Erdos_942.lean) | `erdos_942.variants.limsup`, `erdos_942.variants.density` | Powerful numbers in short intervals $[n^2, (n+1)^2)$ |
| [Erdős #1069](https://www.erdosproblems.com/1069) | [`Erdos_1069.lean`](proofs/erdos/Erdos_1069.lean) | `erdos_1069`, `erdos_1069.variants.lattice` | Szemerédi–Trotter rich-line incidence bounds |
| [Erdős #1070](https://www.erdosproblems.com/1070) | [`Erdos_1070.lean`](proofs/erdos/Erdos_1070.lean) | `erdos_1070.parts.ii`, `erdos_1070.variants.moser_spindle` | Independence ratio of planar unit-distance graphs |
| [Erdős #1088](https://www.erdosproblems.com/1088) | [`Erdos_1088.lean`](proofs/erdos/Erdos_1088.lean) | `f_isLeast`, `erdos_1088` | High-dimensional point sets avoiding equal distances |

### arXiv Preprints (`proofs/arxiv/` — 6 files)

| arXiv ID | Proof File | Key Declarations | Topic |
| :--- | :--- | :--- | :--- |
| [1609.08688](https://arxiv.org/abs/1609.08688) | [`1609.08688_sIncreasingrTuples.lean`](proofs/arxiv/1609.08688_sIncreasingrTuples.lean) | `maximalLength_pow`, `maximalLength_pow_eventually` | Maximal length of $s$-increasing $r$-tuples |
| [2602.05192](https://arxiv.org/abs/2602.05192) | [`2602.05192_FirstProof4.lean`](proofs/arxiv/2602.05192_FirstProof4.lean) | `finiteAdditiveConvolution_degree`, `four_2` | Finite free additive convolution degree & inequalities |
| [2604.08040](https://arxiv.org/abs/2604.08040) | [`2604.08040_Conjecture5_5.lean`](proofs/arxiv/2604.08040_Conjecture5_5.lean) | `cyc_alternatingGroup_five` | Cyclic subgroup structure of $A_5$ (Conjecture 5.5) |
| [2607.05349](https://arxiv.org/abs/2607.05349) | [`2607.05349_MicroscopicWeighting.lean`](proofs/arxiv/2607.05349_MicroscopicWeighting.lean) | `hasFiniteConcentration_of_hasMicroscopicWeighting`, `hasMicroscopicWeighting_iff_of_isUnit` | Microscopic weighting and finite concentration (Theorem 3.1) |
| [2607.05739](https://arxiv.org/abs/2607.05739) | [`2607.05739_TanArctanSum.lean`](proofs/arxiv/2607.05739_TanArctanSum.lean) | `x_succ`, `x_eq_tan_sum_arctan`, `kernel_dvd_of_eq_intCast` | Integer values of $\tan\left(\sum_{k=1}^n \arctan k\right)$ (Ken Ono) |
| [2607.27197](https://arxiv.org/abs/2607.27197) | [`2607.27197_MaxwellConjecture.lean`](proofs/arxiv/2607.27197_MaxwellConjecture.lean) | `maxwell_conjecture.variants.two_charges` | Maxwell's conjecture on equilibria of point charges (2 charges) |

### Published Papers (`proofs/papers/` — 1 file)

| Paper | Proof File | Key Declarations | Reference |
| :--- | :--- | :--- | :--- |
| Degree Sequences in Triangle-Free Graphs | [`DegreeSequencesTriangleFree.lean`](proofs/papers/DegreeSequencesTriangleFree.lean) | `theorem1`, `theorem2`, `F_three`, `F_four_le` | Erdős, Fajtlowicz & Staton, *Discrete Mathematics* 92 (1991), 85–88 |

### Live OEIS Conjecture Write-Ups (`oeis-conjectures/` — 7 files)

| OEIS | Write-Up | Conjecture Settled |
| :--- | :--- | :--- |
| [A000045](https://oeis.org/A000045) | [`A000045.md`](oeis-conjectures/A000045.md) | Complete proof of Gerald McGarvey's Fibonacci conjecture (Jul 21, 2004) |
| [A000918](https://oeis.org/A000918) | [`A000918.md`](oeis-conjectures/A000918.md) | Settlement of Alexandre Wajnberg's conjecture on $a(n) = 2^n - 2$ (Apr 25, 2005) |
| [A008366](https://oeis.org/A008366) | [`A008366.md`](oeis-conjectures/A008366.md) | Complete proof of Gary Detlefs's conjecture on 17-rough numbers (Dec 27, 2011) |
| [A080674](https://oeis.org/A080674) | [`A080674.md`](oeis-conjectures/A080674.md) | Complete proof of Alexandre Wajnberg's conjecture on $a(n) = \frac{4}{3}(4^n - 1)$ (Apr 25, 2005) |
| [A006531](https://oeis.org/A006531) | [`A006531.md`](oeis-conjectures/A006531.md) | Complete proof of Peter Bala's Jan 15, 2018 modular periodicity conjecture (semiorders, period $\mid \lambda(k) \mid \phi(k)$) |
| [A179929](https://oeis.org/A179929) | [`A179929.md`](oeis-conjectures/A179929.md) | Complete proof of Peter Bala's Feb 20, 2026 modular periodicity conjecture (period $\mid \lambda(k/3^{v_3(k)}) \mid \phi(k)$) |
| [A239455](https://oeis.org/A239455) | [`A239455.md`](oeis-conjectures/A239455.md) | Complete proof of Gus Wiseman's Aug 11, 2025 Look-and-Say distinct run-length conjecture |

---

## Local Verification

1. Install [elan](https://github.com/leanprover/elan) — it automatically selects `leanprover/lean4:v4.33.1` from [`lean-toolchain`](lean-toolchain).
2. Place any file from `proofs/` into a configured [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) checkout (or a Lean 4 + Mathlib workspace with `FormalConjectures` dependencies).
3. Build with strict warnings enabled:
   ```bash
   lake --wfail build
   ```
4. Verify Release `v1.5.0` & `v1.4.0` combinatorial, algebraic, and geometric records locally:
   ```bash
   python3 ramsey_vdw_dec2026/verify_ramsey_vdw.py
   python3 ramsey_vdw_dec2026/verify_vdw_records.py
   python3 ramsey_vdw_dec2026/verify_ramsey_6_14_339.py
   python3 fmm_dec2026/verify_fmm_records.py
   python3 fmm_dec2026/verify_fmm_records_l4rp7.py fmm_dec2026/fmm_*_Q_l4rp7.npz
   python3 open_resolutions_dec2026/verify_hsp6_151_65digit_shlok_l4rp7.py open_resolutions_dec2026/hsp6_151_record_shlok_l4rp7.txt
   python3 open_resolutions_dec2026/verify_80_9_52_F5.py
   python3 open_resolutions_dec2026/verify_C_28_13_4_B53.py
   python3 open_resolutions_dec2026/verify_wowii_241.py
   python3 open_resolutions_dec2026/cubincub_751_s_4plus4sqrt2_verifier.py
   python3 open_resolutions_dec2026/verify_s9_plus_2sqrt2_over_3.py
   python3 erdos-1011/verify_erdos_1011.py
   python3 oeis-conjectures/verify_batch3.py
   ```
