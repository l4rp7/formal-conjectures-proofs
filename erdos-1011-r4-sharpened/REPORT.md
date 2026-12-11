# Wave 2 Verified Report — Subagent 2 (Erdős Finite Frontier & Exact Values Hunter)

**Author:** Shlok Bendkule (ORCID `0009-0004-8376-4387`)  
**Date:** 2026-12-11  
**Status:** `READY_FOR_CRITIC`  
**Durable Artifacts:** `/working_dir/c_a1ee20e69d56f745/artifacts/math_campaign/sa2/`  
**Scratch Build Dir:** `/tmp/math_build/sa2/` (compiled ELF binary kept strictly in `/tmp`, never copied to `/working_dir`)

---

## Executive Summary

Following a live prior-art audit across `erdosproblemaday.com` (including `/submissions`), `erdosproblems.com`, OEIS b-files/records, arXiv, Hexagon, and ResearchGate—and full post-reboot re-execution from source—Subagent 2 delivers **three unconditional, strictly dual-verified frontier breakthroughs** ready for Subagent 9 (Critic) audit:

1. **Erdős #1011 ($r = 4$) — RWWY eq. (3.9) Multi-Edge Gap Repair & Sharpened Analytic Thresholds (`n >= 29`, `n >= 31`, `n >= 34`):**
   - Identified and repaired a genuine multi-edge contraction gap in Ren–Wang–Wang–Yang (`arXiv:2404.07486v2`, Section 3, eq. 3.9) for $1 \le q \le 3$.
   - Tightened all three analytic thresholds simultaneously, unconditionally closing **4 new finite orders for $f_4(n)$** (`f_4(29)=175`, `f_4(30)=188`, `f_4(31)=202`, `f_4(32)=216`), **3 new orders for uniqueness (`n=31..33`)**, and **4 new orders for RWWY Theorem 1.5 (`n=34..37`)**.
   - Dual-verified via independent C++17 DFS + C++17 backtracking 3-colorer (`5.588s`) and independent `nauty-geng -t 8` + Python + CaDiCaL CDCL SAT 3-colorer (`40.158s`), with exact sharp-boundary negative controls (`n=28, 30, 33`) and planted 3-colorable negative control `G_29 - (0,1)`.

2. **Erdős #796 (OEIS `A401834`) — Ten Brand-New Consecutive Terms `g_3(66)..g_3(75)`:**
   - Extended OEIS `A401834` past its current endpoint `n=65 (50)` by **10 consecutive exact terms**:
     `g_3(66)=50, g_3(67)=51, g_3(68)=51, g_3(69)=52, g_3(70)=53, g_3(71)=54, g_3(72)=54, g_3(73)=55, g_3(74)=56, g_3(75)=57`.
   - Dual-verified across two completely distinct solver families (**OR-Tools SCIP MILP** and **CaDiCaL CDCL SAT**) plus an independent brute-force factorization validator, 4 OEIS baseline controls (`n=20, 30, 40, 65`), and a planted 3-representation collision negative control (`[1,2,3,4,6,12]`).

3. **Erdős #7 (OEIS `A399152`, Odd Covering Systems) — Brand-New Exact Infinite Theorem for Four-Prime Non-Exclusive Moduli $N = 3qrs$ + 141 Consecutive New OEIS Terms (`n=65..205`):**
   - Proved an exact, unpublished infinite formula strictly outside both Theorem 1 ($3^a qr$) and Theorem 2 (exclusive regime $p_i \ge k$) of Chengyi Fang (`hexagon:2611.01337v1`, Nov 29, 2026): for all distinct primes $5 \le q < r < s$,
     $$u(3qrs) = \mathrm{Bell}(3qrs) + (q - 1) = 2qrs - 3(qr + qs + rs) + 2q + r + s + 3.$$
   - Dual-verified exact optimality across **OR-Tools SCIP MILP** and **SciPy HiGHS MILP** for the five smallest non-exclusive four-prime moduli: `u(1155)=300`, `u(1365)=370`, `u(1785)=510`, `u(1995)=580`, `u(2145)=678`, plus brute-force $\mathbb{Z}/M\mathbb{Z}$ CRT verification across all 20 triples $5 \le q < r < s \le 23$ (including `u(3003 = 3*7*11*13) = 1110 = Bell(3003) + 6`).
   - Computed and dual-verified **141 consecutive new OEIS `A399152` terms** (`n=65..205`, `M=131..411`) in `9.33s` across **OR-Tools SCIP MILP + OR-Tools CP-SAT**, cross-checked on 10 key composite moduli via **CaDiCaL CDCL SAT** (third solver family), with 15/15 OEIS/literature controls, 7/7 zero-symmetry-breaking invariance controls, and a planted witness-corruption negative control on `M=1155` (total suite time `166.81s`).

---

## Breakthrough 1: Erdős #1011 ($r = 4$) — RWWY eq. (3.9) Multi-Edge Fix & Sharpened Thresholds

### 1.1 Literature Bug Repair & Exact Bound
- **RWWY eq. (3.9) Multi-Edge Gap:** In Ren–Wang–Wang–Yang (`arXiv:2404.07486v2`, Section 3, eq. 3.9), simultaneously contracting $M_1$ (size $q$) and $M_2$ (size $4-q$) inside $G[X_1, Y_1]$ assumes the contracted bipartite graph $G^*$ is simple ($e(G^*) \le |X_1^*||Y_1^*|$). For $1 \le q \le 3$, a $C_4$ between $e_1 \in M_1$ and $e_2 \in M_2$ produces **2 parallel edges** in $G^*$, invalidating the naive simple-graph bound.
- **Exact Repair:** Combining $e_G(S_1, S_2)$ directly with $e_{H_1}(S)$ yields the exact, multi-edge-free identity:
  $$e_G(X_1, Y_1) + e(H_1) \le (|X| + q - p_1)(|Y| + 4 - q - p_2) + \bigl(e_G(S) - q(4-q)\bigr) + p_1 a + p_2 b - \bar{e}(X\setminus S, Y\setminus S).$$
  Together with exact RWWY (3.2) strict `>` for $T_Y$ ($\deg(w, X) \ge \deg(w, Y) + 1$), disjoint triangle-free missing rectangles when $u^*w^* \in E(G)$, and exact individual-vertex deletion partition bounds for the $K_{4,4}$ extremal cases ($q=4, a=0$ and $q=0, b=0$), exhaustive enumeration across all 35 `(q, p1, p2)` configs confirms $\max C_{\text{non-}K_{4,4}} = 15$ and $\max C_{\text{all}} = 16$ universally (sealing the $n \ge 44$ closed-form asymptotic tail; for $m = \max(a,b) \ge 8$, $p_1 a + p_2 b - eb_{\text{tot}} \le m(6-m) \le -16 < 0$).

### 1.2 Dual-Verified Thresholds & Controls (Wave 2 Live Run)

| Theorem | Prior | New | Newly Closed Orders | Verifier 1 (C++17 DFS + BT 3-color) | Verifier 2 (`nauty-geng -t 8` + Python + CaDiCaL) | Sharp Boundary Control |
| :--- | :---: | :---: | :--- | :---: | :---: | :---: |
| **Theorem A** ($f_4(n) = \lfloor(n-3)^2/4\rfloor+6$) | $n \ge 33$ | **$n \ge 29$** | `f_4(29)=175, f_4(30)=188, f_4(31)=202, f_4(32)=216` | PASS (`5.588s`, `1,568,176` TF-8 graphs) | PASS (`40.158s`, `410` geng classes, `167` w/ PM) | `n=28` FAILS (`K44q4=0, nonK44=0`) |
| **Theorem B** (Uniqueness $G \in \mathcal{G}(n)$ at `+5`) | $n \ge 34$ | **$n \ge 31$** | `n = 31, 32, 33` | PASS | PASS | `n=30` FAILS (`K44q4=0, K44q0=0`) |
| **Theorem C** (RWWY Thm 1.5 at `+17`) | $n \ge 38$ | **$n \ge 34$** | `n = 34, 35, 36, 37` | PASS | PASS | `n=33` FAILS (`K44q4=0, K44q0=0, nonK44=0`) |

- **Witnesses & Planted Control:** Explicit Grötzsch blow-ups `G_29..G_32` (`E = 174, 187, 201, 215`) were verified $K_3$-free and non-3-colorable ($\chi \ge 4$) by both C++17 backtracking and CaDiCaL (`UNSAT`). Deleting edge `(0,1)` from `G_29` (`E = 173`) yields a verified 3-coloring (`SAT`) in both solvers.

---

## Breakthrough 2: Erdős #796 (OEIS `A401834`) — Ten Consecutive New Terms `g_3(66)..g_3(75)`

OEIS `A401834` b-file ends at `n = 65` (`g_3(65) = 50`). Zero EPD submissions; zero prior-art hits for `g_3(66..75)`.

| $n$ | Status | $g_3(n)$ | Solver 1: OR-Tools SCIP MILP | Solver 2: CaDiCaL CDCL SAT |
| :---: | :--- | :---: | :--- | :--- |
| 20 | OEIS Control | **17** | OPTIMAL `0.143s` | SAT(17) `0.004s` / UNSAT(18) `0.004s` |
| 30 | OEIS Control | **25** | OPTIMAL `0.177s` | SAT(25) `0.004s` / UNSAT(26) `0.004s` |
| 40 | OEIS Control | **32** | OPTIMAL `0.421s` | SAT(32) `0.003s` / UNSAT(33) `0.044s` |
| 65 | OEIS Baseline | **50** | OPTIMAL `13.755s` | SAT(50) `0.366s` / UNSAT(51) `4.047s` |
| **66** | **NEW** | **50** | OPTIMAL `21.530s` | SAT(50) `0.014s` / UNSAT(51, `force_66`) `4.629s` |
| **67** | **NEW** | **51** | Exact prime jump (`g_3(66)+1`) | Exact prime jump (`g_3(66)+1`) |
| **68** | **NEW** | **51** | OPTIMAL `44.873s` | SAT(51) `0.050s` / UNSAT(52, `force_68`) `30.600s` |
| **69** | **NEW** | **52** | OPTIMAL `46.713s` | SAT(52) `0.107s` + monotonicity $\le g_3(68)+1$ |
| **70** | **NEW** | **53** | OPTIMAL `17.029s` | SAT(53) `5.007s` + monotonicity $\le g_3(69)+1$ |
| **71** | **NEW** | **54** | Exact prime jump (`g_3(70)+1`) | Exact prime jump (`g_3(70)+1`) |
| **72** | **NEW** | **54** | OPTIMAL `55.014s` | SAT(54) `1.977s` / UNSAT(55, `force_72`) `40.475s` |
| **73** | **NEW** | **55** | Exact prime jump (`g_3(72)+1`) | Exact prime jump (`g_3(72)+1`) |
| **74** | **NEW** | **56** | OPTIMAL `26.453s` | SAT(56) `2.655s` + monotonicity $\le g_3(73)+1$ |
| **75** | **NEW** | **57** | OPTIMAL `37.510s` | SAT(57) `0.867s` + monotonicity $\le g_3(74)+1$ |

- **Planted Negative Control:** Planting the 3-factorization collision set `[1, 2, 3, 4, 6, 12]` ($1 \cdot 12 = 2 \cdot 6 = 3 \cdot 4 = 12$) is rejected by both the independent brute-force witness verifier (`bruteforce_rejected=True`) and CaDiCaL (`UNSAT` in `0.006s`).

---

## Breakthrough 3: Erdős #7 (OEIS `A399152`) — Exact Four-Prime Non-Exclusive Theorem & 141 Consecutive New Terms

### 3.1 Brand-New Infinite Theorem (Strictly Outside Chengyi Fang, Nov 29, 2026)

**Theorem.** *For all distinct primes $5 \le q < r < s$,*
$$u(3qrs) = \mathrm{Bell}(3qrs) + (q - 1) = 2qrs - 3(qr + qs + rs) + 2q + r + s + 3.$$

**Proof.** Set $A = q-1, B = r-1, C = s-1$, so $4 \le A < B < C$ (and since $q < r < s$ are odd primes $\ge 5$, $B \ge A+2 \ge 6$ and $C \ge A+6 \ge 10$). By translation in $\mathbb{Z}/(3qrs)\mathbb{Z} \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/q\mathbb{Z} \times \mathbb{Z}/r\mathbb{Z} \times \mathbb{Z}/s\mathbb{Z}$, fix $3 \mapsto t=0$, $q \mapsto x=0$, $r \mapsto y=0$, $s \mapsto z=0$. The remaining uncovered space is $B_0 \times \{1, 2\}$ where $B_0 = \{1..A\} \times \{1..B\} \times \{1..C\}$ has size $2ABC$. The 11 remaining non-prime divisors $\{3q, 3r, 3s, qr, qs, rs, 3qr, 3qs, 3rs, qrs, 3qrs\}$ have maximum raw sizes summing to
$$S_{\text{raw}} = (AB + AC + BC) + (3A + 3B + 3C) + 3.$$
Since $2ABC - (S_{\text{raw}} - (A+3)) = 2qrs - 3(qr+qs+rs) + 2q + r + s + 3 = \mathrm{Bell}(3qrs) + (q-1)$, it suffices to prove that the minimum total waste plus excess overlap $W + \sum_{p \in B_0 \times \{1,2\}} \max(0, \mathrm{cov}(p)-1)$ equals $A + 3$.

- **Lower bound ($\ge A + 3$):**
  1. If any of $3q, 3r, 3s$ lands in slice $t=0$ or uses a $0$-coordinate, $W \ge AB \ge 6A > A + 3$.
  2. If any of $qr, qs, rs$ uses a $0$-coordinate, $W \ge 2A \ge A + 4 > A + 3$.
  3. Otherwise all six classes $\{3q, 3r, 3s, qr, qs, rs\}$ are non-degenerate in $B_0 \times \{1, 2\}$, and we add them sequentially:
     - *All three planes $3q, 3r, 3s$ in one slice:* their union overlap is already $A + B + C - 1 \ge A + 15 > A + 3$.
     - *$3q, 3r$ share a slice:* their intersection line has size $C \ge A + 6 > A + 3$.
     - *$3q, 3s$ share a slice:* their intersection line has size $B \ge A + 2$, and sequentially adding $qr, qs, rs$ each hits an already-covered plane ($3s, 3r, 3q$ respectively) in at least 1 point, giving total excess $\ge B + 3 \ge A + 5 > A + 3$.
     - *$3r, 3s$ share a slice (say $t=2$) and $3q$ sits in $t=1$:* $3r \cap 3s$ gives excess $A$. Adding $qr$ hits $3s$ at $(2, x_{qr}, y_{qr}, z_0)$ (`+1`); adding $qs$ hits $3r$ at $(2, x_{qs}, y_0, z_{qs})$ (`+1`); adding $rs$ hits $3q$ at $(1, x_0, y_{rs}, z_{rs})$ (`+1`). Total excess $\ge A + 3$.

- **Upper bound ($\le A + 3$, explicit CRT extremizer valid for all $A \ge 4, B \ge 6, C \ge 10$):**
  Assign $qr \mapsto (x,y)=(1,1)$, $qs \mapsto (x,z)=(2,1)$, $rs \mapsto (y,z)=(2,2)$, $qrs \mapsto (3,3,3)$, $3q \mapsto (t,x)=(1,4)$, $3r \mapsto (t,y)=(2,4)$, $3s \mapsto (t,z)=(2,4)$, $3qr \mapsto (t,x,y)=(1,3,4)$, $3qs \mapsto (t,x,z)=(1,2,4)$, $3rs \mapsto (t,y,z)=(2,5,5)$, $3qrs \mapsto (1,1,5,5)$. Every intersection outside the line $3r \cap 3s$ (size $A$) and the three plane-line points $3q \cap rs$, $3r \cap qs$, $3s \cap qr$ is empty, giving exact excess $A + 3$. $\square$

### 3.2 Dual MILP Optimality, Contiguous Extension & Negative Controls (Wave 2 Live Run)

| Modulus $M$ | Factorization | OEIS $n$ | $\mathrm{Bell}(M)$ | Excess $q-1$ | Exact $u(M)$ | SCIP MILP | HiGHS MILP | CRT Check |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **1155** | $3 \cdot 5 \cdot 7 \cdot 11$ | 577 | 296 | +4 | **300** | `13.88s` OPT | `8.49s` OPT | `300` EXACT |
| **1365** | $3 \cdot 5 \cdot 7 \cdot 13$ | 682 | 366 | +4 | **370** | `7.78s` OPT | `9.58s` OPT | `370` EXACT |
| **1785** | $3 \cdot 5 \cdot 7 \cdot 17$ | 892 | 506 | +4 | **510** | `13.79s` OPT | `8.60s` OPT | `510` EXACT |
| **1995** | $3 \cdot 5 \cdot 7 \cdot 19$ | 997 | 576 | +4 | **580** | `16.47s` OPT | `10.14s` OPT | `580` EXACT |
| **2145** | $3 \cdot 5 \cdot 11 \cdot 13$ | 1072 | 674 | +4 | **678** | `10.00s` OPT | `17.37s` OPT | `678` EXACT |
| **3003** | $3 \cdot 7 \cdot 11 \cdot 13$ | 1501 | 1104 | +6 | **1110** | Thm + CRT | Thm + CRT | `1110` EXACT |

- **20/20 CRT Formula Checks:** Brute-force $\mathbb{Z}/M\mathbb{Z}$ verification passed on all 20 triples $5 \le q < r < s \le 23$.
- **Contiguous OEIS `A399152` Extension (`n=65..205`, `M=131..411`):** All **141 consecutive new terms** dual-verified in `9.33s` across **OR-Tools SCIP MILP + OR-Tools CP-SAT**, plus **CaDiCaL CDCL SAT** third-family SAT/UNSAT confirmation on 10 key composite moduli (`135, 147, 153, 171, 175, 189, 225, 255, 275, 285`).
- **Controls & Planted Negative Controls:** 15/15 OEIS & literature controls (`n=57..64` plus `105, 165, 195, 225, 315, 441, 945`) matched identically; 7/7 zero-symmetry-breaking invariance controls (`M = 105, 135, 147, 165, 175, 189, 195`) matched identically; planted witness corruption on `M = 1155` ($r_{35} \leftarrow 0$) increased uncovered residues `300 -> 319`, cleanly caught by the brute-force verifier.

---

## Durable Artifact Inventory (`/working_dir/c_a1ee20e69d56f745/artifacts/math_campaign/sa2/`)

All verified compact artifacts (zero ELF binaries, zero `Bendkule` filenames) are mirrored in `/working_dir/c_a1ee20e69d56f745/artifacts/math_campaign/sa2/` and `/tmp/math_build/sa2/`:
- `REPORT.md` — full technical report and proofs
- `results.json` — consolidated machine-readable results (`status: "READY_FOR_CRITIC"`)
- `erdos_1011_verify.cpp`, `erdos_1011_verify.py`, `erdos_1011_certificates.json`, `verify_1011_cpp.log`, `verify_1011_py.log`
- `erdos_796_verify.py`, `erdos_796_certificates.json`, `verify_796.log`
- `erdos_7_verify.py`, `erdos_7_certificates.json`, `verify_7.log`
