<p align="center">


## Release `v1.16.0` (2027-01-01) — Three New Pure Lean 4 `v4.33.1` Breakthroughs

All three bundles below are standalone Pure Lean 4 `v4.33.1` (zero external imports, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`, standard axioms only):

| Bundle | Problem | Result | Axioms | SHA-256 (`.lean`) |
| --- | --- | --- | --- | --- |
| [`kourovka_19_82_fitting_height/`](./kourovka_19_82_fitting_height/) | Kourovka Notebook Problem 19.82 (P. Shumyatsky) | **Partial Breakthrough** — Zero-CFSG resolution of $h^*(G) \le 2$, constrained $h^*(G) = 3$, and semisimple non-trivial component-permutation $h^*(G) = 3$ via exact truncation equivalence, zero-Sylow constrained lifting & Schmidt solubility (4,066 lines) | `[propext, Classical.choice, Quot.sound]` | `80ae43c5...` |
| [`prescribed_degree_parity_bipartite_rank/`](./prescribed_degree_parity_bipartite_rank/) | Ai–Guo–Gutin–Hao–Yeo Conjecture 4.1 (`arXiv:2509.01428v2`) | **Partial Breakthrough** — Exact odd-graph reduction, Gallai–Sutner complement partition, and bipartite $\mathbb{F}_2$-rank triple lower bound ($f_{oe}(G) \ge \lceil n/4 \rceil$, $f_{oe}(G) \ge k$, $f_{oe}(G) + 2k \ge \lceil n/2 \rceil$) (2,978 lines) | `[propext, Classical.choice, Quot.sound]` | `aec9c722...` |
| [`barely_lonely_runners_sum_triple/`](./barely_lonely_runners_sum_triple/) | Yi–Gill–Kim–Bu Conjecture 1.20 (`arXiv:2610.40694v3`) | **Partial Breakthrough** — Hybrid Head-Interval + Lacunary Tail bridge at threshold $1/n$ (and general $p/q$), divisibility & dilated modular middle-third obstructions, and exact `ArchimedeanOrderedField` closed-cover boundary certificates for $\{1,2,6,11\}$ and $\{1,2,3,4\}$ (1,462 lines) | `[propext, Classical.choice, Quot.sound]` | `cb5bb370...` |

## Release `v1.15.0` (2026-12-31) — Six New Pure Lean 4 `v4.33.1` Resolutions & Breakthroughs

All six bundles below are standalone Pure Lean 4 `v4.33.1` (zero external imports, zero Mathlib, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`, standard axioms only):

| Bundle | Problem | Result | Axioms | SHA-256 (`.lean`) |
| --- | --- | --- | --- | --- |
| [`kourovka_21_2_psl2_even/`](./kourovka_21_2_psl2_even/) | Kourovka Notebook Problem 21.2 (M. Amiri, 2026) | **Proved** for the entire infinite family $\mathrm{PSL}(2, 2^f)$ ($f \ge 2$) and all abelian simple groups $C_p$, plus 8 general structural obstructions & concrete $\mathbb{F}_4$ ($A_5$), $\mathbb{F}_8$ ($\mathrm{PSL}(2,8)$) instantiations (4,744 lines; zero CFSG, zero Sylow, zero character theory) | `[propext, Classical.choice, Quot.sound]` | `ceb2cebc...` |
| [`ouyang_restricted_sumsets_all_primes/`](./ouyang_restricted_sumsets_all_primes/) | Ouyang (2025) Conjecture 1.13 (`arXiv:2503.09121`) | **Partial Breakthrough** — Zero-Mathlib Pure Lean 4 proof of Pollard's Theorem (1974), unconditional all-prime bound $|A +_f B| \ge |A| + |B| - \Theta(\sqrt{|B|})$, complete resolution for all primes $p$ and $|B| \le 3$, plus 2-element obstruction (1,763 lines) | `[propext, Classical.choice, Quot.sound]` | `91a83f57...` |
| [`mo93972_hypergraph_discrepancy_obstructions/`](./mo93972_hypergraph_discrepancy_obstructions/) | MathOverflow #93972 (Andrew D. King, 2012) | **Disproved** stronger sub-question ($k=4, t=2$) via 16-vertex 9-regular $K_{7,9} \cup 3K_3$ & parametric family $P(k)$ at $k=1, 2$, plus universal minority-degree obstruction theorem (1,465 lines) | `[propext, Classical.choice, Quot.sound]` | `7e9afdbe...` |
| [`kourovka_21_1b_full_hughes_reduction/`](./kourovka_21_1b_full_hughes_reduction/) | Kourovka Notebook Problem 21.1(b) (Abdollahi–Soleimani Malekan, 2022) | **Partial Breakthrough** — Full-Hughes structural reduction ($H_n(L) = L$ for $L = H \rtimes_\beta C_n$, $[G:H] \le K$, $1 - r_n(H,\beta) \le K(1 - r_n(G,\alpha))$) plus concrete sharpness witnesses (1,320 lines) | `[propext, Classical.choice, Quot.sound]` | `7fa44cb2...` |
| [`submatrix_invertibility_mo487821_disproof/`](./submatrix_invertibility_mo487821_disproof/) | MathOverflow #487821 (Leading Submatrix Minors) | **Disproved** at $r=3, q=32$ (both literal & Will Sawin's column-scaled form) via Segre translation oval $(1, x, x^4)^T$ over $\mathbb{F}_{32} = \mathbb{F}_2[t]/(t^5+t^2+1)$, plus proof that $r=2$ holds (938 lines) | `[propext, Quot.sound]` | `e2bc805f...` |
| [`parity_separated_conj_10_3_i/`](./parity_separated_conj_10_3_i/) | Alanazi–Kalita–Mahanta–Saikia Conjecture 10.3(i) (`arXiv:2611.38934v1`) | **Proved** $q_{eu}^{od,(A)}(n) > 5\,q_{od}^{eu,(A)}(n)$ for all even $n \ge 2$ purely combinatorially via staircase + pure-even decomposition | `[propext, Classical.choice, Quot.sound]` | `f45e5f9c...` |

## Release `v1.14.0` (2026-12-30) — Pure Lean 4 `v4.33.1` Resolution of MathOverflow #512655

Standalone Pure Lean 4 `v4.33.1` proof (zero external imports, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Bundle | Problem | Result | Axioms | SHA-256 (`.lean`) |
| --- | --- | --- | --- | --- |
| [`keccak_cyclic_trace_hyperplane_mo512655/`](./keccak_cyclic_trace_hyperplane_mo512655/) | MathOverflow #512655 (Keccak $\chi$ Cyclic Trace Hyperplane) | **Proved** YES for all odd $n \ge 1$ and all nonzero $b \in \mathbb{Z}_2^n$ (1,997 lines: Trace–Walsh identity, $\chi$ bijectivity, and 4-rule single-zero-run spanning of $U_c$) | `[propext, Classical.choice, Quot.sound]` | `17f67610...` |

## Release `v1.13.0` (2026-12-30) — Three New Pure Lean 4 `v4.33.1` Resolutions

All three bundles below are standalone Pure Lean 4 `v4.33.1` (zero external imports, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Bundle | Problem | Result | Axioms | SHA-256 (`.lean`) |
| --- | --- | --- | --- | --- |
| [`graffiti_pc_174_disproof/`](./graffiti_pc_174_disproof/) | Graffiti.pc #174 (Written on the Wall II #174) | **Disproved** via unbounded infinite counterexample family $H_k$ (smallest $n = 28$) | `[propext, Classical.choice, Quot.sound]` | `6a81a0bc...` |
| [`apollonian_second_eigenvalue/`](./apollonian_second_eigenvalue/) | MathOverflow #516405 (Apollonian Networks $	heta_2(G_m)$) | **Proved** $\lim_{m	o\infty} 	heta_2(G_m)/2^{m/2} = \sqrt{2}$ (2,726 lines, codimension-1 Collatz–Wielandt + 2D orthogonal star bound) | `[propext, Classical.choice, Quot.sound]` | `d6327758...` |
| [`finite_pointed_magma_splitting_mo488758/`](./finite_pointed_magma_splitting_mo488758/) | MathOverflow #488758 & Math.SE #5127941 | **Proved** YES (MO #488758) / NO nontrivial isolated elements (Math.SE #5127941) via Tree Pumping Lemma + $\mathbb{Z}/(2L)\mathbb{Z}$ | `[propext, Classical.choice, Quot.sound]` | `b5c8e34e...` |

## Release `v1.12.0` (2026-12-29) — Four New Pure Lean 4 `v4.33.1` Resolutions & Formalizations

All four bundles below are standalone Pure Lean 4 `v4.33.1` (zero external imports, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`, standard axioms only):

| Bundle | Problem | Result | Axioms | SHA-256 (`.lean`) |
| --- | --- | --- | --- | --- |
| [`principal_ideal_quotient_cardinality_mo506166_disproof/`](./principal_ideal_quotient_cardinality_mo506166_disproof/) | MathOverflow #506166 | **Disproved** via non-Noetherian monoid algebra $\mathbb{F}_2[S]$ ($|R/(I+J)|=2 < 4=|(I\cap J)/IJ|$) | `[propext, Classical.choice, Quot.sound]` | `1b81000c...` |
| [`heisenberg_f3_semi_automorphisms_mo506902_disproof/`](./heisenberg_f3_semi_automorphisms_mo506902_disproof/) | MathOverflow #506902 (Q1 & Q3) | **Disproved** simultaneously via $\mathrm{Heis}_3(\mathbb{F}_3)$ (order 27, nilpotent class 2, solvable) | `[propext]` | `06cc4f0e...` |
| [`commutative_medial_magma_mo513835_disproof/`](./commutative_medial_magma_mo513835_disproof/) | MathOverflow #513835 | **Disproved** via explicit order-4 commutative medial magma counterexample | `[propext, Classical.choice, Quot.sound]` | `873f7ce9...` |
| [`devos_zp_choosability_n2/`](./devos_zp_choosability_n2/) | DeVos $\mathbb{Z}_p$ Choosability | **Proved** $n = 1, 2$ cases in Pure Lean 4 + $n \ge 3$ obstruction audit | `[propext, Classical.choice, Quot.sound]` | `aeff0239...` |

  <img src="assets/banner.png" alt="Formal Conjectures Proofs" width="100%" />
</p>

<h1 align="center">Formal Conjectures &amp; Open-Problem Resolutions</h1>


<p align="center">
  <strong>Author:</strong> <a href="https://l4rp7.github.io/">Shlok Bendkule</a> · <a href="https://orcid.org/0009-0004-8376-4387">ORCID 0009-0004-8376-4387</a> · <a href="https://doi.org/10.6084/m9.figshare.35306311">Figshare Preprint DOI 10.6084/m9.figshare.35306311</a>
</p>
<p align="center">
  <strong>4 publicly listed <a href="https://aixiv.online/">aiXiv</a> preprints</strong>,
  <strong>104 kernel-verified Lean 4 theorems</strong> across <strong>19 <a href="https://github.com/google-deepmind/formal-conjectures">google-deepmind/formal-conjectures</a> PRs</strong> &amp; standalone modules,
  <strong>Erdős #169, #153, #1011 (63/75 orders closed), #301 (live), #796 &amp; #7</strong>,
  <strong>15 Ramsey &amp; Van der Waerden records + 2 explicit recurrence certificates</strong> (<a href="https://github.com/daniel-munro/leaps-in-bounds/pull/478">leaps-in-bounds PR #478 <strong>MERGED</strong></a>),
  <strong>27 exact-verified Low-Avg-Swaps sorting networks</strong> (<a href="https://github.com/bertdobbelaere/SorterHunter/issues/25">Issue #25</a> &amp; <a href="https://github.com/bertdobbelaere/SorterHunter/pull/26">PR #26</a>),
  <strong>19 Fast Matrix Multiplication world records</strong>,
  <strong>9 Erich Friedman <em>Cubes in Cubes</em> packings</strong> (<em>n</em> = 35..820),
  <strong>12 Packomania records</strong>,
  <strong>9 CodeTables.de linear-code records</strong> (6 over $\mathbb{F}_4$, 3 over $\mathbb{F}_5$),
  <strong>7 covering-design records</strong> (<em>C</em>(45,14,3)&le;58 + 6 Wave 1 (<em>v</em>,11,3) designs),
  <strong>3 <em>Written on the Wall II</em> proofs</strong> (#241, #290, #432b), and
  <strong>settled OEIS conjectures</strong> (<strong>A212334</strong>, <strong>A189202</strong> &amp; <strong>A086766</strong> <strong>LIVE on OEIS</strong>).
</p>

<p align="center">
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-4.33.1-0F172A?style=flat-square&logoColor=7DD3FC" alt="Lean 4.33.1" /></a>
  <a href="https://doi.org/10.5281/zenodo.25102078"><img src="https://img.shields.io/badge/Release_v1.15.0-Zenodo_10.5281%2Fzenodo.24713497-1D4ED8?style=flat-square" alt="Zenodo v1.8.0 DOI 10.5281/zenodo.25102078" /></a>
  <a href="https://github.com/daniel-munro/leaps-in-bounds/pull/478"><img src="https://img.shields.io/badge/leaps--in--bounds_PR_%23478-MERGED-059669?style=flat-square" alt="leaps-in-bounds PR #478 MERGED" /></a>
  <a href="https://aixiv.online/abs/2612.03871"><img src="https://img.shields.io/badge/aiXiv-2612.03871v2-B91C1C?style=flat-square" alt="aiXiv:2612.03871v2" /></a>
  <a href="https://aixiv.online/abs/2612.03872"><img src="https://img.shields.io/badge/aiXiv-2612.03872v2-B91C1C?style=flat-square" alt="aiXiv:2612.03872v2" /></a>
  <a href="https://aixiv.online/abs/2612.03873"><img src="https://img.shields.io/badge/aiXiv-2612.03873v4-B91C1C?style=flat-square" alt="aiXiv:2612.03873v4" /></a>
  <a href="https://aixiv.online/abs/2612.02722"><img src="https://img.shields.io/badge/aiXiv-2612.02722v5-B91C1C?style=flat-square" alt="aiXiv:2612.02722v5" /></a>
  <img src="https://img.shields.io/badge/0_sorry-Kernel_Checked-059669?style=flat-square" alt="0 sorry" />
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache_2.0-475569?style=flat-square" alt="Apache 2.0" /></a>
</p>

> **Preprints (Publicly Listed on aiXiv · Author: Shlok Bendkule, ORCID `0009-0004-8376-4387`):**
> - [**aiXiv:2612.03871 (v2)**](https://aixiv.online/abs/2612.03871) ([PDF](https://aixiv.online/pdf/2612.03871v2)): *Sharpened Analytic and Structural Bounds for Erdős Problems #169, #153, and #1011* (`math.NT`, `math.CO`, 15 pp.).
> - [**aiXiv:2612.03872 (v2)**](https://aixiv.online/abs/2612.03872) ([PDF](https://aixiv.online/pdf/2612.03872v2)): *Forty-Two New Certified Extremal Records and Two Explicit Recurrence Certificates Across Combinatorics, Coding Theory, and Geometry* (`math.CO`, `math.IT`, `math.MG`, 10 pp.).
> - [**aiXiv:2612.03873 (v4)**](https://aixiv.online/abs/2612.03873) ([PDF](https://aixiv.online/pdf/2612.03873v4)): *Exact Covering Deficits for Four-Prime Odd Moduli, Finite Frontier Values for Erdős #796, and Machine-Checked Lean 4 Formalizations* (`math.NT`, `math.CO`, `math.LO`, 9 pp.).
> - [**aiXiv:2612.02722 (v5)**](https://aixiv.online/abs/2612.02722) ([PDF](https://aixiv.online/pdf/2612.02722v5) · [Local PDF](paper/VeriBound_Exact_Verified_Math_Bounds_2026_v5.pdf) · [LaTeX Source](paper/VeriBound_Exact_Verified_Math_Bounds_2026_v5.tex)): *VeriBound: Autonomous Discovery of Record Combinatorial, Geometric, and Algebraic Bounds via Exact Verification Gates*.
>
> **Standalone Zenodo Preprints & Concept DOI:** [Concept DOI `10.5281/zenodo.24713497`](https://doi.org/10.5281/zenodo.24713497) · [Release `v1.8.0` (`10.5281/zenodo.25102078`)](https://doi.org/10.5281/zenodo.25102078) · [*New Lower Bounds for Van der Waerden Numbers W(3,8) ≥ 494,286 and W(3,7) ≥ 70,361* (`10.5281/zenodo.25018754`)](https://doi.org/10.5281/zenodo.25018754) · [*Exact Q(√2) Packings of Unit Cubes in Cubes for n = 35 to 751* (`10.5281/zenodo.25019136`)](https://doi.org/10.5281/zenodo.25019136).

<!-- LATEST_RELEASES_START -->
## Latest Kernel-Verified Lean 4 Releases (`v1.9.0` – `v1.11.0`, Dec 27–28, 2026)

All proofs below compile with **zero `sorry`**, **zero warnings**, and **standard Lean 4 axioms only** (`[propext, Classical.choice, Quot.sound]`), archived under Concept DOI [`10.5281/zenodo.24713497`](https://doi.org/10.5281/zenodo.24713497):

- **Release [`v1.11.0`](https://github.com/l4rp7/formal-conjectures-proofs/releases/tag/v1.11.0) (Dec 28, 2026 — 4 New Conjecture Proofs):**
  - **Written on the Wall II (Graffiti.pc) Conjecture 343** ([`wowii_343_total_domination/`](wowii_343_total_domination/) · standalone Palomar repo [`l4rp7/wowii-343-total-domination-lean4`](https://github.com/l4rp7/wowii-343-total-domination-lean4)) — Total domination conjecture open since Feb 2009 (`Lean 4.36.0`, 4 theorems, 0 Mathlib).
  - **OEIS [A068991](https://oeis.org/A068991) — Benoit Cloitre (2003) Bernoulli Denominator Conjecture** ([`oeis_a068991_bernoulli_conjecture/`](oeis_a068991_bernoulli_conjecture/)) — Unconditional proof that squarefree $k \in \text{A068991}$ divides $\operatorname{denom}(B_{2k})$, plus complete odd squarefree classification $k \in \{1, 3, 21\}$ (`Pure Lean 4.33.1`, 6 theorems).
  - **OEIS [A088827](https://oeis.org/A088827) / [A191432](https://oeis.org/A191432) — John Tyler Rascoe (2022) Dispersion Conjecture** ([`oeis_a088827_a191432_dispersion/`](oeis_a088827_a191432_dispersion/)) — Exact bijection between even squares / twice squares and the dispersion table of $s(n) = \lfloor n\sqrt{2} + 1/\sqrt{2} \rfloor$ (`Pure Lean 4.33.1`).
  - **OEIS [A367467](https://oeis.org/A367467) / [A367832](https://oeis.org/A367832) / [A328987](https://oeis.org/A328987) — Thomas Scheuerle (2023) Conjectures + Refutations** ([`oeis_a367467_a367832_a328987/`](oeis_a367467_a367832_a328987/)) — Proves Scheuerle's conjectures and the exact closed form of `A328987`, and formally refutes Colin Barker's (2019) recurrence conjecture ($n = 61$) and Stefano Spezia's (2021) asymptotic conjecture (`Pure Lean 4.33.1`, 6 main theorems).
- **Release [`v1.10.0`](https://github.com/l4rp7/formal-conjectures-proofs/releases/tag/v1.10.0) (Dec 27, 2026):**
  - **OEIS [A394815](https://oeis.org/A394815)** ([`oeis_a394815_structure/`](oeis_a394815_structure/)) — Proves $36 \mid k$ and complete canonical factorization $k = p s^2$ (`Pure Lean 4.33.1`, 8 theorems).
  - **OEIS [A014865](https://oeis.org/A014865) — Harvey P. Dale (2020) Conjecture** ([`oeis_a014865_conjecture/`](oeis_a014865_conjecture/)) — All 3 parts proved (`Pure Lean 4.33.1`, 6 theorems).
- **Release [`v1.9.0`](https://github.com/l4rp7/formal-conjectures-proofs/releases/tag/v1.9.0) (Dec 27, 2026):**
  - **Erdős #635 ($t=2$) Reduction** ([`erdos635_t2_reduction/`](erdos635_t2_reduction/)) — Kernel-verified `Pure Lean 4.33.1` $t=2$ lower bound, Hall reduction, clique-cover lemmas, and $N \le 1000$ MILP audit (9 theorems).
<!-- LATEST_RELEASES_END -->

<!-- WAVE_1_START -->
## Verified Additions (`v1.8.0`, updated 2026-12-12)

Autonomous multi-track verified campaign release authored by **Shlok Bendkule** (`l4rp7`, ORCID `0009-0004-8376-4387`; Zenodo `v1.8.0` DOI [`10.5281/zenodo.25102078`](https://doi.org/10.5281/zenodo.25102078)): **56 Critic-verified (`CRITIC_PASS`) artifacts** across **7 external boards** — comprising **6 analytic/exact Erdős & OEIS results**, **42 strict new extremal records + 2 explicit recurrence certificates** (`W(4,10)`, `W(6,10)`), and **6 sorry-free Lean 4 modules** (48 public declarations / 39 `#print axioms`-audited headline theorems), published across three publicly listed aiXiv preprints ([`2612.03871v2`](https://aixiv.online/abs/2612.03871), [`2612.03872v2`](https://aixiv.online/abs/2612.03872), [`2612.03873v4`](https://aixiv.online/abs/2612.03873)).

- **Upstream PR Status (as of 2026-12-12):**
  - [`daniel-munro/leaps-in-bounds#478`](https://github.com/daniel-munro/leaps-in-bounds/pull/478) — **MERGED (2026-12-12)**: 7 CI-compliant Van der Waerden certificates (`W(3,9)`, `W(4,8)`, `W(5,8)`, `W(3,11)`, `W(6,8)`, `W(4,10)`, `W(5,9)`).
  - [`bertdobbelaere/SorterHunter#26`](https://github.com/bertdobbelaere/SorterHunter/pull/26) — **Open**: 14 Low-Avg-Swaps sorting networks (`N = 17..51`, disjoint from Issue #25).
  - [`google-deepmind/formal-conjectures#10233`](https://github.com/google-deepmind/formal-conjectures/pull/10233), [`#10234`](https://github.com/google-deepmind/formal-conjectures/pull/10234), [`#10235`](https://github.com/google-deepmind/formal-conjectures/pull/10235) — **Open**: Lean 4 formalizations for Erdős #1011 (`n >= 12` & `n = 11`), OEIS A215926, and OEIS A102847.

### Board 1: `erdosproblemaday.com` — Erdős Problems & OEIS Submissions (6)
- **New Lower Bound f(4) > 4.441 via Simultaneous 13-Cone Self-Similar Surgery** ([`erdos-169-f4-surgery/`](erdos-169-f4-surgery/)): Simultaneous 13-cone self-similar surgery (X_13, U_7) on Walker's S_55 Kempner set yields a strictly 4-AP-free set A** with certified harmonic sum in [4.441002127480, 4.441002316216] > 4.441, beating Walker's 5,603-core-hour record ([4.439753254017, 4.439753442697]) by > +0.001248684783 and showing Walker's S_55 set is non-maximal via 8 zero-deletion cones. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Zero-Free Base-p Kempner Theorem: New Lower Bounds for f(6), f(8), and f(9)** ([`erdos-169-zero-free-kempner/`](erdos-169-zero-free-kempner/)): Proves that for every prime p >= 2, Z_p^(inf)+1 = {1} U (K^*({1,...,p-1}, p)+1) is strictly (p+1)-AP-free, establishing certified new lower bounds f(6) >= 8.2582800242 (beating Walker's 4,199-core-hour benchmark 7.94433 by > +0.31392), f(8) >= 13.7629537655 (beating {1}U(G_7+1) by > +0.22915), and Corollary f(9) >= 13.7915282500. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Unconditional Bound liminf f(n) > 28 and Quantitative Near-Extremal Divergence for Sidon Sumset Gaps** ([`erdos-153-sidon-gaps/`](erdos-153-sidon-gaps/)): Establishes liminf_{n->inf} f(n) >= 78553515076/2804263935 = 28.0121689316 > 28 (+75.08% over classical Cauchy-Schwarz 16) via exact rational deg-120 Legendre-Hankel positive-definite duality, and proves explicit finite-n near-extremal divergence F(A) >= 8*ln(1/(max(eps,0) + 6*n^(-1/2))) - 45 for all Sidon sets with n >= 100. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Erdős #1011 (r=4): RWWY eq. (3.9) Multi-Edge Contraction Repair & Sharpened Thresholds (n >= 29, 31, 34)** ([`erdos-1011-r4-sharpened/`](erdos-1011-r4-sharpened/)): Identifies and repairs a multi-edge contraction gap in Ren-Wang-Wang-Yang (arXiv:2404.07486v2, eq. 3.9) for 1 <= q <= 3 and tightens all three analytic thresholds: f_4(n)=floor((n-3)^2/4)+6 for n >= 29 (closing n=29..32: 175, 188, 202, 216), uniqueness at +5 for n >= 31, and RWWY Thm 1.5 at +17 for n >= 34. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Erdős #796 (OEIS A401834): Ten New Consecutive Exact Terms g_3(66)..g_3(75)** ([`erdos-796-a401834-terms/`](erdos-796-a401834-terms/)): Extends OEIS A401834 past n=65 (50) by 10 consecutive exact terms: g_3(66..75) = 50, 51, 51, 52, 53, 54, 54, 55, 56, 57, dual-verified by OR-Tools SCIP MILP and CaDiCaL CDCL SAT with independent witness and UNSAT optimality audits. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Erdős #7 (OEIS A399152): Exact Infinite Formula u(3qrs) = Bell(3qrs) + (q-1) & 141 New Terms (n=65..205)** ([`erdos-7-a399152-covering/`](erdos-7-a399152-covering/)): Proves the exact infinite formula u(3qrs) = Bell(3qrs) + (q-1) = 2qrs - 3(qr+qs+rs) + 2q + r + s + 3 for all distinct primes 5 <= q < r < s (outside Fang Nov 2026), dual-verified on M=1155..2145 and 35 CRT triples (incl. M=3003), plus 141 consecutive new OEIS A399152 terms (n=65..205, M=131..411). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*

### Board 2: `bertdobbelaere/SorterHunter` — Low-Average-Swaps Sorting Networks (14)
> **Upstream PR:** [`bertdobbelaere/SorterHunter#26`](https://github.com/bertdobbelaere/SorterHunter/pull/26) (open) · **Preprint:** [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872). All 14 `AVGSWAPS` values are certified exactly via the ternary `{0,1,2}` threshold cluster-merging DP (independently reproducing 14/14 published `SorterHunter` `master` values to 8 decimal places with `0.00000000` discrepancy) plus CaDiCaL Tseitin UNSAT sorting proofs.
- **Low-Avg-Swaps Sorting Network N=17, L=71, D=12** ([`sorting-networks-wave3/sort-ls-17-71-12/`](sorting-networks-wave3/sort-ls-17-71-12/)): N=17 sorting network (L=71, D=12) with exact AVGSWAPS=24.90392940 (delta vs master -0.34971597, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=18, L=77, D=12** ([`sorting-networks-wave3/sort-ls-18-77-12/`](sorting-networks-wave3/sort-ls-18-77-12/)): N=18 sorting network (L=77, D=12) with exact AVGSWAPS=27.31819488 (delta vs master -0.22072829, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=19, L=85, D=12** ([`sorting-networks-wave3/sort-ls-19-85-12/`](sorting-networks-wave3/sort-ls-19-85-12/)): N=19 sorting network (L=85, D=12) with exact AVGSWAPS=30.01321520 (delta vs master -0.30194522, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=21, L=99, D=15** ([`sorting-networks-wave3/sort-ls-21-99-15/`](sorting-networks-wave3/sort-ls-21-99-15/)): N=21 sorting network (L=99, D=15) with exact AVGSWAPS=35.52082207 (delta vs master -0.19443295, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=28, L=155, D=14** ([`sorting-networks-wave3/sort-ls-28-155-14/`](sorting-networks-wave3/sort-ls-28-155-14/)): N=28 sorting network (L=155, D=14) with exact AVGSWAPS=54.52493540 (delta vs master -0.27467190, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=31, L=180, D=14** ([`sorting-networks-wave3/sort-ls-31-180-14/`](sorting-networks-wave3/sort-ls-31-180-14/)): N=31 sorting network (L=180, D=14) with exact AVGSWAPS=62.79380832 (delta vs master -0.95374462, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=33, L=199, D=15** ([`sorting-networks-wave3/sort-ls-33-199-15/`](sorting-networks-wave3/sort-ls-33-199-15/)): N=33 sorting network (L=199, D=15) with exact AVGSWAPS=71.09661361 (delta vs master -0.28518998, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=34, L=209, D=16** ([`sorting-networks-wave3/sort-ls-34-209-16/`](sorting-networks-wave3/sort-ls-34-209-16/)): N=34 sorting network (L=209, D=16) with exact AVGSWAPS=73.68217847 (delta vs master -0.72874423, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=35, L=220, D=16** ([`sorting-networks-wave3/sort-ls-35-220-16/`](sorting-networks-wave3/sort-ls-35-220-16/)): N=35 sorting network (L=220, D=16) with exact AVGSWAPS=76.38288831 (delta vs master -0.61164823, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=36, L=227, D=18** ([`sorting-networks-wave3/sort-ls-36-227-18/`](sorting-networks-wave3/sort-ls-36-227-18/)): N=36 sorting network (L=227, D=18) with exact AVGSWAPS=79.07271260 (delta vs master -0.47591280, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=37, L=240, D=17** ([`sorting-networks-wave3/sort-ls-37-240-17/`](sorting-networks-wave3/sort-ls-37-240-17/)): N=37 sorting network (L=240, D=17) with exact AVGSWAPS=81.95517698 (delta vs master -0.18205449, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=39, L=259, D=17** ([`sorting-networks-wave3/sort-ls-39-259-17/`](sorting-networks-wave3/sort-ls-39-259-17/)): N=39 sorting network (L=259, D=17) with exact AVGSWAPS=86.40369153 (delta vs master -0.15235464, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=49, L=364, D=21** ([`sorting-networks-wave3/sort-ls-49-364-21/`](sorting-networks-wave3/sort-ls-49-364-21/)): N=49 sorting network (L=364, D=21) with exact AVGSWAPS=122.85436277 (delta vs master -0.26433838, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Low-Avg-Swaps Sorting Network N=51, L=387, D=21** ([`sorting-networks-wave3/sort-ls-51-387-21/`](sorting-networks-wave3/sort-ls-51-387-21/)): N=51 sorting network (L=387, D=21) with exact AVGSWAPS=129.44863826 (delta vs master -0.17617685, CLEAN_NON_OVERLAP (not in PR #24)). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*

### Board 3: `daniel-munro/leaps-in-bounds` — Van der Waerden Lower Bounds (8 Strict New Records + 2 Explicit Recurrence Certificates)
> **Upstream PR:** [`daniel-munro/leaps-in-bounds#478`](https://github.com/daniel-munro/leaps-in-bounds/pull/478) (**MERGED 2026-12-12** — 7 CI-compliant certificates: `W(3,9)`, `W(4,8)`, `W(5,8)`, `W(3,11)`, `W(6,8)`, `W(4,10)`, `W(5,9)`) · **Preprint:** [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872). The 3 multi-billion-digit certificates (`W(4,11)`, `W(5,10)`, `W(6,10)`) are archived here and in Zenodo `v1.8.0`.
- **Van der Waerden Lower Bound W(4, 8) >= 18,874,791** ([`van-der-waerden-wave3/van-der-waerden-4-8/`](van-der-waerden-wave3/van-der-waerden-4-8/), **PR #478 MERGED**): Strict new record improving W(4, 8) from 12,288,156 (Daniel Monroe, `arXiv:1603.03301` / *JCMCC* 2026) to 18,874,791 (+6,586,635) via Zipped-Legendre Xu q=1642=2*821 on W(2,8) (coloring length 18,874,790, modulus 1,642). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Lower Bound W(5, 8) >= 132,123,533** ([`van-der-waerden-wave3/van-der-waerden-5-8/`](van-der-waerden-wave3/van-der-waerden-5-8/), **PR #478 MERGED**): Strict new record improving W(5, 8) from 86,017,086 (Daniel Monroe / PR #471) to 132,123,533 (+46,106,447) via BCT(p=7, +2 slack) o Xu(q=1642) on W(2,8) (coloring length 132,123,532, modulus 11,494). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Lower Bound W(6, 8) >= 924,864,726** ([`van-der-waerden-wave3/van-der-waerden-6-8/`](van-der-waerden-wave3/van-der-waerden-6-8/), **PR #478 MERGED**): Strict new record improving W(6, 8) from 602,119,596 (Daniel Monroe, `arXiv:1603.03301` / *JCMCC* 2026) to 924,864,726 (+322,745,130) via BCT(p=7, +1) o BCT(p=7, +2) o Xu(q=1642) on W(2,8) (coloring length 924,864,725, modulus 80,458). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Lower Bound W(5, 10) >= 13,086,046,371** ([`van-der-waerden-wave3/van-der-waerden-5-10/`](van-der-waerden-wave3/van-der-waerden-5-10/)): Strict new record improving W(5, 10) by **+1 over the BCT/Kim/Xu–Monroe recurrence closure (`13,086,046,370`)** via Theorem 3.1 slack extension on Pigeonhole q=11 (+1) o Xu(p=11497, +1) on W(2,10) (coloring length 13,086,046,370, modulus 126,467; also provides an explicit constructive witness exceeding the older `leapsinbounds.org` entry 8,327,484,047 from Daniel Monroe `arXiv:1603.03301` / Kim `arXiv:2610.32000`). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Explicit Recurrence Certificate W(4, 10) >= 1,189,640,580** ([`van-der-waerden-wave3/van-der-waerden-4-10/`](van-der-waerden-wave3/van-der-waerden-4-10/), **PR #478 MERGED**): Explicit constructive recurrence certificate realizing the `+1` slack residue in Xu (2013) / Daniel Monroe (`arXiv:1603.03301` Sec. 2; *JCMCC* 2026) over the `1,189,640,579` literature entry via Xu(p=11497) +1 slack on W(2,10) (coloring length 1,189,640,579, modulus 11,497). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Explicit Recurrence Certificate W(6, 10) >= 132,050,104,270** ([`van-der-waerden-wave3/van-der-waerden-6-10/`](van-der-waerden-wave3/van-der-waerden-6-10/)): Explicit constructive recurrence certificate applying Horton's `q=111` doubled twisted-cubic block (`doi:10.5281/zenodo.24899245`; prior Horton `W(6,10) >= 132,050,104,159`, `doi:10.5281/zenodo.24872105`) to the explicit `W(4,10) >= 1,189,640,580` witness (+111, coloring length 132,050,104,269, modulus 111). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Lower Bound W(3, 9) >= 4,002,707** ([`van-der-waerden-wave3/van-der-waerden-3-9/`](van-der-waerden-wave3/van-der-waerden-3-9/), **PR #478 MERGED**): Strict new record improving W(3, 9) from 4,002,706 (Kim `arXiv:2610.32000`, Oct 2026) to 4,002,707 (+1) via Cubic p=97 (g=5) +1 slack residue on W(2,9) (coloring length 4,002,706, modulus 97). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Lower Bound W(5, 9) >= 1,489,914,093** ([`van-der-waerden-wave3/van-der-waerden-5-9/`](van-der-waerden-wave3/van-der-waerden-5-9/), **PR #478 MERGED**): Strict new record improving W(5, 9) from 1,489,914,091 (Kim `arXiv:2610.32000`, Oct 2026) to 1,489,914,093 (+2) via BCT(p=7, +2 slack) o Xu(q=5158=2*2579) on W(2,9) (coloring length 1,489,914,092, modulus 36,106). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Lower Bound W(3, 11) >= 210,813,869** ([`van-der-waerden-wave3/van-der-waerden-3-11/`](van-der-waerden-wave3/van-der-waerden-3-11/), **PR #478 MERGED**): Strict new record improving W(3, 11) from 210,813,868 (Kim `arXiv:2610.32000`, Oct 2026) to 210,813,869 (+1) via Cubic p=1087 (g=3) +1 slack residue on W(2,11) (coloring length 210,813,868, modulus 1,087). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Van der Waerden Lower Bound W(4, 11) >= 12,859,645,950** ([`van-der-waerden-wave3/van-der-waerden-4-11/`](van-der-waerden-wave3/van-der-waerden-4-11/)): Strict new record improving W(4, 11) from 12,859,645,888 (Kim `arXiv:2610.32000`, Oct 2026) to 12,859,645,950 (+62) via Quartic p=61 (+1) o Cubic p=1087 (+1) on W(2,11) (coloring length 12,859,645,949, modulus 66,307). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*

### Board 4: `CodeTables.de` — Linear Codes over $\mathbb{F}_4$ (Markus Grassl) (6)
- **Linear Code [209, 10, 140]_4 over GF(4) (beats CodeTables LB 138)** ([`linear-codes-gf4-wave3/gf4-n209-k10-d140/`](linear-codes-gf4-wave3/gf4-n209-k10-d140/)): [209, 10, 140]_4 linear code over GF(4) improving CodeTables.de lower bound from 138 to 140 (+2, A_140=9495). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 140, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=140, A_d=9495. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Linear Code [208, 10, 139]_4 over GF(4) (beats CodeTables LB 137)** ([`linear-codes-gf4-wave3/gf4-n208-k10-d139/`](linear-codes-gf4-wave3/gf4-n208-k10-d139/)): [208, 10, 139]_4 linear code over GF(4) improving CodeTables.de lower bound from 137 to 139 (+2, A_139=4905). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 139, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=139, A_d=4905. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Linear Code [207, 10, 138]_4 over GF(4) (beats CodeTables LB 136)** ([`linear-codes-gf4-wave3/gf4-n207-k10-d138/`](linear-codes-gf4-wave3/gf4-n207-k10-d138/)): [207, 10, 138]_4 linear code over GF(4) improving CodeTables.de lower bound from 136 to 138 (+2, A_138=3729). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 138, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=138, A_d=3729. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Linear Code [206, 10, 137]_4 over GF(4) (beats CodeTables LB 136)** ([`linear-codes-gf4-wave3/gf4-n206-k10-d137/`](linear-codes-gf4-wave3/gf4-n206-k10-d137/)): [206, 10, 137]_4 linear code over GF(4) improving CodeTables.de lower bound from 136 to 137 (+1, A_137=2352). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 137, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=137, A_d=2352. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Linear Code [210, 10, 140]_4 over GF(4) (beats CodeTables LB 138)** ([`linear-codes-gf4-wave3/gf4-n210-k10-d140/`](linear-codes-gf4-wave3/gf4-n210-k10-d140/)): [210, 10, 140]_4 linear code over GF(4) improving CodeTables.de lower bound from 138 to 140 (+2, A_140=3930). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 140, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=140, A_d=3930. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Linear Code [211, 10, 140]_4 over GF(4) (beats CodeTables LB 139)** ([`linear-codes-gf4-wave3/gf4-n211-k10-d140/`](linear-codes-gf4-wave3/gf4-n211-k10-d140/)): [211, 10, 140]_4 linear code over GF(4) improving CodeTables.de lower bound from 139 to 140 (+1, A_140=2754). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 140, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=140, A_d=2754. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*

### Board 5: `coveringrepository.com` / LJCR — Covering Designs (6)
- **Covering Design C(38, 11, 3) <= 72** ([`covering-designs-wave3/c-38-11-3-b72/`](covering-designs-wave3/c-38-11-3-b72/)): Verified (38, 11, 3)-covering design with 72 blocks, strictly improving both the Oct 2026 Covering Repository bound (73, -1) and archived Mar 2026 LJCR bound (74, -2). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Covering Design C(47, 11, 3) <= 137** ([`covering-designs-wave3/c-47-11-3-b137/`](covering-designs-wave3/c-47-11-3-b137/)): Verified (47, 11, 3)-covering design with 137 blocks, strictly improving both the Oct 2026 Covering Repository bound (138, -1) and archived Mar 2026 LJCR bound (139, -2). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Covering Design C(48, 11, 3) <= 140** ([`covering-designs-wave3/c-48-11-3-b140/`](covering-designs-wave3/c-48-11-3-b140/)): Verified (48, 11, 3)-covering design with 140 blocks, strictly improving both the Oct 2026 Covering Repository bound (142, -2) and archived Mar 2026 LJCR bound (150, -10). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Covering Design C(49, 11, 3) <= 148** ([`covering-designs-wave3/c-49-11-3-b148/`](covering-designs-wave3/c-49-11-3-b148/)): Verified (49, 11, 3)-covering design with 148 blocks, strictly improving both the Oct 2026 Covering Repository bound (151, -3) and archived Mar 2026 LJCR bound (156, -8). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Covering Design C(51, 11, 3) <= 170** ([`covering-designs-wave3/c-51-11-3-b170/`](covering-designs-wave3/c-51-11-3-b170/)): Verified (51, 11, 3)-covering design with 170 blocks, strictly improving both the Oct 2026 Covering Repository bound (174, -4) and archived Mar 2026 LJCR bound (175, -5). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Covering Design C(52, 11, 3) <= 182** ([`covering-designs-wave3/c-52-11-3-b182/`](covering-designs-wave3/c-52-11-3-b182/)): Verified (52, 11, 3)-covering design with 182 blocks, strictly improving both the Oct 2026 Covering Repository bound (185, -3) and archived Mar 2026 LJCR bound (187, -5). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*

### Board 6: `Packomania` — High-Precision Circle Packings (Eckard Specht) (8)
- **Packomania crc_700 N=189 Circle Packing (r = 0.03180591056450...)** ([`packomania-wave3/crc_700_n189/`](packomania-wave3/crc_700_n189/)): New verified packing for crc_700 N=189 (exact_algebraic) achieving certified radius 0.03180591056450231029... (gain +0.000188293782008 over live Packomania 0.0316176167824947...). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Packomania crc_600 N=219 Circle Packing (r = 0.02727361522271...)** ([`packomania-wave3/crc_600_n219/`](packomania-wave3/crc_600_n219/)): New verified packing for crc_600 N=219 (non_lattice) achieving certified radius 0.02727361522271943650... (gain +0.000185953824838 over live Packomania 0.0270876613978812...). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Packomania crc_700 N=286 Circle Packing (r = 0.02592592592592...)** ([`packomania-wave3/crc_700_n286/`](packomania-wave3/crc_700_n286/)): New verified packing for crc_700 N=286 (exact_algebraic) achieving certified radius 0.02592592592592592592... (gain +0.000179346389565 over live Packomania 0.0257465795363611...). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Packomania crc_600 N=179 Circle Packing (r = 0.03002033659814...)** ([`packomania-wave3/crc_600_n179/`](packomania-wave3/crc_600_n179/)): New verified packing for crc_600 N=179 (non_lattice) achieving certified radius 0.03002033659814907422... (gain +8.80261031486e-5 over live Packomania 0.0299323104950004...). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Packomania crc_700 N=98 Circle Packing (r = 0.04374999999999...)** ([`packomania-wave3/crc_700_n98/`](packomania-wave3/crc_700_n98/)): New verified packing for crc_700 N=98 (exact_algebraic) achieving certified radius 0.04374999999999999999... (gain +7.77834191316e-5 over live Packomania 0.0436722165808683...). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Packomania crc_400 N=276 Circle Packing (r = 0.01985488774071...)** ([`packomania-wave3/crc_400_n276/`](packomania-wave3/crc_400_n276/)): New verified packing for crc_400 N=276 (exact_algebraic) achieving certified radius 0.01985488774071633894... (gain +5.77234197077e-5 over live Packomania 0.0197971643210086...). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Packomania crc_600 N=94 Circle Packing (r = 0.04089033465711...)** ([`packomania-wave3/crc_600_n94/`](packomania-wave3/crc_600_n94/)): New verified packing for crc_600 N=94 (non_lattice) achieving certified radius 0.04089033465711661077... (gain +5.24624283539e-5 over live Packomania 0.0408378722287627...). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Packomania crc_800 N=333 Circle Packing (r = 0.02566100110573...)** ([`packomania-wave3/crc_800_n333/`](packomania-wave3/crc_800_n333/)): New verified packing for crc_800 N=333 (exact_algebraic) achieving certified radius 0.02566100110573018527... (gain +2.13790721493e-6 over live Packomania 0.0256588631985152...). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*

### Board 7: `google-deepmind/formal-conjectures` — Lean 4 Formalizations (6 Modules: 48 Public / 39 `#print axioms`-Audited Headline Theorems)
> **Upstream PRs (open):** [`#10233`](https://github.com/google-deepmind/formal-conjectures/pull/10233) (`ErdosProblems/1011.lean`, `four_lower` for $n \ge 12$ and `four_lower_11` for $n = 11$), [`#10234`](https://github.com/google-deepmind/formal-conjectures/pull/10234) (`OEIS/215926.lean`), [`#10235`](https://github.com/google-deepmind/formal-conjectures/pull/10235) (`OEIS/102847.lean`) · **Preprint:** [`aiXiv:2612.03873v4`](https://aixiv.online/abs/2612.03873).
- **Lean 4 Formalization: Erdos1011Analytic.lean (10 audited theorems, kernel-verified)** ([`lean4-wave3/erdos1011analytic/`](lean4-wave3/erdos1011analytic/)): Independently compiled Lean 4 formalization `Erdos1011Analytic.lean` (272 lines, 10 theorems, 0 warnings, 0 `sorry`/`admit`/`axiom`/`native_decide`, standard axioms only) certifying the $n \ge 44$ analytic inequalities, RWWY Subcase 1.1 repair, and weaker $33/34/38$ `decide` threshold windows (the sharpened $n \ge 29, 31, 34$ thresholds are proved in [`aiXiv:2612.03871v2`](https://aixiv.online/abs/2612.03871) Step 7). *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Lean 4 Formalization: OEIS_A239455_LookAndSay.lean (5 theorems, kernel-verified)** ([`lean4-wave3/oeis-a239455-lookandsay/`](lean4-wave3/oeis-a239455-lookandsay/)): Independently compiled Lean 4 formalization OEIS_A239455_LookAndSay.lean (249 lines, 5 theorems, 0 warnings, 0 actual sorry/admit/axiom/native_decide, standard axioms only). Independently verified in Wave 3.5: zero raw-text matches for sorry/admit/native_decide/unsafe/axiom even in comments, zero theorem/proof changes confirmed by diff, clean Lean kernel compile (exit 0, 0 warnings), standard axioms only. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Lean 4 Formalization: OEIS_A006531_A179929_Periodicity.lean (12 theorems, kernel-verified)** ([`lean4-wave3/oeis-a006531-a179929-periodicity/`](lean4-wave3/oeis-a006531-a179929-periodicity/)): Independently compiled Lean 4 formalization OEIS_A006531_A179929_Periodicity.lean (544 lines, 12 theorems, 0 warnings, 0 actual sorry/admit/axiom/native_decide, standard axioms only). Independently verified in Wave 3.5: zero raw-text matches for sorry/admit/native_decide/unsafe/axiom even in comments, zero theorem/proof changes confirmed by diff, clean Lean kernel compile (exit 0, 0 warnings), standard axioms only. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Lean 4 Formalization: PR1_Erdos1011_FourLower.lean (2 theorems, kernel-verified)** ([`lean4-wave3/pr1-erdos1011-fourlower/`](lean4-wave3/pr1-erdos1011-fourlower/)): Independently compiled Lean 4 formalization PR1_Erdos1011_FourLower.lean (328 lines, 2 theorems, 0 warnings, 0 actual sorry/admit/axiom/native_decide, standard axioms only). Independently verified in Wave 3.5: zero raw-text matches for sorry/admit/native_decide/unsafe/axiom even in comments, zero theorem/proof changes confirmed by diff, clean Lean kernel compile (exit 0, 0 warnings), standard axioms only. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Lean 4 Formalization: PR2_OEIS_215926_Variants.lean (4 theorems, kernel-verified)** ([`lean4-wave3/pr2-oeis-215926-variants/`](lean4-wave3/pr2-oeis-215926-variants/)): Independently compiled Lean 4 formalization PR2_OEIS_215926_Variants.lean (257 lines, 4 theorems, 0 warnings, 0 actual sorry/admit/axiom/native_decide, standard axioms only). Independently verified in Wave 3.5: zero raw-text matches for sorry/admit/native_decide/unsafe/axiom even in comments, zero theorem/proof changes confirmed by diff, clean Lean kernel compile (exit 0, 0 warnings), standard axioms only. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*
- **Lean 4 Formalization: PR3_OEIS_102847_ModularObstructions.lean (6 theorems, kernel-verified)** ([`lean4-wave3/pr3-oeis-102847-modularobstructions/`](lean4-wave3/pr3-oeis-102847-modularobstructions/)): Independently compiled Lean 4 formalization PR3_OEIS_102847_ModularObstructions.lean (199 lines, 6 theorems, 0 warnings, 0 actual sorry/admit/axiom/native_decide, standard axioms only). Independently verified in Wave 3.5: zero raw-text matches for sorry/admit/native_decide/unsafe/axiom even in comments, zero theorem/proof changes confirmed by diff, clean Lean kernel compile (exit 0, 0 warnings), standard axioms only. *(Critic-verified `CRITIC_PASS`, Shlok Bendkule, ORCID `0009-0004-8376-4387`)*

<!-- WAVE_1_END -->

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
