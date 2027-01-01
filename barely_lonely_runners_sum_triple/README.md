# Barely Lonely Runners Sum-Triple Conjecture (Yi–Gill–Kim–Bu Conjecture 1.20)

- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`)
- **Date:** 2027-01-01
- **Target Conjecture:** Conjecture 1.20 of Yi, Gill, Kim, and Bu, *"Barely lonely runners: four to seven speeds and short odd relations"* (`arXiv:2610.40694v3`, Dec 2026; `https://lefttosolve.com/p/barely-lonely-runners-sum-triple`).
- **Verification Toolchain:** Pure Lean 4 `v4.33.1` (`leanprover/lean4:v4.33.1`), **zero Mathlib**, zero external imports, zero `sorry`/`admit`/`native_decide`/custom axioms.

## Problem Statement
For $n \ge 4$, let $V \subset \mathbb{Z}_{>0}$ be a set of $n$ distinct positive integers. The *maximum loneliness* of $V$ is
$$\mathrm{ML}(V) = \max_{t \in \mathbb{R}} \min_{v \in V} \|vt\|,$$
where $\|x\| = \min_{k \in \mathbb{Z}} |x - k|$. Conjecture 1.20 asserts that if $\mathrm{ML}(V) < 1/n$, then $V$ contains three distinct elements $a, b, c \in V$ with $a + b = c$ (equivalently, every distinct-sum-free set $V$ of size $n \ge 4$ satisfies $\mathrm{ML}(V) \ge 1/n$). The conjecture is proved for $n \le 7$ in `arXiv:2610.40694v3` and remains **open for general $n \ge 8$**.

## Scope & Honest Framing
This bundle establishes **unconditional, kernel-verified structural resolutions** of Conjecture 1.20 for broad infinite families of arbitrary size $n$ (in particular, all $n \ge 8$), together with exact real-field boundary certificates over an arbitrary `ArchimedeanOrderedField R` (avoiding Mathlib and avoiding compactness). The general case $n \ge 8$ remains open and is documented in the companion Campaign Dossier.

We explicitly credit prior art in the Lonely Runner literature: Barajas & Serra (2008), Pandey (2009), Dubickas (2011), and Bedert (2025, `arXiv:2511.16636`) for lacunary/dissociated bounds at the classical $1/(n+1)$ threshold; Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`) for the conjecture, $n \le 7$ resolution, and the sharp $n=4$ boundary example $\{1, 2, 6, 11\}$; and `arXiv:2612.35780v1` for Mathlib-based LRC formalization.

## Kernel-Verified Theorem Suite (14 Main Theorems, Pure Lean 4 `v4.33.1`)

1. **Real-Field Bridge (`AOF.rational_witness_implies_real`, `AOF.mlLeReal_of_half_interval`)**:
   - Lifts exact rational lower-bound witnesses (`Nat` cross-multiplication) to every `ArchimedeanOrderedField R`.
   - Reduces upper bounds $\mathrm{ML}_R(V) \le p/q$ across all $t \in R$ to the half-interval $[0, 1/2]$ via integer translation and reflection symmetry.
2. **Divisibility Obstruction (`divisibility_obstruction`, `divisibility_obstruction_n`)**:
   - Any $V$ with $\mathrm{ML}(V) < 1/n$ must contain at least one multiple of every integer $q \in [2, n]$; equivalently, if some $q \in [2, n]$ divides no $v \in V$, then $\mathrm{ML}(V) \ge 1/q \ge 1/n$.
3. **Dilated Modular Middle-Third Theorem (`dilated_modular_lower_bound`, `dilated_modular_middle_third`, `dilated_modular_middle_third_n`)**:
   - If there exist $d \ge 1$ and modulus $m \ge 4$ such that every $v \in V$ has $d \cdot v \bmod m$ outside the open bad band around $0$ (in particular, in $[m/3, 2m/3]$ or in $[a, M]$ with $M < 2a$), then $\mathrm{ML}(V) \ge 1/n$ (at $t = d/m$).
4. **Bounded-Interval Sum-Free Resolution (`interval_sum_free_sharp_bound`, `interval_sum_free_conjecture_1_20`)**:
   - For any $0 < a \le M < 2a$ (the canonical sum-free interval) and any $V \subseteq [a, M]$, $\mathrm{ML}(V) \ge \frac{a}{a + M} > \frac{1}{3} \ge \frac{1}{n}$ for all $n \ge 3$ (evaluated at $t = \frac{1}{a+M}$).
5. **Hybrid Head-Interval + Lacunary Tail Theorem (`hybrid_interval_lacunary_general`, `hybrid_interval_lacunary_conjecture_1_20`, `pure_lacunary_conjecture_1_20`)** — *Primary New Structural Bridge*:
   - Splits $V = A \cup B$ into an arbitrary non-empty head $A \subseteq [a, M]$ ($0 < a \le M < 2a$) and a sorted tail $B = [b_0, b_1, \dots, b_{k-1}]$ satisfying:
     - First-step handoff from the head safe interval: $b_0 \cdot (q(a + M) - p(a + M) \dots)$ — concretely, at threshold $p/q = 1/n$ ($n \ge 3$):
       $$b_0 \cdot (n(a+M) - 2(a+M)) \ge \dots \quad\text{i.e., } b_0 \text{ clears the head interval } \left[\frac{1}{na}, \frac{n-1}{nM}\right]$$
       and each subsequent ratio satisfies $b_{i+1} / b_i \ge \frac{2(n-1)}{n-2}$ (generalized to arbitrary $0 < 2p < q$).
   - Proves via exact nested rational intervals (`NatInterval` + `nested_interval_step`) that $\mathrm{ML}(A \cup B) \ge p/q$ (and $\ge 1/n$ for all $n \ge 3$), giving a unified resolution of Conjecture 1.20 for arbitrary-size hybrid sets and pure lacunary sets.
6. **Exact Real-Field Boundary Certificates (`sharp_boundary_1_2_6_11`, `barely_lonely_1_2_3_4`)**:
   - `sharp_boundary_1_2_6_11`: Proves over every `ArchimedeanOrderedField R` that $V_0 = \{1, 2, 6, 11\}$ is distinct-sum-free and satisfies $\mathrm{ML}_R(V_0) = 1/4$ exactly (witness $t = 1/4$ for $\ge 1/4$; exact 4-interval closed cover $[0, 1/4] \cup [1/4, 13/44] \cup [13/44, 3/8] \cup [3/8, 1/2]$ for $\le 1/4$).
   - `barely_lonely_1_2_3_4`: Proves over every `ArchimedeanOrderedField R` that $V_1 = \{1, 2, 3, 4\}$ satisfies $\mathrm{ML}_R(V_1) \le 1/5 < 1/4$ (exact 4-interval closed cover $[0, 1/5] \cup [1/5, 3/10] \cup [3/10, 2/5] \cup [2/5, 1/2]$) and contains the distinct sum-triple $1 + 2 = 3$.

## Computational Search Summary (Exact `__int128` Interval-Union C++)
Exhaustive & simulated-annealing exact rational interval-union searches across $n \in \{8, 9, 10, 11, 12, 14, 16\}$ up to $v_{\max} = 2000$ in both distinct-sum-free and strongly-sum-free modes found **0 counterexamples** to Conjecture 1.20. The tightest distinct-sum-free instances observed were:
- $n = 8$: $V = \{1, 9, 16, 21, 27, 33, 41, 45\}$, $\mathrm{ML}(V) = 1/6$ ($n \cdot \mathrm{ML}(V) = 4/3 \approx 1.333333$).
- $n = 9$: $\mathrm{ML}(V) = 9/58$ ($n \cdot \mathrm{ML}(V) \approx 1.396552$).
- $n = 11$: $\mathrm{ML}(V) = 9/70$ ($n \cdot \mathrm{ML}(V) \approx 1.414286$).

## Reproduction
```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lean barely_lonely_runners_sum_triple.lean
sha256sum -c SHA256SUMS.txt
```
Expected: exit code `0`, zero warnings, zero errors, and `#print axioms` listing only standard axioms (`propext`, `Quot.sound`, and `Classical.choice` for the inductive nested-interval theorems).
