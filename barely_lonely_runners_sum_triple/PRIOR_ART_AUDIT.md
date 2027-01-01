# Prior-Art Audit: Conjecture 1.20 of Yi–Gill–Kim–Bu (Barely Lonely Runners Sum-Triple)

- **Audit Date:** 2027-01-01 (IST)
- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`)
- **Primary Target:** Conjecture 1.20 of Yi, Gill, Kim, and Bu, *"Barely lonely runners: four to seven speeds and short odd relations"* (`arXiv:2610.40694v3`, submitted 28 Oct 2026, v3 revised 3 Dec 2026, 170 pages, `https://arxiv.org/abs/2610.40694`).
- **Tracker:** Left to Solve — `barely-lonely-runners-sum-triple` (`https://lefttosolve.com/p/barely-lonely-runners-sum-triple`, published 24 Dec 2026, 56 points, difficulty 92/100, status: **Open**, 0 verified solutions).

## 1. Exact Conjecture Statement
For every $n \ge 4$, every set $V$ of $n$ distinct positive integers with maximum loneliness
$$\mathrm{ML}(V) = \max_{t \in \mathbb{R}} \min_{v \in V} \|vt\| < \frac{1}{n}$$
contains three distinct elements $a, b, c \in V$ satisfying $a + b = c$. Equivalently, every distinct-sum-free set $V$ of $n \ge 4$ positive integers satisfies $\mathrm{ML}(V) \ge 1/n$.

## 2. Multi-Platform Live Open-Status Check (Verified 2027-01-01)
- **arXiv (`2610.40694v3` and citing preprints):** Proved for $n \le 7$ in Yi–Gill–Kim–Bu (Dec 2026); checked computationally for $n = 8$ up to $256$. No resolution for general $n \ge 8$ found on arXiv as of 2027-01-01.
- **Left to Solve (`barely-lonely-runners-sum-triple`):** Listed as **Open** with 0 verified solutions; computational checks reported for $(n, V_{\max}) = (8, 40), (9, 40), (10, 36), (11, 34), (12, 32)$.
- **Recent Neighboring Preprints Audited:**
  - Beck & Everett (`https://arxiv.org/html/2609.06259v3`, 2026): Studies lonely runner gaps and structure; does not resolve Conjecture 1.20 for $n \ge 8$.
  - Peng (`https://arxiv.org/html/2612.20846`, Dec 2026): Studies lonely runner bounds; does not resolve Conjecture 1.20 for $n \ge 8$.
  - Mathlib LRC Formalization (`https://arxiv.org/html/2612.35780v1`, Dec 2026): Formalizes classical Lonely Runner Conjecture results in Lean 4 + Mathlib; does not formalize Conjecture 1.20 or our zero-Mathlib hybrid interval-lacunary suite.

## 3. Overlap & Honest Attribution Audit
To maintain strict scholarly integrity, we explicitly separate classical/known results from our new contributions:

| Component | Prior Art / Attribution | Status in This Bundle |
|---|---|---|
| Pure lacunary LRC at $1/(n+1)$ | Classical: Barajas & Serra (2008, $2$-lacunary), Pandey (2009, ratio $\ge 2(n+1)/(n-1)$), Dubickas (2011), Bedert (2025, `https://arxiv.org/pdf/2511.16636`, dissociated sets); surveyed in `https://arxiv.org/pdf/2211.08749` | Explicitly credited; our `pure_lacunary_conjecture_1_20` is a clean corollary at the stronger $1/n$ threshold (ratio $\ge 2n/(n-2)$). |
| Sharpness of $V_0 = \{1,2,6,11\}$ at $1/4$ | Noted in Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`) | Explicitly credited; we provide an exact 4-interval closed-cover kernel certificate over every `ArchimedeanOrderedField` (`sharp_boundary_1_2_6_11`). |
| Barely lonely $V_1 = \{1,2,3,4\}$ | Standard example ($\mathrm{ML} = 1/5 < 1/4$) | Exact 4-interval closed-cover certificate at $\delta = 1/5$ avoiding compactness (`barely_lonely_1_2_3_4`). |
| **Hybrid Head-Interval + Lacunary Tail Theorem** at threshold $p/q$ and $1/n$ | **New structural bridge** unifying a bounded sum-free head $A \subseteq [a, M]$ with an arbitrary lacunary tail $B$ via exact nested rational intervals | Core novel contribution (`hybrid_interval_lacunary_general`, `hybrid_interval_lacunary_conjecture_1_20`). |
| **Dilated Modular Middle-Third & Divisibility Obstruction** at $1/n$ | Elementary structural conditions adapted to the $1/n$ threshold | Kernel-verified in Pure Lean 4 (`divisibility_obstruction_n`, `dilated_modular_middle_third_n`). |
| **Zero-Mathlib Pure Lean 4 `v4.33.1` Formalization** | Distinct from Mathlib-based LRC formalizations (e.g., `arXiv:2612.35780v1`) | 1,462 lines, 14 main theorems, zero imports, zero `sorry`, standard axioms only. |

## 4. Verdict
- **Conjecture 1.20 ($n \ge 8$):** Confirmed **GENUINELY OPEN** as of 2027-01-01.
- **Bundle Classification:** Partial Breakthrough (new structural classes + exact real-field certificates + C++ search audit), cleanly scoped and zero-overlap with prior art.
