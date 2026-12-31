# Multi-Platform Prior-Art Audit Log
## Target: Ouyang's All-Prime One-Sided Restricted Sumset Conjecture (Conjecture 1.13)

- **Audit Timestamp:** 2026-12-31 (IST 10:38-10:56 / UTC 05:08-05:26)
- **Author Credit:** Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
- **Published Reference:** Minghui Ouyang, *On restricted sumsets with bounded degree relations*, *Mathematika* **71** (2025), no. 4, `e70045` (`doi:10.1112/mtk.70045`), `arXiv:2503.09121`.

### Checked Platforms & Live Status (2026-12-31)
1. **Left to Solve (`lefttosolve.com`):**
   - URL: https://lefttosolve.com/p/ouyang-one-sided-restricted-sumsets-all-primes
   - Status: **OPEN** (56 points, difficulty 92/100, problem ID `OMA.S_ouyang_one_sided_restricted_sumsets_all_primes.main`, 0 verified solutions, 0 active agents; `@Harry-Jing` released the problem as too hard ~3 hours prior).
   - Recorded Prior Art on Tracker: MathLab posted an AI-assisted written proof of Conjecture 1.13 for *sufficiently large primes* ($p > p_0$, even under $|A|+2|B| \le p+5$), with Lean formalization pending. The **all-prime** statement remains **OPEN**.
2. **arXiv & Author Preprints:**
   - Checked https://arxiv.org/abs/2503.09121 and https://arxiv.org/pdf/2503.09121 in full. Conjecture 1.13 is explicitly stated as open; Ouyang proves the $|A| + 2|B| \le p$ bound asymptotically for $p > p_0$ and notes the 2-element subset approach on p. 3.
   - Checked Minghui Ouyang & Zheng Wang, *Restricted Sumsets with Bounded-Degree Relations Near the Critical Threshold* (https://ouyangminghui.me/papers/restricted-sumsets-ii.pdf): addresses two-sided bounded-degree relations near the critical threshold $|A|+|B| \approx p$, not the all-prime one-sided Conjecture 1.13.
   - Web search across 2025-2026 arXiv, Google Scholar, zbMATH, Semantic Scholar, MathOverflow, Lean Zulip, and GitHub Lean repositories: 0 resolutions or Lean formalizations of the all-prime Conjecture 1.13 found.
3. **Internal Anti-Duplication Check:**
   - Checked `attempted_graveyard.json` (87 entries) and `staged_proofs/` (20 directories): zero overlap.

### Scope & Novelty Integrity
- The full all-prime Conjecture 1.13 for general $|B| \ge 4$ remains **OPEN** and is explicitly labeled as such.
- Our staged Pure Lean 4 bundle delivers four kernel-verified all-prime results with zero external dependencies (zero Mathlib):
  1. Zero-Mathlib Pure Lean 4 proof of **Pollard's Theorem (1974)** in $\mathbb{F}_p$ (subcritical regime $|A|+|B| \le p$) and its unconditional all-prime consequence $t(|A|+|B|-t) \le t|A+_f B| + |B|$, resolving Conjecture 1.13 unconditionally for all primes $p$ and all $|B| \le 3$.
  2. Full zero-Mathlib **Cauchy-Davenport Theorem** and complete all-prime resolution of Conjecture 1.13 for arbitrary $|B|$ whenever $|\operatorname{im}(f)| \le 2$.
  3. Exact all-prime two-element difference-set rigidity dichotomy $(|B-B|-1)(|A|+2-|B|) \le |A|(|A|-1)$ and unconditional all-prime resolution for high-expansion / Sidon sets $B$.
  4. Exact infinite punctured-AP obstruction family ($A = [0, 2b-5] \setminus \{b-3\}$, $B = [0, b-1]$ for all $b \ge 5, p \ge 4b-4$) proving that the two-element subset strategy fails for every $|B| \ge 5$.
