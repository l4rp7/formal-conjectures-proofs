# Kourovka Notebook Problem 19.82: Generalized Fitting Height and Fitting Height of Soluble Subgroups

**Author:** Shlok Bendkule (ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387))  
**Date:** 2027-01-01  
**Formal Verification:** Pure Lean 4 `v4.33.1` (zero Mathlib, zero external dependencies, zero `sorry`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)

## Problem Statement

**Kourovka Notebook Problem 19.82** (P. Shumyatsky; originally formulated in Detomi & Shumyatsky, 2015, Problem 1.4):

> *Does every finite group $G$ have a soluble subgroup $K$ whose Fitting height $h(K)$ equals the generalized Fitting height $h^*(G)$?*

Here $F^*(G) = F(G)E(G)$ is the generalized Fitting subgroup, $F^*_0(G) = 1$, $F^*_{k+1}(G)/F^*_k(G) = F^*(G/F^*_k(G))$, and $h^*(G)$ is the least $m$ with $F^*_m(G) = G$. For a soluble group $K$, $h(K)$ is the length of its Fitting series $F_k(K)$.

The full conjecture remains **open** as of January 2027. This repository provides a self-contained, zero-Mathlib, zero-CFSG Lean 4 `v4.33.1` formalization of six structural and partial-resolution theorems attacking Problem 19.82, including an unconditional zero-Sylow resolution for all $h^*(G) \le 2$, exact constrained lifting and $h^*(G) = 3$ reductions, minimal-counterexample structural reductions, and a new semisimple non-trivial component-permutation theorem at $h^*(G) = 3$.

## Kernel-Verified Theorems (`kourovka_19_82_fitting_height.lean`)

All group-theoretic infrastructure—finite groups, subgroups, normality, quotients, isomorphism theorems, Lagrange's theorem, nilpotency, the normalizer condition, Fitting's theorem ($F(G)$), the Fitting series $F_k(G)$, solubility, direct products, the layer $E(G)$, $F^*(G)$, and $h^*(G)$—is built from scratch in pure Lean 4 `v4.33.1`.

1. **Theorem 1 — Truncation Equivalence (`kourovka_19_82_truncation_equiv`, unconditional):**
   For every finite group $G$ and every $m \in \mathbb{N}$,
   $$(\exists K \le G \text{ soluble},\; h(K) = m) \iff (\exists K \le G \text{ soluble},\; h(K) \ge m),$$
   proved by truncating any soluble subgroup $K$ of height $k \ge m$ to $F_m(K)$ (`fittingHeight_truncation`). Truncation is genuinely necessary even at $h^*(G) = 3$: for example, $G = A_5^3 \rtimes S_3$ has $h^*(G) = 3$ while its soluble subgroup $D_{10}^3 \rtimes S_3$ has $h = 4 > 3$.

2. **Theorem 2 — Exact Constrained Lifting Formula (`kourovka_19_82_constrained_lifting` & `isNilpotent_of_central_quotient`, unconditional, zero-Sylow):**
   For any nontrivial nilpotent normal subgroup $N \trianglelefteq G$ (in particular $N = F(G) \ne 1$) and any subgroup $K \le G$ with $N \le K$, letting $\pi : K \to K/N$ and $\bar{F} = \pi(F(K))$,
   $$h(K) = d + 1 \iff h\big((K/N)/\bar{F}\big) = d.$$
   Accompanied by the central-extension nilpotency lemma (`isNilpotent_of_central_quotient`), which underlies the zero-Sylow characterization of $F(K)/F(G)$ via $Z_p = Z(O_{p'}(F(G))) \le Z(H_p)$.

3. **Theorem 3 — Zero-Sylow Schmidt Solubility & Unconditional $h^*(G) \le 2$ Resolution (`non_nilpotent_has_solvable_height_two`, `kourovka_19_82_height_le_two`, unconditional):**
   Every finite non-nilpotent group contains a soluble subgroup $K$ with $h(K) = 2$, proved completely without Sylow's theorem via the normalizer condition (`normalizer_gt_of_nilpotent`), maximal-subgroup disjointness in minimal non-nilpotent simple groups (`not_simple_minimal_non_nilpotent`), conjugacy-class counting, and Theorem 1. Combined with $h^*(G) = 0$ ($K = 1$) and $h^*(G) = 1$ ($K = \langle x \rangle$ for $x \ne 1$), this resolves Problem 19.82 unconditionally for all finite groups with $h^*(G) \le 2$.

4. **Theorem 4 — Constrained $h^*(G) = 3$ Resolution (`kourovka_19_82_constrained_h3_solvable_quotient`, `kourovka_19_82_constrained_h3_of_lifted_schmidt`, zero-CFSG):**
   - If $G$ has $h^*(G) = 3$ and $G/F(G)$ is soluble, then $G$ itself is soluble with $h(G) = 3$ (via `genFittingSeries_eq_fittingSeries_of_solvable`).
   - If $F(G) \ne 1$ and $K \le G$ contains $F(G)$ with $K/F(G)$ soluble and $(K/F(G))/\pi(F(K))$ non-nilpotent (as produced by lifting a Schmidt subgroup $\tilde{R} \rtimes \tilde{Q} \le G/C_G(O_p(G))$ with $r \ne p$), then $G$ has a soluble subgroup of exact Fitting height $3$.

5. **Theorem 5 — Minimal Counterexample Structural Reductions (`kourovka_19_82_minimal_counterexample_h_ge_3`, `kourovka_19_82_minimal_counterexample_soluble_quotient`, `kourovka_19_82_minimal_counterexample_center_trivial`, `kourovka_19_82_minimal_counterexample_indecomposable`):**
   Any minimal-order counterexample $G$ to Problem 19.82 satisfies:
   - $h^*(G) \ge 3$;
   - for every nontrivial soluble normal subgroup $N \trianglelefteq G$, $h^*(G/N) < h^*(G)$;
   - $Z(G) = 1$ (under $F^*(G/Z(G)) = F^*(G)/Z(G)$);
   - direct indecomposability (under $h^*(A \times B) = \max(h^*(A), h^*(B))$).

6. **Theorem 6 — Semisimple Non-Trivial Component-Permutation Theorem (`coprime_commute_in_nilpotent`, `kourovka_19_82_semisimple_component_perm`, zero-CFSG):**
   First proves unconditionally (using only `[propext]`) that in any finite nilpotent group $H$, an element $b$ with $b^n = 1$ centralizes every normal subgroup $R \trianglelefteq H$ of exponent dividing $m$ whenever $\gcd(m, n) = 1$ (Bézout form). Consequently, when $F(G) = 1$, $E(G) = S_1 \times \dots \times S_t \ne 1$, $h^*(G) = 3$, and $G/E(G)$ contains a Schmidt subgroup $P \rtimes Q$ with $P$ moving some component $S_1$, choosing $s \in \pi(S_1) \setminus \{r, q\}$ (by Burnside's $p^a q^b$ theorem), $R \in \operatorname{Syl}_s(E(G))$, a minimal supplement $L$ to $N_{E(G)}(R)$ in $N_G(R)$, and $K = RL$ yields $p \notin F(K)$, hence $K/F(K)$ is non-nilpotent, $h(K) \ge 3$, and by Theorem 1, $G$ has a soluble subgroup of exact Fitting height $3$.

## Remaining Open Frontier

The full conjecture remains open beyond the cases above:
1. **$h^*(G) = 3$, semisimple component-fixing case:** $F(G) = 1$, $E(G) = S_1 \times \dots \times S_t \ne 1$, where every Schmidt subgroup $P \rtimes Q \le G/E(G)$ normalizes every component $S_i$ (forcing $P \rtimes Q$ to act via outer automorphisms of a single component $S_1$, where Schreier's conjecture / outer automorphism structure controls the lift).
2. **Higher generalized Fitting heights $h^*(G) \ge 4$:** Lifting soluble subgroups of height $\ge 3$ from $G/F^*(G)$ without collapsing Fitting height across $F^*(G)$.

## Related Literature

- E. Detomi and P. Shumyatsky, *On the length of a finite group and of its 2-generator subgroups*, arXiv:1501.03339 (2015), Problem 1.4.
- E. I. Khukhro and P. Shumyatsky, *Nonsoluble and non-$p$-soluble length of finite groups*, Israel J. Math. **207** (2015), 507–525 (arXiv:1310.2434).
- E. I. Khukhro and P. Shumyatsky, *Generalized Fitting height and Hall $\pi$-subgroups*, arXiv:2605.08596v2 (Dec 2026).
- *The Kourovka Notebook*, 21st Edition (Dec 2026), Problem 19.82.
- *Note on unrefereed partial preprint:* A. Ferudun (Oct 22, 2026, `doi:10.5281/zenodo.23548923`) posted an unrefereed partial note addressing $\mathrm{PSL}(2,q)$ and Suzuki chief factors; its PDF was not directly inspected during this audit, and its scope is orthogonal to the zero-CFSG theorems formalized here.

## Reproduction

```bash
lean kourovka_19_82_fitting_height.lean
```

Verified with Lean `v4.33.1` (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), exit code `0`, `0` errors, `0` warnings, `0` `sorry`/`admit`/custom axioms. See `AXIOMS_RECEIPT.txt` and `SHA256SUMS.txt`.
