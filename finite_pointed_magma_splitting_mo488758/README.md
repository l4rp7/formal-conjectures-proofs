# Formal Resolution of MathOverflow #488758 & Math.SE #5127941: Finite Pointed Magma Splitting Theorem

- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)
- **Date:** 2026-12-29
- **Verification Toolchain:** Pure Lean 4 `v4.33.1` (zero external dependencies, zero `sorry`/`admit`/`native_decide`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
- **Primary Sources:**
  - MathOverflow #488758 (*"A question on finite pointed magmas"*, Keith J. Bauer, asked 2025-03-03, 0 answers): `https://mathoverflow.net/questions/488758/a-question-on-finite-pointed-magmas`
  - Mathematics Stack Exchange #5127941 (*"Does there exist a finite pointed magma with a nontrivial isolated element?"*, Keith J. Bauer, asked 2026-03-09, 0 answers): `https://math.stackexchange.com/questions/5127941/does-there-exist-a-finite-pointed-magma-with-a-nontrivial-isolated-element`

## Problem Statement & Verdict

Let $F$ be the initial pointed magma (the free magma on one generator, i.e., full binary trees with one leaf symbol).

- **MathOverflow #488758 (Answer: YES):** For any finite pointed magma $(M, \cdot, x)$ and any $m \in M$ such that $\{t \in F : t(x) = m\}$ is infinite, does there exist a finite pointed magma $(N, \cdot, y)$ and distinct elements $n_1 \neq n_2 \in N$ such that both $\{t \in F : t(x) = m \land t(y) = n_1\}$ and $\{t \in F : t(x) = m \land t(y) = n_2\}$ are infinite?
- **Math.SE #5127941 (Answer: NO):** Does there exist a finite pointed magma with a nontrivial isolated element?
- **Topological Corollary:** Because the remainder $\hat{F} \setminus F$ of the profinite completion $\hat{F}$ of the initial pointed magma $F$ is a nonempty compact totally disconnected metrizable space (as established by Bauer in MO #487470 and MO #488758) and this theorem proves that $\hat{F} \setminus F$ has **no isolated points**, Brouwer's characterization implies that $\hat{F} \setminus F$ is **homeomorphic to the Cantor space**.

## Plain-English Mathematical Proof

1. **Bounded-Height Finiteness:** Define the height $h(t)$ and leaf count $\ell(t)$ of every binary tree $t \in F$ by $h(\mathrm{gen}) = 0$, $h(a \cdot b) = 1 + \max(h(a), h(b))$, $\ell(\mathrm{gen}) = 1$, and $\ell(a \cdot b) = \ell(a) + \ell(b)$. For every $d \in \mathbb{N}$, the set $\{t \in F : h(t) \le d\}$ is finite (inductively bounded in size by $T_0 = 1$, $T_{d+1} \le 1 + T_d^2$).
2. **Height Extraction:** Since $M$ is finite, let $k = |M|$ (or any $k$ with a surjection $\mathrm{Fin}\, k \twoheadrightarrow M$). Because $S = \{t \in F : \mathrm{eval}_M(t) = m\}$ is infinite, $S$ cannot be contained in the finite set $\{t \in F : h(t) < k\}$, so there exists $t^* \in S$ with $h(t^*) \ge k$.
3. **Tree Pumping via Pigeonhole:** Follow a longest root-to-leaf path of length $k$ in $t^*$. This yields $k$ non-trivial one-hole contexts $s_0, \dots, s_{k-1}$ and $k + 1$ nested subtrees $u_0 \supsetneq u_1 \supsetneq \dots \supsetneq u_k$ with $u_0 = t^*$. By the Pigeonhole Principle on $\mathrm{Fin}\,(k+1) \to \mathrm{Fin}\,k$, there exist indices $0 \le i < j \le k$ such that $\mathrm{eval}_M(u_i) = \mathrm{eval}_M(u_j)$.
4. **Context Decomposition:** Write $t^* = D[u_i]$ and $u_i = C[u_j]$, where $C = s_i \circ \dots \circ s_{j-1}$ is a non-trivial one-hole context ($C \neq \mathrm{hole}$). Every non-hole context adds at least one leaf outside its hole, so $L := \mathrm{addedLeaves}(C) \ge 1$.
5. **Infinite Pumped Family in $S$:** Define $t_r := D[C^r[u_j]]$ for $r \in \mathbb{N}$. By congruence of $\mathrm{eval}_M$ under context plugging and induction on $r$:
   - $\mathrm{eval}_M(C^r[u_j]) = \mathrm{eval}_M(u_j) = \mathrm{eval}_M(u_i)$, hence $\mathrm{eval}_M(t_r) = \mathrm{eval}_M(D[u_i]) = \mathrm{eval}_M(t^*) = m$ for all $r \in \mathbb{N}$.
   - $\ell(t_r) = c_0 + r L$ where $c_0 = \mathrm{addedLeaves}(D) + \ell(u_j)$, which grows strictly with $r$ since $L \ge 1$.
6. **Monogenic Modular Splitting Magma:** Define the finite cyclic pointed magma
   $$N := (\mathbb{Z} / (2L)\mathbb{Z},\; +,\; 1 \bmod 2L).$$
   Since $2L \ge 2$, $N$ is finite and monogenic (every element of $\mathbb{Z}/(2L)\mathbb{Z}$ is hit by a right-leaning comb tree). By structural induction, $\mathrm{eval}_N(t) = \ell(t) \bmod 2L$ for all $t \in F$.
7. **Two Disjoint Infinite Subfamilies:** Let $n_1 := c_0 \bmod 2L$ and $n_2 := (c_0 + L) \bmod 2L$. Because $0 < L < 2L$, $n_1 \neq n_2$. Moreover:
   - For even $r = 2q$, $\ell(t_{2q}) = c_0 + 2qL \equiv c_0 \pmod{2L}$, so $\mathrm{eval}_N(t_{2q}) = n_1$ with $\ell(t_{2q}) \ge q$.
   - For odd $r = 2q + 1$, $\ell(t_{2q+1}) = c_0 + L + 2qL \equiv c_0 + L \pmod{2L}$, so $\mathrm{eval}_N(t_{2q+1}) = n_2$ with $\ell(t_{2q+1}) \ge q$.
   Hence both $\{t \in F : \mathrm{eval}_M(t) = m \land \mathrm{eval}_N(t) = n_1\}$ and $\{t \in F : \mathrm{eval}_M(t) = m \land \mathrm{eval}_N(t) = n_2\}$ are infinite. $\square$

## Formalized Theorems (`finite_pointed_magma_splitting_mo488758.lean`)

- `FinitePointedMagmaSplitting.mo488758_finite_pointed_magma_splitting`: Full positive resolution of MathOverflow #488758, additionally proving the witnessing finite pointed magma $N$ is monogenic (`∀ x, ∃ t, eval N t = x`).
- `FinitePointedMagmaSplitting.mse5127941_no_nontrivial_isolated_element`: Direct corollary negatively resolving Mathematics Stack Exchange #5127941.

## Reproducibility

```bash
elan run leanprover/lean4:v4.33.1 lean finite_pointed_magma_splitting_mo488758.lean
```
