# Prescribed Degree Parity Induced Subgraphs: Odd-Graph Reduction, Gallai–Sutner Partition, and Bipartite $\mathbb{F}_2$-Rank Triple Lower Bound

**Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`)  
**Target Open Problem:** Ai–Guo–Gutin–Hao–Yeo Conjecture 4.1 (*Large induced subgraphs with prescribed degree parity*, [arXiv:2509.01428v2](https://arxiv.org/abs/2509.01428), June 10, 2026):
> For every finite simple graph $G$, $f_{oe}(G) \ge f_o(G) / 2$.

## Formalized Results (Pure Lean 4 `v4.33.1`, Zero Mathlib)

All theorems are kernel-verified in `prescribed_degree_parity_bipartite_rank.lean` (2,978 lines, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Exact Odd-Graph Reduction (`conj_4_1_iff_odd_graphs`):**
   $$(\forall G,\; 2 f_{oe}(G) \ge f_o(G)) \iff (\forall H \text{ odd},\; 2 f_{oe}(H) \ge |V(H)|).$$
2. **Exact Tightness on Complete Graphs (`completeGraph_exact_tightness`):**
   For every $m \ge 0$, $K_{2m}$ is odd with $f_o(K_{2m}) = 2m$ and $f_{oe}(K_{2m}) = m$.
3. **Even–$\ell$ Gallai–Sutner Complement Partition (`odd_graph_even_admissible_partition`):**
   For every odd graph $H$ and every parity assignment $\ell : V(H) \to \mathbb{F}_2$, there exists a subset $S \subseteq V(H)$ such that $H[S]$ is all-even and $H[V(H) \setminus S]$ is $\ell$-admissible.
4. **Bipartite One-Sided Completion & $\mathbb{F}_2$-Rank Triple Lower Bound:**
   For every bipartite graph $G = (X, Y; E)$ with $n = |X| + |Y|$, adjacency matrix $M \in \mathbb{F}_2^{X \times Y}$, and $\mathbb{F}_2$-rank $k = \operatorname{rank}_{\mathbb{F}_2}(M)$:
   - **Lemma 4.1 (`bipartite_one_sided_completion`):** For every $T \subseteq Y$ and $Q(T) = \{x \in X : (MT)_x = \ell_X(x)\}$, $h_\ell(G) \ge |Q(T)|$.
   - **Theorem 4(a) (`bipartite_f_oe_ge_half_sides`):** When $\delta(G) \ge 1$, $2 f_{oe}(G) \ge |X|$, $2 f_{oe}(G) \ge |Y|$, and $4 f_{oe}(G) \ge n$ (i.e., $f_{oe}(G) \ge \lceil n/4 \rceil$, improving the best known general bounds $2n/11$ and $n/5$ on all $\delta(G) \ge 1$ bipartite graphs).
   - **Theorem 4(b) (`bipartite_f_oe_ge_rank`, `bipartite_full_rank_proves_conj_4_1`):** Unconditionally (even without $\delta(G) \ge 1$), $f_{oe}(G) \ge k$. In particular, Conjecture 4.1 ($2 f_{oe}(G) \ge f_o(G)$) holds for every bipartite graph with $2k \ge n$ (including all invertible square bipartite graphs and half-graphs).
   - **Theorem 4(c) (`bipartite_f_oe_ge_half_sub_two_rank`):** When $\delta(G) \ge 1$,
     $$f_{oe}(G) + 2k \ge \left\lceil \frac{|X|}{2} \right\rceil + \left\lceil \frac{|Y|}{2} \right\rceil \ge \left\lceil \frac{n}{2} \right\rceil,$$
     establishing $f_{oe}(G) \ge (\tfrac{1}{2} - o(1))n$ for all low-rank bipartite graphs.

## Verification

```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lean prescribed_degree_parity_bipartite_rank.lean
```

See `AXIOMS_RECEIPT.txt`, `PRIOR_ART_AUDIT.md`, and `SHA256SUMS.txt` for full verification receipts.
