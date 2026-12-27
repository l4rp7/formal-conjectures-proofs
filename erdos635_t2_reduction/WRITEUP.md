# Erdős Problem #635 ($t = 2$): Exact Lower Bound, Independent-Set Hall Reduction, and Single-Odd Clique-Cover Framework

**Author:** Shlok Bendkule (GitHub: `l4rp7`, ORCID: `0009-0004-8376-4387`)  
**Date:** December 2026  
**Status:** Staged locally (pending manual review & push approval)  
**Formal Verification:** Pure Lean 4 Core (`v4.33.1`), 9 kernel-verified theorems, 0 warnings, 0 `sorry`/`admit`/`native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Problem Statement & Current Open Status

For $N \ge 1$, let $G_2(N)$ be the graph on $\{1, \dots, N\}$ in which $a < b$ are adjacent iff $b - a \ge 2$ and $(b - a) \mid b$ (equivalently $(b - a) \mid a$). Erdős Problem #635 ($t=2$) asks for the maximum independence number $M_2(N) = lpha(G_2(N))$.

The conjectured exact formula (open uniformly; previously verified for $N \le 256$; Dec 5, 2026 submission `erdosproblemaday.com/submission/5tr6m7` proves only the asymptotic upper bound $\lceil N/2 ceil + C N (\log N)^{2e} \exp(-\sqrt{\log N}/\sqrt{3})$) is:
$$M_2(N) = \left\lceil rac{N}{2} ightceil + \left\lceil rac{\lfloor \log_2 N floor}{2} ightceil.$$

## 2. Unconditional Kernel-Verified Theorems (Lean 4 `v4.33.1`)

We prove the following 9 theorems unconditionally for all $N \ge 1$ in `Erdos635_t2_Reduction.lean`:

1. **Exact Universal Lower Bound (`erdos635_lower_bound`)**: The explicit set
   $$A(N) = \{x \in \{1, \dots, N\} : x 	ext{ odd}\} \cup \{2^{2j+1} \le N : j \in \mathbb{N}\}$$
   is $G_2$-valid and has exact cardinality $\lceil N/2 ceil + \lceil \lfloor \log_2 N floor / 2 ceil$.
2. **Exact Power-of-Two Upper Bound (`erdos635_pow2_bound`)**: Partitioning $\{1, \dots, N\} = P(N) \sqcup R(N)$ where $P(N) = \{2^j \le N\}$, every valid $A \subseteq \{1, \dots, N\}$ satisfies $|A \cap P(N)| \le 1 + \lceil \lfloor \log_2 N floor / 2 ceil$.
3. **Exact Independent-Set Hall Reduction (`erdos635_hall_reduction`, `erdos635_of_hall_condition`)**: Letting $R_{	ext{odd}}(N) = \{x \in R(N) : x 	ext{ odd}\}$ and $R_{	ext{even}}(N) = \{x \in R(N) : x 	ext{ even}\}$, every valid $A$ satisfies
   $$|A| + |N_{	ext{odd}}(A \cap R_{	ext{even}}(N))| \le \left\lceil rac{N}{2} ightceil + \left\lceil rac{\lfloor \log_2 N floor}{2} ightceil + |A \cap R_{	ext{even}}(N)|.$$
   Hence the conjectured formula holds at $N$ **if and only if** every $G_2$-independent set $E \subseteq R_{	ext{even}}(N)$ satisfies $|E| \le |N_{	ext{odd}}(E)|$.
4. **Single-Odd Clique-Cover Theorem (`erdos635_single_odd_clique_cover`)**: Any map $\phi : R(N) 	o R_{	ext{odd}}(N)$ whose fibers are $G_2$-cliques certifies $M_2(N) = \lceil N/2 ceil + \lceil \lfloor \log_2 N floor / 2 ceil$.
5. **Universal Algebraic Clique Families & Boundary-Disjointness (`clique_pair_2m`, `clique_triple_3m_4m_6m`, `clique_quad_6k_8k_9k_12k`, `boundary_disjoint_a_ge_3`)**:
   - $\{m, 2m\}$, $\{3m, 4m, 6m\}$, and $\{6k, 8k, 9k, 12k\}$ are universal $G_2$-cliques containing at most one odd vertex.
   - For every $x = 2^a m$ ($a \ge 3, m \ge 3$ odd) near the upper boundary ($x \le N < (2^a + 1)m$), its downward odd neighbor $y = (2^a - 1)m$ satisfies $2y > N$, $rac{4}{3}y > N$, and is pairwise disjoint across all $a < b$.

## 3. Computational Extension & Remaining Open Frontier

- **HiGHS Exact MILP Verification**: Verified $lpha(G_2(N)[R]) = |R_{	ext{odd}}(N)|$ (hence exact $M_2(N)$) at $N \in \{20, 40, 60, 100, 150, 200, 260, 300, 350, 400, 500, 600, 800, 1000\}$ (nearly 4× past the published $N \le 256$), and verified exact single-odd clique covers $ar{\chi}(G_2(N)[R]) = |R_{	ext{odd}}(N)|$ up to $N = 300$ (with bounded clique size $\le 3$ up to $N = 200$, and proved purely downward covers fail at $N = 150$).
- **Open Frontier**: Constructing a uniform proof of $|E| \le |N_{	ext{odd}}(E)|$ (or a uniform bidirectional single-odd clique cover) for all $N \ge 1$ remains open.
