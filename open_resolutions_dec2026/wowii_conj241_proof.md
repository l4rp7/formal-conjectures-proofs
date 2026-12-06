# A Complete Proof of Written on the Wall II Conjecture 241 and a General Closed-Neighborhood Component Lower Bound for Total Domination

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Date:** December 5, 2026  
**Target Problem:** *Written on the Wall II* (Graffiti.pc), Conjecture 241 (Prof. Ermelinda DeLaViña)  
**Announcement Date:** February 23, 2007 (open for 19 years, 9 months as of December 5, 2026)  
**Status:** **PROVED** (via a strictly stronger theorem holding for all isolate-free simple graphs and arbitrary vertex subsets)

## 1. Exact Statement and Official Definitions

From Prof. Ermelinda DeLaViña's *Written on the Wall II* live database (`conjectures.json`, entry ID 241, status `open`, announced Feb. 23, 2007):

> **Conjecture 241 (Verbatim):** *"If $G$ is a tree, then $\gamma_t(G) \ge \lfloor \text{number of components}(G[N[S]]) + \text{dist}_{\text{avg}}(C) \rfloor$, where $G[N[S]]$ is the subgraph induced by the closed neighborhood of the set of vertices of degree two and $C$ is the set of center vertices."*

The official *Written on the Wall II* definitions (`definitions.json`, IDs 94, 54, 61, 64) are:

- **Total domination number $\gamma_t(G)$ (def. 94):** A subset $D_t \subseteq V(G)$ is a *total dominating set* of $G$ if every vertex $v \in V(G)$ is adjacent to at least one vertex in $D_t$. The *total domination number* $\gamma_t(G)$ is the minimum cardinality of a total dominating set of $G$. (Total domination requires $G$ to have no isolated vertices; for a tree $T$, this is equivalent to $|V(T)| \ge 2$.)
- **Closed neighborhood $N[S]$ (def. 54):** For $S \subseteq V(G)$, $N[S] = N(S) \cup S$, where $N(S) = \{v \in V(G) : \exists s \in S,\, vs \in E(G)\}$.
- **Center $C$ (def. 64):** A *center vertex* is a vertex of minimum eccentricity $\operatorname{ecc}(v) = \max_{u \in V(G)} \operatorname{dist}_G(v, u)$; $C$ is the set of all center vertices.
- **Average distance between center vertices $\operatorname{dist}_{\text{avg}}(C)$ (def. 61):** The average of all nonzero distances $\operatorname{dist}_G(u, v)$ with $u, v \in C$ (and $0$ when $|C| = 1$, where no nonzero pair exists).

We write $c(H)$ for the number of connected components of a graph $H$ (with $c(\emptyset) = 0$).

## 2. Main Results and Complete Proof

We first establish a strictly stronger lower bound that holds for **every** finite simple nonempty isolate-free graph $G$ and **every** vertex subset $S \subseteq V(G)$, without requiring $G$ to be a tree or $S$ to be the set of degree-2 vertices.

### Theorem 1 (General Closed-Neighborhood Component Bound)

Let $G = (V, E)$ be any finite simple nonempty graph with no isolated vertices, and let $S \subseteq V(G)$ be any subset of vertices. Let $H = G[N[S]]$ be the subgraph of $G$ induced by the closed neighborhood $N[S]$. Then
$$\gamma_t(G) \ge c(G[N[S]]) + 1.$$

#### Proof

Let $D_t \subseteq V(G)$ be an arbitrary total dominating set of $G$. We show that $|D_t| \ge c(H) + 1$.

**Case 1: $S = \emptyset$.**  
Then $N[S] = \emptyset$, so $c(H) = 0$. Since $G$ is nonempty and isolate-free, $|V(G)| \ge 2$. Every vertex $v \in D_t$ must be adjacent to some vertex $w \in D_t$, and since $G$ is simple (no self-loops), $w \neq v$. Thus $|D_t| \ge 2 > 1 = c(H) + 1$.

**Case 2: $S \neq \emptyset$.**  
Let $k = c(H) \ge 1$, and let $H_1, H_2, \dots, H_k$ be the connected components of $H = G[N[S]]$.

1. **Every component of $H$ contains a vertex of $S$.**  
   Fix $i \in \{1, \dots, k\}$ and choose any vertex $v \in V(H_i) \subseteq N[S]$. If $v \in S$, set $s_i = v$. Otherwise $v \in N(S) \setminus S$, so $v$ is adjacent in $G$ to some vertex $s_i \in S$. Because $s_i \in S \subseteq N[S] = V(H)$ and $vs_i \in E(G)$, the edge $vs_i$ belongs to the induced subgraph $H$, so $s_i$ lies in the same connected component $H_i$ as $v$. Thus every $H_i$ contains at least one vertex $s_i \in S$.
2. **The entire open neighborhood of $s_i$ lies inside $H_i$.**  
   For every $x \in N_G(s_i)$, we have $x \in N(S) \subseteq N[S] = V(H)$ and $s_i x \in E(G)$. Because $H$ is an induced subgraph of $G$, $s_i x \in E(H)$, so $x$ lies in the same connected component $H_i$ as $s_i$. Hence $N_G(s_i) \subseteq V(H_i)$.
3. **Every component of $H$ contains at least one vertex of $D_t$.**  
   Since $D_t$ is a total dominating set of $G$, the vertex $s_i$ has at least one neighbor $u_i \in D_t$. By Step 2, $u_i \in N_G(s_i) \subseteq V(H_i)$, so $|D_t \cap V(H_i)| \ge 1$ for every $i = 1, \dots, k$.
4. **Strict improvement by $+1$ via total domination.**  
   Because $V(H_1), \dots, V(H_k)$ are pairwise disjoint subsets of $V(H) \subseteq V(G)$,
   $$|D_t| = |D_t \setminus V(H)| + \sum_{i=1}^k |D_t \cap V(H_i)| \ge 0 + k = k.$$
   Suppose for contradiction that $|D_t| = k$. Then we must have $D_t \setminus V(H) = \emptyset$ and $|D_t \cap V(H_i)| = 1$ for every $i = 1, \dots, k$. Write $D_t \cap V(H_i) = \{u_i\}$ for each $i$. Since $D_t$ is a total dominating set, the vertex $u_1 \in D_t$ must be adjacent in $G$ to some vertex $w \in D_t$. Because $G$ is simple, $w \neq u_1$. Because $D_t = \{u_1, \dots, u_k\}$, we must have $w = u_j$ for some $j \in \{2, \dots, k\}$. However, both $u_1 \in V(H_1) \subseteq V(H)$ and $u_j \in V(H_j) \subseteq V(H)$ belong to $V(H)$, and $u_1 u_j \in E(G)$. Since $H = G[N[S]]$ is an **induced** subgraph of $G$, it follows that $u_1 u_j \in E(H)$. This implies $u_1$ and $u_j$ lie in the same connected component of $H$, contradicting $j \neq 1$.

Therefore $|D_t| \ge k + 1 = c(G[N[S]]) + 1$. Taking $D_t$ to be a minimum total dominating set gives $\gamma_t(G) \ge c(G[N[S]]) + 1$. $\blacksquare$

### Lemma 1 (Jordan's Tree Center Theorem, Self-Contained)

For any finite tree $T$ of order $n \ge 1$, its center $C(T)$ consists either of a single vertex or of two adjacent vertices. Consequently, $\operatorname{dist}_{\text{avg}}(C(T)) \in \{0, 1\}$.

#### Proof

We proceed by strong induction on $n = |V(T)|$.

- If $n = 1$, then $C(T) = V(T)$ has size $1$.
- If $n = 2$, then $T \cong K_2$ and both vertices have eccentricity $1$, so $C(T) = V(T)$ consists of two adjacent vertices.
- If $n \ge 3$, let $L$ be the set of leaves (degree-$1$ vertices) of $T$, and let $T' = T - L$. Since $n \ge 3$, no two leaves are adjacent, so $T'$ is a nonempty tree with $|V(T')| < n$. For every vertex $u \in V(T')$, every longest path in $T$ starting at $u$ must end at a leaf in $L$ (otherwise it could be extended), and removing its endpoint leaf shortens the path by exactly $1$. Hence $\operatorname{ecc}_{T'}(u) = \operatorname{ecc}_T(u) - 1$ for all $u \in V(T')$. Meanwhile, for any leaf $\ell \in L$ with unique neighbor $s \in V(T')$, every shortest path from $\ell$ to any vertex $w \neq \ell$ begins with the edge $\ell s$, so $\operatorname{ecc}_T(\ell) = \operatorname{ecc}_T(s) + 1 > \operatorname{ecc}_T(s)$; thus no leaf belongs to $C(T)$. It follows that $C(T) = C(T')$. By the induction hypothesis, $C(T')$ is either a single vertex or two adjacent vertices in $T'$ (hence also in $T$).

Therefore, if $|C(T)| = 1$, there are no distinct pairs in $C(T)$ so $\operatorname{dist}_{\text{avg}}(C(T)) = 0$; if $|C(T)| = 2$, the unique pair of distinct vertices in $C(T)$ is adjacent and has distance $1$, so $\operatorname{dist}_{\text{avg}}(C(T)) = 1$. $\blacksquare$

### Corollary 1 (Resolution of Written on the Wall II Conjecture 241)

Let $T$ be any finite tree on $n \ge 2$ vertices, let $S = \{v \in V(T) : \deg_T(v) = 2\}$, and let $C$ be the center of $T$. Then
$$\gamma_t(T) \ge \left\lfloor c(T[N[S]]) + \operatorname{dist}_{\text{avg}}(C) \right\rfloor.$$

#### Proof

Since $T$ is a tree on $n \ge 2$ vertices, $T$ is finite, simple, nonempty, and isolate-free. By Theorem 1,
$$\gamma_t(T) \ge c(T[N[S]]) + 1.$$
By Lemma 1, $\operatorname{dist}_{\text{avg}}(C) \in \{0, 1\}$, so $c(T[N[S]]) + \operatorname{dist}_{\text{avg}}(C)$ is an integer at most $c(T[N[S]]) + 1$. Therefore,
$$\gamma_t(T) \ge c(T[N[S]]) + 1 \ge c(T[N[S]]) + \operatorname{dist}_{\text{avg}}(C) = \left\lfloor c(T[N[S]]) + \operatorname{dist}_{\text{avg}}(C) \right\rfloor. \qquad \blacksquare$$

### Proposition 1 (Infinite Sharpness Family)

Both Theorem 1 and Conjecture 241 are sharp for infinitely many trees. Specifically, for every integer $r \ge 1$, let $T_r$ be the double star $D(1, r)$ on $n = r + 3$ vertices obtained from an edge $uv$ by attaching $1$ leaf to $u$ and $r$ leaves to $v$ (so $T_1 \cong P_4$). Then:

- $\deg(u) = 2$, $\deg(v) = r + 1$, and all other vertices are leaves.
- $S = \{u\}$ (for $r \ge 2$) or $S = \{u, v\}$ (for $r = 1$). In either case, $T_r[N[S]]$ is connected, so $c(T_r[N[S]]) = 1$.
- $\operatorname{ecc}(u) = \operatorname{ecc}(v) = 2$ and every leaf has eccentricity $3$, so $C = \{u, v\}$ and $\operatorname{dist}_{\text{avg}}(C) = 1$.
- $\{u, v\}$ is a minimum total dominating set, so $\gamma_t(T_r) = 2 = 1 + 1 = \lfloor c(T_r[N[S]]) + \operatorname{dist}_{\text{avg}}(C) \rfloor$.

## 3. Exhaustive Dual-Implementation Computational Audit

The accompanying verification script [`verify_wowii_conj241.py`](verify_wowii_conj241.py) independently verifies both Conjecture 241 and Theorem 1 across **22,287 graphs** with **zero violations** and **100% agreement** between two completely independent implementations of every graph invariant:

- **Implementation A:** Linear-time Tree DP for $\gamma_t(T)$, BFS for eccentricities/center, iterative DFS for $c(G[N[S]])$.
- **Implementation B:** Exact bitmask branch-and-bound for $\gamma_t(G)$, Floyd–Warshall all-pairs shortest paths for center/$\operatorname{dist}_{\text{avg}}(C)$, Union–Find (DSU) for $c(G[N[S]])$.

Summary of verified datasets:

1. **All 2,287 non-isomorphic free trees** of order $2 \le n \le 13$ (exact OEIS A000055 counts: $1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301$): 100% pass, Implementation A == Implementation B on every invariant; 10 trees achieve exact equality for Conjecture 241 (matching $D(1, r)$ for $1 \le r \le 10$).
2. **15,000 random Prüfer trees** of order $14 \le n \le 50$: 100% pass.
3. **5,000 general isolate-free connected graphs** of order $4 \le n \le 14$ with arbitrary subsets $S \subseteq V(G)$: 100% pass for Theorem 1 ($\gamma_t(G) \ge c(G[N[S]]) + 1$).
