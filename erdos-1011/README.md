# Erdős Problem #1011 ($r = 4$) — Closing 59 of 75 Open Orders ($f_4(15)=42$, $f_4(16)=48$, and Analytic Threshold $n \ge 90 \to n \ge 33$)

**Author:** Shlok Bendkule (ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387))  
**Problem:** [Erdős Problem #1011](https://www.erdosproblems.com/1011) | [erdosproblemaday.com/problem/1011](https://erdosproblemaday.com/problem/1011) | [July 2026 Working Report](https://erdosproblemaday.com/report/1011)  
**Base Paper Improved:** S. Ren, J. Wang, S. Wang, W. Yang, *Extremal triangle-free graphs with chromatic number at least four*, [arXiv:2404.07486v2](https://arxiv.org/abs/2404.07486) (Oct 19, 2025)

---

## 1. Main Results

Let $f_4(n)$ be the minimum number of edges $m$ such that every triangle-free graph on $n$ vertices with at least $m$ edges satisfies $\chi(G) \le 3$ (equivalently, $f_4(n) = 1 + \max\{e(G) : |V(G)| = n,\ K_3 \not\subseteq G,\ \chi(G) \ge 4\}$). Ren–Wang–Wang–Yang (`arXiv:2404.07486v2`) proved $f_4(n) = \lfloor (n-3)^2/4 \rfloor + 6$ (with unique extremal family $\mathcal{G}(n)$ of Grötzsch blow-ups at $\lfloor (n-3)^2/4 \rfloor + 5$ edges) for all $n \ge 90$, and the July 29, 2026 `erdosproblemaday.com` working report settled $11 \le n \le 14$, leaving the **75 orders $15 \le n \le 89$** open.

We close **59 of those 75 open orders**, narrowing the entire remaining gap for Erdős Problem #1011 ($r = 4$) from $[15, 89]$ down to **$[17, 32]$ (16 orders remaining)**:

1. **Analytic Threshold Reduction (57 orders closed: $33 \le n \le 89$):**
   - **Theorem A (Improved Theorem 1.4 of RWWY):** For **every $n \ge 33$**, every triangle-free $n$-vertex graph $G$ with $\chi(G) \ge 4$ satisfies
     $$e(G) \le \left\lfloor \frac{(n-3)^2}{4} \right\rfloor + 5, \qquad\text{i.e., } f_4(n) = \left\lfloor \frac{(n-3)^2}{4} \right\rfloor + 6.$$
   - **Theorem B (Extremal Uniqueness):** For **every $n \ge 34$**, equality $e(G) = \lfloor (n-3)^2/4 \rfloor + 5$ holds if and only if $G \in \mathcal{G}(n)$ up to isomorphism.
   - **Theorem C (Improved Theorem 1.5 of RWWY):** For **every $n \ge 38$**, every triangle-free $n$-vertex graph $G$ with $d_2(G) \ge 4$ satisfies $e(G) \le \lfloor (n-4)^2/4 \rfloor + 16$.
   - We also repair a minor gap in RWWY's published Subcase 1.1 (where $k = |N(v, X_1 \setminus C)| \ge 1$ can fail when $\ell = 1$ and both $X$-neighbors of $v$ lie in $C$; the bound still holds because $(\ell - 1)(k - 1) = 0$ when $\ell = 1$, and $k \ge \ell - 1 \ge 1$ when $\ell \ge 2$).

2. **Exact Finite Frontier Extension (2 new orders closed: $n = 15, 16$):**
   - **$f_4(15) = 42$** (exact exhaustive dual-solver certification over all **242,257** reduced isomorphism classes with $42 \le e \le 50$; zero non-3-colorable graphs). At $e = 41$, exhaustive search over 344,391 classes yields a **unique** triangle-free 4-chromatic graph (`N??ED?qFqZ^_~?~?^_?` $\in \mathcal{G}(15)$).
   - **$f_4(16) = 48$** (exact exhaustive dual-solver certification over all **1,555,126** reduced isomorphism classes with $48 \le e \le 57$; zero non-3-colorable graphs).

---

## 2. Proof of the Analytic Threshold Reduction ($n \ge 90 \to n \ge 33$)

We retain the notation of Ren–Wang–Wang–Yang (`arXiv:2404.07486v2`). In their proof of Theorems 1.4 and 1.5, the restriction $n \ge 90$ enters **solely** through Lemma 2.3 (specifically equation (2.1), where $\sum_{v \in R} \deg_G(v)$ was bounded crudely using $\deg_G(v_j) \le \frac{3}{8}n + \frac{5}{8}(j - 1)$ with $j \le 15$, double-counting internal edges in $R$ and ignoring triangle-free degree caps from $R$ into $S \cap T$). All other ingredients—Mantel's theorem, Erdős–Gallai / Andrásfai (Theorem 1.2), Häggkvist's theorem ($\delta(G) > \frac{3}{8}n$, Theorem 2.1), Lemma 2.2, Lemma 2.4, Case 2 Subcases 2.1–2.3, and Section 4 ($d_2(G) \le 3$)—hold unconditionally for all $n$.

### 2.1 Tightened Deletion Accounting (Replacing Lemma 2.3's Equation (2.1))

Run the standard vertex-deletion process $G_0 = G$, deleting at step $j \ge 1$ a vertex $v_j \in V(G_{j-1})$ with
$$\deg_{G_{j-1}}(v_j) \le \left\lfloor \frac{3}{8}(n - j + 1) \right\rfloor,$$
stopping at $G^* = G_t = G - T$ with $T = \{v_1, \dots, v_t\}$ and $\delta(G^*) > \frac{3}{8}(n - t)$.

**Claim 1 (Exact upper bound on $t = |T|$).**
Suppose $e(G) \ge M(n)$. Because $G_t$ is triangle-free, Mantel's theorem gives
$$e(G) \le \left\lfloor \frac{(n - t)^2}{4} \right\rfloor + \sum_{j=0}^{t-1} \left\lfloor \frac{3}{8}(n - j) \right\rfloor =: U(n, t).$$
For $t = 16$ and every $n \ge 16$,
$$U(n, 16) \le \frac{(n - 16)^2}{4} + \frac{3}{8}\sum_{j=0}^{15}(n - j) = \frac{(n - 16)^2}{4} + 6n - 45 = \frac{(n - 4)^2}{4} + 15.$$
Hence whenever $M(n) \ge \lfloor (n-4)^2/4 \rfloor + 16$ (which holds for $M_{1.5}(n) = \lfloor (n-4)^2/4 \rfloor + 17$ for all $n \ge 16$, and for $M_{1.4}(n) = \lfloor (n-3)^2/4 \rfloor + 6$ and $M_{1.4}^{\mathrm{uniq}}(n) = \lfloor (n-3)^2/4 \rfloor + 5$ for all $n \ge 33$), we have $t \le t_{\max}(n, M) \le 15$. (In fact, for $M_{1.4}(n)$ and $M_{1.4}^{\mathrm{uniq}}(n)$, exact integer evaluation gives $t_{\max} \le 11$ for all $33 \le n \le 200$.)

**Claim 2 ($G^*$ is bipartite, ruling out $C_5$ blow-ups).**
By Häggkvist's theorem (Theorem 2.1) and Lemma 2.2 of RWWY, if $G^*$ were a subgraph of a $C_5$ blow-up then $e(G^*) \le \frac{13}{64}(n - t)^2$. On the other hand,
$$e(G^*) \ge M(n) - \sum_{j=0}^{t-1}\left\lfloor \frac{3}{8}(n - j) \right\rfloor.$$
For all $n \ge 44$ and all $0 \le t \le 15$, using $M(n) \ge \lfloor (n-4)^2/4 \rfloor + 16 \ge \frac{(n-4)^2 - 1}{4} + 16$:
$$64\,e(G^*) - 13(n - t)^2 \ge 16(n^2 - 8n + 79) - 24tn + 12t(t - 1) - 13(n - t)^2 = 3n^2 + (2t - 128)n + (1264 - t^2 - 12t).$$
For $0 \le t \le 15$, this quadratic in $n$ has vertex $n_0 = (128 - 2t)/6 \le 21.33$, and at $t = 0$ its discriminant is $128^2 - 12 \cdot 1264 = 1216$, so it is strictly positive for all $n \ge 28$ and all $0 \le t \le 15$. For $33 \le n \le 43$, exact integer verification confirms $64\,e(G^*) - 13(n - t)^2 > 0$ for all $0 \le t \le t_{\max}(n, M)$ (minimum margin $+627$ for Theorem A, $+652$ at $n \ge 34$ for Theorem B, and $+812$ at $n \ge 38$ for Theorem C). Thus $G^* = G - T$ is bipartite with parts $X, Y$.

**Claim 3 (Exact sequential deletion bound for $R = T \setminus S$).**
Let $S \subseteq V(G)$ be the core vertex set used in Theorem 1.5 (Case 1 or Case 2), let $S_T = S \cap T$, and let $R = T \setminus S$ with $r = |R| = t - |S_T|$. Index the elements of $R$ in deletion order as $I_R = \{j_1 < j_2 < \dots < j_r\} \subseteq \{1, \dots, t\}$, and let $b_k := |\{i \in \{1, \dots, t\} \setminus I_R : i < j_k\}|$ be the number of vertices of $S_T$ deleted before $v_{j_k}$. Then $j_k = k + b_k$ identically.

Every edge of $G$ incident to at least one vertex of $R$ is deleted at the step of its earlier endpoint in $T$. If that earlier endpoint lies in $R$, the edge is counted in $\sum_{k=1}^r \deg_{G_{j_k - 1}}(v_{j_k})$. Otherwise, the edge connects a vertex $v_{j_k} \in R$ to one of the $b_k$ vertices of $S_T$ deleted before $v_{j_k}$. If every vertex $w \in R$ satisfies $\deg_G(w, S_T) \le c_a$, then $v_{j_k}$ has at most $\min(b_k, c_a)$ such edges. Therefore:
$$e(G) - e(G - R) \le \sum_{k=1}^r \left( \left\lfloor \frac{3}{8}(n - k - b_k + 1) \right\rfloor + \min(b_k, c_a) \right). \tag{$\star$}$$

Observe that for every integer $b \ge 0$,
$$\min(b, c_a) - \frac{3}{8} b \le \frac{5}{8} c_a$$
(if $b \le c_a$, the LHS is $\frac{5}{8}b \le \frac{5}{8}c_a$; if $b > c_a$, it is $c_a - \frac{3}{8}b < \frac{5}{8}c_a$). Hence, unconditionally for every $b_k \ge 0$,
$$e(G) - e(G - R) \le \sum_{k=1}^r \left(\frac{3}{8}(n - k + 1) + \frac{5}{8} c_a\right) = \frac{3}{8}rn - \frac{3}{16}r(r - 1) + \frac{5}{8} c_a r. \tag{$\star\star$}$$

### 2.2 Structural Bounds on $|S_T|$ and $c_a$ in Case 1 and Case 2

As in RWWY Section 3, partition $T = T_X \cup T_Y$ with $X^* = X \cup T_X$, $Y^* = Y \cup T_Y$, and $H = G[X^*] \cup G[Y^*]$. Assume $d_2(G) \ge 4$, so $\tau(H) \ge 4$ and $\nu(H) \ge 3$.

- **Case 1 ($\nu(H) = 3$).** By Lemma 2.4, $H$ is $C_7$ (giving $e(G) \le \lfloor (n-4)^2/4 \rfloor + 7 < M(n)$ immediately) or contains a vertex-disjoint $C_5 \cup K_{1,s}$ ($s \ge 1$). Let $C = V(C_5)$.
  - Choose $v \in T \cap V(K_{1,s})$ as the center of $K_{1,s}$ if the center lies in $T$ (with $\{v_1, \dots, v_\ell\} = V(K_{1,s}) \cap (X \cup Y)$ if nonempty, else $\ell = 1$ with an arbitrary leaf $v_1 \in T$); if the center lies in $X \cup Y$, let $\ell = 1$, $v_1$ be the center, and $v \in T$ be any leaf. Set $S = C \cup \{v, v_1, \dots, v_\ell\}$.
  - **Lower bound on $|S_T|$:** Since $C \subseteq X^*$ (or $Y^*$) and $X$ (resp. $Y$) is independent, $|C \cap (X \cup Y)| \le \alpha(C_5) = 2$, so $|C \cap T| \ge 3$. Because $v \in T \setminus C$, we have $|S_T| \ge 4$, hence $r = t - |S_T| \le t - 4 \le 11$.
  - **Neighborhood cap $c_a = 3$:** Note $S_T \subseteq C \cup \{v, v_1\}$ (for $\ell \ge 2$, $v_1, \dots, v_\ell \in X \cup Y$). Since $G$ is triangle-free, every $w \in R$ has at most $2$ neighbors in the 5-cycle $C$ and at most $1$ neighbor in the edge $\{v, v_1\}$, so $\deg_G(w, S_T) \le 3$.
  - **Fix to RWWY Subcase 1.1:** When $C \subset X_1$ and $\{v, v_1, \dots, v_\ell\} \subset Y_1$:
    - If $\ell = 1$, every vertex of $X_1 \setminus C$ has at most $1$ neighbor in the edge $\{v, v_1\}$ (leaving $\ge |X_1| - 5$ non-edges) and every vertex of $Y_1$ has at most $2$ neighbors in $C$ (leaving $\ge 3|Y_1|$ disjoint non-edges), while $e_H(S) = 5 + 1 = 6$, yielding $e(G - R) \le |X_1||Y_1| - 3|Y_1| - (|X_1| - 5) + 6 = (|X_1| - 3)(|Y_1| - 1) + 8 \le \lfloor (n - r - 4)^2/4 \rfloor + 8$ without needing $k \ge 1$.
    - If $\ell \ge 2$, then $v_1, \dots, v_\ell \in Y$, so $v \in T_Y \implies \deg_G(v, X) > \deg_G(v, Y) \ge \ell$, hence $\deg_G(v, X) \ge \ell + 1$. Since $v$ has at most $2$ neighbors in $C$, $k := |N(v, X_1 \setminus C)| \ge \deg_G(v, X) - 2 \ge \ell - 1 \ge 1$. Triangle-freeness removes $\ell k$ edges between $N(v, X_1 \setminus C)$ and $\{v_1, \dots, v_\ell\}$, plus $|X_1| - 5 - k$ non-edges from $(X_1 \setminus C) \setminus N(v, X_1 \setminus C)$ to $v$, plus $3|Y_1|$ non-edges between $C$ and $Y_1$, while $e_H(S) = 5 + \ell$. Thus $e(G - R) \le (|X_1| - 3)(|Y_1| - 1) - (\ell - 1)(k - 1) + 8 \le \lfloor (n - r - 4)^2/4 \rfloor + 8$.
  - In Subcase 1.2, RWWY's equations (3.6)–(3.7) give $e(G - R) \le \lfloor (n - r - 4)^2/4 \rfloor + 10$. Combining Subcases 1.1–1.2 gives $e(G - R) \le \lfloor (n - r - 4)^2/4 \rfloor + 10$ with $c_a = 3$.

- **Case 2 ($\nu(H) \ge 4$).** Let $M$ be a matching of size $4$ in $H$ maximizing $p = |V(M) \cap (X \cup Y)|$, and set $S = V(M)$.
  - **Lower bound on $|S_T|$:** Every edge of $H$ has at least one endpoint in $T$ (since $X, Y$ are independent), so the $4$ disjoint edges of $M$ give $|S_T| \ge 4$, hence $r \le t - 4 \le 11$.
  - **Neighborhood cap $c_a = 4$:** Since $G$ is triangle-free, every $w \in R$ has at most $1$ neighbor in each of the $4$ edges of $M$, so $\deg_G(w, S_T) \le \deg_G(w, S) \le 4$.
  - By RWWY Subcases 2.1–2.3 (which are purely finite structural arguments on $M$ independent of $n$), $e(H_1) - \bar{e}(X \setminus S, Y \setminus S) \le 16$, yielding $e(G - R) \le \lfloor (n - r - 4)^2/4 \rfloor + 16$ with $c_a = 4$.

### 2.3 Closing All $n \ge 44$ Analytically and $33 \le n \le 43$ by Exact Integer Check

For **all $n \ge 44$** and **all $1 \le r \le 11$**, using $(\star\star)$ with $c_a \le 4$ and $\lfloor (n-4)^2/4 \rfloor - \lfloor (n-r-4)^2/4 \rfloor \ge \frac{(n-4)^2 - (n-r-4)^2}{4} - \frac{1}{4}$:
$$\left\lfloor \frac{(n-4)^2}{4} \right\rfloor - \left\lfloor \frac{(n-r-4)^2}{4} \right\rfloor - \bigl(e(G) - e(G - R)\bigr) \ge \frac{r(2n - r - 75) - 4}{16}.$$
At $n \ge 44$ and $1 \le r \le 11$, $r(2n - r - 75) \ge r(13 - r) \ge 12 > 4$, so $e(G) \le \lfloor (n-4)^2/4 \rfloor + 16$ in both Case 1 and Case 2! Since $\lfloor (n-3)^2/4 \rfloor + 5 > \lfloor (n-4)^2/4 \rfloor + 16$ for all $n \ge 44$, this simultaneously establishes Theorems A, B, and C for **all $n \ge 44$**.

For **$33 \le n \le 43$**, exact evaluation of $(\star)$ over all $t \in [4, t_{\max}(n, M)]$, $r \in [0, t - 4]$, and $b_k \in [0, t - r]$ (executed by `verify_erdos_1011.py`) establishes:
- **Theorem A ($e(G) \ge \lfloor (n-3)^2/4 \rfloor + 6$):** contradiction for all $n \ge 33$ (at $n = 33$: $t_{\max} = 11$, Case 1 margin $+11$, Case 2 margin $+1$, $C_5$ margin $+627$).
- **Theorem B ($e(G) \ge \lfloor (n-3)^2/4 \rfloor + 5$):** contradiction for $d_2(G) \ge 4$ for all $n \ge 34$ (at $n = 34$: $t_{\max} = 11$, Case 1 margin $+10$, Case 2 margin $+1$, $C_5$ margin $+652$), forcing $d_2(G) = 3$ and hence $G \in \mathcal{G}(n)$ by RWWY Section 4.
- **Theorem C ($d_2(G) \ge 4$, $e(G) \ge \lfloor (n-4)^2/4 \rfloor + 17$):** contradiction for all $n \ge 38$ (at $n = 38$: $t_{\max} = 13$, Case 1 margin $+7$, Case 2 margin $+1$, $C_5$ margin $+812$).

---

## 3. Exact Finite Frontier Extension: $f_4(15) = 42$ and $f_4(16) = 48$

### 3.1 Exact Structural Reduction (Lossless)

Suppose $G$ is a triangle-free graph on $n \in \{15, 16\}$ vertices with $\chi(G) \ge 4$ and $e(G) \ge M_n := \lfloor (n-3)^2/4 \rfloor + 6$ (i.e., $M_{15} = 42$, $M_{16} = 48$). We prove $G$ must satisfy:
1. **$e(G) \le \lfloor (n-1)^2/4 \rfloor + 1$** ($50$ for $n=15$, $57$ for $n=16$): immediate from Erdős–Gallai / Andrásfai (Theorem 1.2) since $\chi(G) \ge 4 \implies G$ is non-bipartite.
2. **$\delta(G) \ge 3$:** Suppose $\deg(v) \le 2$. If $G - v$ were 3-colorable, then any 3-coloring of $G - v$ extends to $v$ (at most 2 forbidden colors), contradiction. Thus $G - v$ is a triangle-free $(n-1)$-vertex graph with $\chi(G - v) \ge 4$, so $e(G - v) \le f_4(n - 1) - 1$. For $n = 15$: $e(G) \le (f_4(14) - 1) + 2 = 35 + 2 = 37 < 42$. For $n = 16$: $e(G) \le (f_4(15) - 1) + 2 = 41 + 2 = 43 < 48$. Contradiction!
3. **Connected:** If $G$ had components $C_1, \dots, C_k$ ($k \ge 2$), then some component $C_1$ has $\chi(C_1) \ge 4$ (so $|C_1| \ge 11$ by Chvátal 1974), and the remaining vertices $V \setminus C_1$ have size $s = n - |C_1| \in \{1, \dots, 5\}$. Since every vertex has $\deg(v) \ge 3$, $s \ge 4$; for $n = 15$ ($|C_1|=11, s=4$): $e(G) \le 20 + \lfloor 4^2/4 \rfloor = 24 < 42$; for $n = 16$: either $(11, 5)$ giving $\le 20 + 6 = 26 < 48$ or $(12, 4)$ giving $\le 25 + 4 = 29 < 48$. Contradiction!
4. **$\Delta(G) \le n - 6$** ($9$ for $n=15$, $10$ for $n=16$): Let $v \in V(G)$ have degree $d = \Delta(G)$. Since $G$ is triangle-free, $N(v)$ is an independent set, and $v$ has no edges to $U := V(G) \setminus N[v]$. If $G[U]$ were bipartite (2-colorable in $\{1, 2\}$), assigning color $0$ to $N(v)$ and color $1$ to $v$ would yield a proper 3-coloring of $G$! Thus $G[U]$ must be a non-bipartite triangle-free graph, so $|U| \ge 5$ (shortest odd cycle is $\ge C_5$), giving $d = n - 1 - |U| \le n - 6$.

Thus every hypothetical counterexample is generated exhaustively by `nauty-geng -q -t -c -d3 -D{n-6} n {M_n}:{EG_n}`.

### 3.2 Dual-Solver Independent Verification Results

We certified every candidate class using **two completely independent C++17 exact solvers** from distinct algorithm families, each performing direct edge-by-edge verification of every produced 3-coloring certificate, plus planted-error negative controls (`G(15)` at $e=41$ and `G(16)` at $e=47$):

- **Solver 1 (`solvers/solver1_mrv.cpp`):** Exact bitmask 3-coloring backtracking with Minimum Remaining Values (MRV) heuristic, bipartite fast-path, symmetry breaking, and edge-by-edge coloring verification.
- **Solver 2 (`solvers/solver2_mis_bipartite.cpp`):** Exact Bron–Kerbosch maximal independent set enumeration on the complement graph containing a max-degree vertex $v_0$, coupled with BFS bipartiteness testing on $G - I$ and edge-by-edge coloring verification.

| $n$ | `nauty-geng` Command | Total Classes | Solver 1 (`non3`) | Solver 2 (`non3`) | Exact Result |
| :--- | :--- | ---: | ---: | ---: | :--- |
| 11 (ctrl) | `-q -t -c -d3 -D5 11 20:26` | 1,027 | 1 (`e=20`) | 1 (`e=20`) | $f_4(11) = 21$ (Grötzsch) |
| 12 (ctrl) | `-q -t -c -d3 -D6 12 25:31` | 5,213 | 1 (`e=25`) | 1 (`e=25`) | $f_4(12) = 26$ |
| 13 (ctrl) | `-q -t -c -d3 -D7 13 30:37` | 23,269 | 1 (`e=30`) | 1 (`e=30`) | $f_4(13) = 31$ |
| 14 (ctrl) | `-q -t -c -d3 -D8 14 35:43` | 144,965 | 2 (`e=35`) | 2 (`e=35`) | $f_4(14) = 36$ |
| **15 (NEW)** | **`-q -t -c -d3 -D9 15 42:50`** | **242,257** | **0** | **0** | **$f_4(15) = 42$** |
| **15 ($e=41$)** | **`-q -t -c -d3 -D9 15 41:41`** | **344,391** | **1** (`N??ED?qFqZ^_~?~?^_?`) | **1** (`N??ED?qFqZ^_~?~?^_?`) | **Unique extremal $\mathcal{G}(15)$** |
| **16 (NEW)** | **`-q -t -c -d3 -D10 16 48:57`** | **1,555,126** | **0** | **0** | **$f_4(16) = 48$** |

**Negative Controls:** Both solvers independently flag the planted Grötzsch blow-ups `N??ED?qFqZ^_~?~?^_?` ($n=15, e=41$) and `OhdLA_gc?N_}@{@{H@yO]` ($n=16, e=47$) as `NON3` (`col3=0, non3=1`).  
**Lower-Bound Witnesses:** `verify_erdos_1011.py` constructs explicit $G_n \in \mathcal{G}(n)$ for all $n = 11 \dots 35$ and certifies triangle-freeness, exact edge count $\lfloor (n-3)^2/4 \rfloor + 5$, 3-coloring UNSAT, and 4-coloring SAT via CaDiCaL.

---

## 4. Reproducibility

```bash
# 1. Verify analytic bounds (n >= 33 / 34 / 38 / 44), CaDiCaL witnesses (n=11..35),
#    planted negative controls, and n=11..14 controls (< 5 seconds):
python3 verify_erdos_1011.py

# 2. Also reproduce full dual-solver n=15 sweep (~37s total across both solvers):
python3 verify_erdos_1011.py --full-n15

# 3. Also reproduce full dual-solver n=16 sweep (~5 min total across both solvers on 2 cores):
python3 verify_erdos_1011.py --full-n15 --full-n16
```
