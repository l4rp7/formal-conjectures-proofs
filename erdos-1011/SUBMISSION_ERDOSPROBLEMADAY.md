# Submission for erdosproblemaday.com/submit — Erdős Problem #1011 ($r = 4$)

**Problem:** Erdős Problem #1011 ($r = 4$: exact threshold $f_4(n)$ for triangle-free graphs with $\chi(G) \ge 4$)  
**Author:** Shlok Bendkule (ORCID: 0009-0004-8376-4387)  
**Repository & Verification Artifacts:** https://github.com/l4rp7/formal-conjectures-proofs/tree/main/erdos-1011

## Summary of New Verified Results

Following Ren–Wang–Wang–Yang (`arXiv:2404.07486v2`, $n \ge 90$) and the July 29, 2026 working report ($11 \le n \le 14$), **75 orders** ($15 \le n \le 89$) remained open for $f_4(n) = \lfloor (n-3)^2/4 \rfloor + 6$. We close **59 of those 75 open orders**, narrowing the remaining gap from $[15, 89]$ down to $[17, 32]$ (only 16 orders remaining):

1. **Analytic Threshold Reduction ($n \ge 90 \to n \ge 33$, closing 57 orders):**
   - $f_4(n) = \lfloor (n-3)^2/4 \rfloor + 6$ for **all $n \ge 33$** (Theorem 1.4 of RWWY improved from $n \ge 90$ to $n \ge 33$).
   - Extremal uniqueness $G \in \mathcal{G}(n)$ at $e(G) = \lfloor (n-3)^2/4 \rfloor + 5$ for **all $n \ge 34$**.
   - Vertex-stability Theorem 1.5 ($d_2(G) \ge 4 \implies e(G) \le \lfloor (n-4)^2/4 \rfloor + 16$) for **all $n \ge 38$**.
   - We also patch a minor gap in RWWY's Subcase 1.1 ($k \ge 1$ fails when $\ell = 1$ and both $X$-neighbors of $v$ lie in $C$; the bound still holds because $(\ell - 1)(k - 1) = 0$ at $\ell = 1$, while $\ell \ge 2 \implies \deg_G(v, X) \ge \ell + 1 \implies k \ge \ell - 1 \ge 1$).

2. **Exact Finite Frontier Extension ($n = 15$ and $n = 16$, closing 2 orders):**
   - **$f_4(15) = 42$** (plus unique extremal graph `N??ED?qFqZ^_~?~?^_?` $\in \mathcal{G}(15)$ at $e = 41$).
   - **$f_4(16) = 48$**.

## Key Proof Ideas

### Analytic Tightening ($n \ge 33$)
In RWWY Lemma 2.3, equation (2.1) crudely summed $\deg_G(v)$ over $v \in R = T \setminus S$ using $j \le 15$, double-counting edges inside $R$ and ignoring triangle-free degree caps from $R$ to $S_T := S \cap T$. Instead, indexing $R$ in deletion order as $j_1 < \dots < j_r$ with $b_k = |\{i \in [t] \setminus I_R : i < j_k\}|$ gives $j_k = k + b_k$ and the exact sequential edge-deletion bound:
$$e(G) - e(G - R) \le \sum_{k=1}^r \left( \left\lfloor \frac{3}{8}(n - k - b_k + 1) \right\rfloor + \min(b_k, c_a) \right),$$
where triangle-freeness and independence of $X, Y$ force $|S_T| \ge 4$ ($r \le t - 4 \le 11$) and neighborhood cap $c_a = 3$ in Case 1 ($C_5 \cup K_{1,\ell}$) and $c_a = 4$ in Case 2 (matching of size $4$). Since $\min(b, c_a) - \frac{3}{8}b \le \frac{5}{8}c_a$ for all $b \ge 0$, every $n \ge 44$ satisfies the closed-form margin $\frac{r(2n - r - 75) - 4}{16} > 0$ (and the $C_5$ blow-up exclusion quadratic $3n^2 + (2t - 128)n + (1264 - t^2 - 12t) > 0$ for all $n \ge 28, 0 \le t \le 15$). Exact integer evaluation over $33 \le n \le 43$ completes the proof down to $n \ge 33$ (uniqueness $n \ge 34$, Theorem 1.5 $n \ge 38$).

### Exhaustive Finite Verification ($n = 15, 16$)
Any triangle-free 4-chromatic graph on $n \in \{15, 16\}$ with $e(G) \ge \lfloor (n-3)^2/4 \rfloor + 6$ must be connected, satisfy $\delta(G) \ge 3$ (by induction from $f_4(n-1)$), $\Delta(G) \le n - 6$ (since $G - N[v]$ must be non-bipartite, hence $\ge 5$ vertices), and $e(G) \le \lfloor (n-1)^2/4 \rfloor + 1$ (Erdős–Gallai). Enumerating all non-isomorphic graphs via `nauty-geng`:
- $n = 15, 42 \le e \le 50$ (`nauty-geng -q -t -c -d3 -D9 15 42:50`): **242,257** classes, **0** non-3-colorable.
- $n = 15, e = 41$: **344,391** classes, **1** non-3-colorable (`N??ED?qFqZ^_~?~?^_?` $\in \mathcal{G}(15)$).
- $n = 16, 48 \le e \le 57$ (`nauty-geng -q -t -c -d3 -D10 16 48:57`): **1,555,126** classes, **0** non-3-colorable.

## Independent Dual Verification & AI Disclosure

- **Dual solvers from distinct algorithm families:** Every graph across $n = 11 \dots 16$ was independently certified 3-colorable (with edge-by-edge certificate checking) by both `solvers/solver1_mrv.cpp` (bitmask MRV backtracking) and `solvers/solver2_mis_bipartite.cpp` (Bron–Kerbosch maximal independent set enumeration on the complement + BFS bipartiteness test on $G - I$), with 100% identical counts on all controls ($n = 11 \dots 14$) and new orders ($n = 15, 16$).
- **Planted negative controls:** Both solvers independently catch planted Grötzsch blow-up witnesses at $(n=15, e=41)$ and $(n=16, e=47)$ as non-3-colorable (`non3=1`).
- **SAT/UNSAT witness certification:** Explicit Grötzsch blow-ups $G_n \in \mathcal{G}(n)$ for all $n = 11 \dots 35$ are verified triangle-free, $\chi(G_n) = 4$ (3-coloring UNSAT, 4-coloring SAT via CaDiCaL) in `verify_erdos_1011.py`.
- **AI Assistance Disclosure:** Proof tightening, case-analysis auditing, C++ solver implementation, and verification scripting were carried out with AI assistance (Gemini), with every analytic inequality and finite graph enumeration independently verified by deterministic exact code.
