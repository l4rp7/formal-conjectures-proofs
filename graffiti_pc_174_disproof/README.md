# Disproof of Graffiti.pc Conjecture 174 (Written on the Wall II #174)

**Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)  
**Date:** December 30, 2026  
**Target Conjecture:** Graffiti.pc Conjecture 174 (Aug 8, 2005) / Written on the Wall II #174 / DeLaViña & Waller, *Spanning Trees with Many Leaves and Average Distance*, Electron. J. Combin. **15** (2008), #R33, Conjecture 3.  
**Primary Sources:**
- E. DeLaViña & B. Waller, *Spanning Trees with Many Leaves and Average Distance*, Electron. J. Combin. 15 (2008), #R33 (`https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r33/pdf`)
- D. B. West, *Some Conjectures of Graffiti.pc (2004–07)* (`https://dwest.web.illinois.edu/regs/graffiti.html`)

---

## Statement of Conjecture (Disproved)

> **Conjecture (Graffiti.pc 174 / DeLaViña–Waller Conjecture 3):** For every finite simple connected graph $G$ of order $n \ge 2$,
> $$L(G) + b(G) \ge n + \mu(G) - 1,$$
> where $L(G)$ is the maximum number of leaves of a spanning tree of $G$, $b(G)$ is the maximum order of an induced bipartite subgraph of $G$, and $\mu(G) = s(G) = \max_{v \in V(G)} \alpha(G[N(v)])$ is the local independence number.

DeLaViña & Waller (2008, Theorem 5) proved the weaker lower bound $L(G) + b(G) \ge n + \lceil \mu(G)/2 \rceil$ (which already implies Conjecture 174 for $\mu(G) \le 3$) and left Conjecture 174 open.

---

## Main Result: Unbounded Infinite Family of Counterexamples

For every integer $k \ge 2$, define the connected simple graph $G_k$ on $n = 6k + 1$ vertices as follows:
- Vertex $0$ is a central **hub**.
- For each $j \in \{0, \dots, k - 1\}$, **petal $j$** consists of:
  - $3$ independent hub-neighbors $s_{j,0}, s_{j,1}, s_{j,2}$ (all adjacent to the hub $0$), and
  - a triangle $K_3$ on $\{t_{j,0}, t_{j,1}, t_{j,2}\}$ (none adjacent to $0$),
  - with spoke $s_{j,r}$ adjacent to triangle vertex $t_{j,t}$ if and only if $r \ne t$.

### Exact Invariants of $G_k$ ($k \ge 2$)
1. **Order & Connectivity:** $n = |V(G_k)| = 6k + 1 \ge 13$ and $G_k$ is connected (every vertex has distance $\le 2$ from the hub).
2. **Local Independence Number:** The $3k$ spokes $\{s_{j,r}\}$ form an independent set in $N(0)$, so $\mu(G_k) = 3k$.
3. **Spanning-Tree Leaf Number:** For any spanning tree $T$ of $G_k$, the set $S$ of internal (degree $\ge 2$) vertices of $T$ forms a connected dominating set of $G_k$. Since $k \ge 2$ and the hub is a cut-vertex separating the $k$ petals, $0 \in S$; moreover, every petal must contribute at least $2$ vertices to $S$ (a single spoke leaves its opposite triangle vertex undominated; a single triangle vertex is disconnected from $0$). Hence $|S| \ge 2k + 1$, giving
   $$L(G_k) \le (6k + 1) - (2k + 1) = 4k.$$
4. **Bipartite Number:** In any induced bipartite subgraph $(A, B)$ of $G_k$, each petal contributes at most $4$ vertices: at most $2$ vertices of its triangle $K_3$ can lie in $A \cup B$, and if $2$ do (one in $A$, one in $B$), the spoke adjacent to both is excluded from $A \cup B$. Together with at most $1$ vertex for the hub,
   $$b(G_k) \le 4k + 1.$$
5. **Unbounded Deficit:** For every $k \ge 2$,
   $$L(G_k) + b(G_k) \le 8k + 1 = (6k + 1) + 3k - 1 - (k - 1) = n + \mu(G_k) - 1 - (k - 1),$$
   violating Graffiti.pc Conjecture 174 by a deficit of at least $k - 1 \to \infty$ as $k \to \infty$.

At $k = 2$, $G_2$ has $n = 13$ vertices, $m = 24$ edges, $\mu(G_2) = 6$, $\gamma_c(G_2) = 5$, $L(G_2) = 8$, $b(G_2) = 9$, giving $L + b = 17 < 18 = n + \mu - 1$. Deleting one spoke from petal $1$ of $G_2$ yields an even smaller $12$-vertex counterexample ($n = 12, m = 21, \mu = 5, \gamma_c = 5, L = 7, b = 8, L + b = 15 < 16$).

---

## Verification & Reproducibility

- **Lean File:** `GraffitiPC174Disproof.lean` (Pure Lean 4 `v4.33.1`, zero external dependencies)
- **Verification Command:**
  ```bash
  lean GraffitiPC174Disproof.lean
  ```
- **Kernel Receipt:** `axioms_receipt.txt` — Exit code `0`, `0` errors, `0` warnings, `0` `sorry`/`admit`/custom `axiom`/`native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Checksums:** `SHA256SUMS.txt`
- **Prior-Art Audit:** `prior_art_audit_log.md`
