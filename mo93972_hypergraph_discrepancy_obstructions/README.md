# MathOverflow #93972: Universal Minority-Degree Obstruction & Exact Disproofs

- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)
- **Target Problem:** Andrew D. King, [MathOverflow #93972](https://mathoverflow.net/questions/93972/a-maximum-discrepancy-hypergraph-2-colouring-problem) (*A maximum discrepancy hypergraph 2-colouring problem*, Apr 13, 2012; 0 answers; tracked as OPEN at [lefttosolve.com/p/mo-93972](https://lefttosolve.com/p/mo-93972), 47 pts, difficulty 72/100).
- **Dual Formulation Credit:** Nathann Cohen (MO #93972 comments, Apr 2012) observed that the hypergraph 2-coloring problem dualizes to coloring the edges of a $(2k+1)$-regular multigraph partitioned into $\ell$ matchings of size $2k$ so that each matching is $(k,k)$-balanced and every vertex has at most $t$ incident edges of its minority color.

## Main Kernel-Verified Theorems (Pure Lean 4 v4.33.1)

1. **`MO93972.universal_minority_degree_obstruction`** — For any simple $(2k+1)$-regular graph on $r$ vertices partitioned into $\ell$ matchings of size $2k$ and any threshold $t$ with $2t < 2k+1$, any valid balanced $(k,k)$-coloring induces a vertex bipartition $R \sqcup B$ satisfying:
   - Balance bounds: $(2k+1-t)|R| \le 2k\ell$ and $(2k+1-t)|B| \le 2k\ell$,
   - Cut upper bound: $e(R, B) \le t \cdot r$,
   - Density bounds: $2k\ell \le |R|(|R|-1) + 2t|B|$ and $2k\ell \le |B|(|B|-1) + 2t|R|$.
2. **`MO93972.mo93972_stronger_disproof`** — Disproves Andrew D. King's stronger sub-question explicitly posed in MO #93972 ($k=4, |V_j|=8, |S_i|\le 9$, *"at most two in A or at most two in B"*, i.e., $t=2$) via the explicit 16-vertex, 9-regular simple graph $G_1 = K_{16} \setminus (K_7 \sqcup K_{3,3,3}) = K_{7,9} \cup 3K_3$ partitioned into 9 perfect matchings of size 8. Any valid coloring forces $|R| \in \{6,7,8,9,10\}$; $|R| \in \{6,10\}$ violates the density bound ($72 \le 70$), while $|R| \in \{7,8,9\}$ has minimum cut $33 > 32 = 2 \cdot 16$.
3. **`MO93972.mo93972_parametric_k1_disproof`** & **`MO93972.mo93972_parametric_k2_disproof`** — Disprove King's parametric family $P(k)$ (block size $2k$, $|S_i| \le 2k+1$, threshold $\le k-1$) at $k=1$ ($K_4$, 3 matchings of size 2) and $k=2$ ($G_2 = K_8 \setminus (K_3 \sqcup C_5)$, 5 matchings of size 4).

## Honest Scope Note

The main MO #93972 question ($k=4$, threshold $t=3$) remains **OPEN**. The cut/density obstruction crosses from UNSAT to non-obstructing between $k=2$ and $k=3$ (1,700+ $k=3,4$ SAT instances tested across expanders, Cayley graphs, multigraphs, and random graphs were 100% SAT, with a $+4.391$ bits/matching first-moment surplus at $k=4$).

## Verification

- **File:** `mo93972_hypergraph_discrepancy_obstructions.lean` (1465 lines, SHA-256 `7e9afdbe89f5148c767affb6819f22c29bb1e7f48ebc48c3c80174e6bd72751c`)
- **Compiler:** `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` (zero Mathlib, zero external dependencies)
- **Result:** Exit `0`, `0` errors, `0` warnings, `0` cheat tokens (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`).
- **Axioms:** `[propext, Classical.choice, Quot.sound]` on all 4 main theorems.
