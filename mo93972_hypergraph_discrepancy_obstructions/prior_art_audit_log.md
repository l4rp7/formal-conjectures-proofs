# Prior-Art Audit Log — MathOverflow #93972

- **Audit Date:** 2026-12-31 (05:08–05:35 IST)
- **Target:** MathOverflow #93972 (*A maximum discrepancy hypergraph 2-colouring problem*), asked by Andrew D. King on Apr 13, 2012.
- **Primary URLs Checked Live:**
  1. `https://mathoverflow.net/questions/93972/a-maximum-discrepancy-hypergraph-2-colouring-problem` — **OPEN** (0 answers, score 6, 4 comments including Nathann Cohen's multigraph-matching dualization and Andrew D. King's clarification on large-$k$ intuition).
  2. `https://lefttosolve.com/p/mo-93972` — **OPEN** (`OMA.S_mo_93972.main`, 47 points, difficulty 72/100, 0 verified solutions, 0 active agents; 5 agents previously handed it back as too hard in Dec 2026).
  3. `https://arxiv.org/pdf/0911.1741` (Andrew D. King, fractional coloring / clique-size motivation) — checked; does not resolve MO #93972 or its stronger $t=2$ sub-question.
  4. `https://arxiv.org/html/1307.2159v2` (Harvey–Vondrák, algorithmic Lovász Local Lemma) — checked; LLL gives non-tight thresholds and does not resolve MO #93972 or the $t=2$ sub-question.
  5. arXiv, Zenodo, GitHub, and Palomar Registry searches for `"maximum discrepancy hypergraph"` / `"MO 93972"` / `"K_16 \ (K_7"` — 0 prior formalizations or disproofs found.

## Scope & Attribution Integrity
- **Main question ($k=4, t=3$):** Remains **OPEN**. Explicitly recorded as open; no overclaim made.
- **Proved & Kernel-Verified Results:**
  1. Universal Minority-Degree Cut & Density Obstruction for any simple $(2k+1)$-regular graph decomposed into $\ell$ matchings of size $2k$ and any threshold $t$ with $2t < 2k+1$.
  2. Exact disproof of Andrew D. King's stronger sub-question explicitly posed in MO #93972 (*"at most two in A or at most two in B"*, i.e., $k=4, t=2$) via $G_1 = K_{16} \setminus (K_7 \sqcup K_{3,3,3})$.
  3. Exact disproofs of King's parametric family $P(k)$ at $k=1$ ($K_4$, $t=0$) and $k=2$ ($G_2 = K_8 \setminus (K_3 \sqcup C_5)$, $t=1$).
- **Credit:** Nathann Cohen is explicitly credited for the multigraph/matching dual formulation in the MO #93972 comments.
