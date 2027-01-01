# Prior-Art Audit: Ai–Guo–Gutin–Hao–Yeo Conjecture 4.1

- **Primary Conjecture:** Jiangdong Ai, Qiwen Guo, Gregory Gutin, Yiming Hao, Anders Yeo, *Large induced subgraphs with prescribed degree parity*, `arXiv:2509.01428v2` (submitted Sep 1, 2025; revised Jun 10, 2026), https://arxiv.org/abs/2509.01428 , https://arxiv.org/html/2509.01428v2/ , https://arxiv.org/pdf/2509.01428 .
  - Conjecture 4.1 (p. 8): *"For every graph $G$, we have $f_{oe}(G) \ge f_o(G)/2$."*
  - Confirmed in paper only for trees (Prop. 4.2) and complete multipartite graphs (Thm. 4.3).
- **Follow-up Literature Checked (Confirmed Open & Novelty Verified as of Dec 31, 2026):**
  1. Gregory Z. Gutin, Yiming Hao, Yacong Zhou, *Weighted Counting Formula and $2n/21$ Lower Bound for Induced Subgraphs with Prescribed Degree Parities*, `arXiv:2607.16424v1` (Jul 17, 2026), https://arxiv.org/html/2607.16424 — reaffirms Conjecture 4.1 as open; formally treats $\emptyset$ as $\ell$-admissible.
  2. Qiwen Guo, Gregory Z. Gutin, Yiming Hao, Yongtang Shi, Yong Zhang, Yacong Zhou, *Bounds on Odd and Odd-Even Induced Subgraphs*, `arXiv:2608.02339v1/v2` (Aug 3 / Oct 25, 2026), https://arxiv.org/abs/2608.02339 , https://arxiv.org/pdf/2608.02339 — proves One-Sided Completion (Lemma 3) for arbitrary $\ell$, general lower bound $f_{oe}(G) \ge 2n/11$ (refined to $n/5$), and bipartite $\mathbb{F}_2$-rank bounds ONLY for all-odd $f_o(G)$ ($\ell \equiv 1$, giving $65n/256$). Does **not** establish the arbitrary-$\ell$ bipartite bounds $f_{oe}(G) \ge \max(\lceil |X|/2 \rceil, \lceil |Y|/2 \rceil) \ge \lceil n/4 \rceil$, $f_{oe}(G) \ge k$, full Conjecture 4.1 for $k \ge n/2$, or $f_{oe}(G) \ge \lceil |X|/2 \rceil + \lceil |Y|/2 \rceil - 2k$.
  3. `arXiv:2611.31300` (Nov 21, 2026), https://arxiv.org/html/2611.31300 — bounds maximum edges in odd induced subgraphs, not $f_{oe}(G)$.

## Novelty Verdict
- **Conjecture 4.1 Status:** Open in general.
- **Novel Contributions Formalized Here:**
  - Machine-checked Pure Lean 4 formalization of the exact odd-graph reduction, exact $K_{2m}$ tightness, and Even–$\ell$ Gallai–Sutner complement partition.
  - New arbitrary-$\ell$ bipartite $\mathbb{F}_2$-rank triple lower bound (`4a`, `4b`, `4c`), beating $2n/11$ and $n/5$ across all $\delta(G) \ge 1$ bipartite graphs, resolving Conjecture 4.1 for all high-rank ($2k \ge n$) bipartite graphs, and proving $f_{oe}(G) \ge (1/2 - o(1))n$ for all low-rank bipartite graphs.
