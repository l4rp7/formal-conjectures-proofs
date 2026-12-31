# Multi-Platform Prior-Art Audit Log: Kourovka Notebook Problem 21.2

- **Target:** Kourovka Notebook Problem 21.2 (M. Amiri, 2026)
- **Statement:** Let $S$ be a finite simple group, and let $G$ be a finite group for which there exists a bijection $f : G \to S$ such that $|x|$ divides $|f(x)|$ for all $x \in G$. Must $G$ necessarily be simple?
- **Audit Date (UTC):** 2026-12-31
- **Verdict:** **GENUINELY OPEN** across all checked trackers, preprint servers, journals, and formalization repositories; no published proof or counterexample for Problem 21.2 in general or for the infinite family $\mathrm{PSL}(2, 2^f)$ ($f \ge 2$) was found.

## Platforms & Sources Checked

1. **Kourovka Notebook (21st Edition, Dec 21, 2026):**
   - URL: `https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf`
   - arXiv mirror (v39, Jan 8, 2026): `https://www.arxiv.org/pdf/1401.0300v39`
   - Status: Listed as open Problem 21.2 (new in 21st edition, posed by M. Amiri).
2. **UnsolvedMath Registry (`KOU-21.2`):**
   - URL: `https://www.unsolvedmath.com/problems/KOU-21.2`
   - Status: Read in full; explicitly marked **Open** (last checked `2026-08-17`).
3. **Qunxingmath Open Problem Tracker (`QX-P-001569`):**
   - URL: `https://www.qunxingmath.org/p/QX-P-001569/`
   - Status: Marked **Open** (updated Nov 20, 2026).
4. **Related Literature & Distinctions:**
   - **Kourovka 18.1 (Solved, M. Amiri 2024):** *On a bijection between a finite group and cyclic group*, *J. Pure Appl. Algebra* **228**(7) (2024), 107632 — treats $S = C_n$ cyclic, not non-abelian finite simple groups.
   - **M. Amiri (2025):** *On a bijection between a finite group to a non-cyclic group with divisibility of element orders*, *J. Algebraic Combin.* **61** (2025), arXiv: `https://arxiv.org/pdf/2402.13247` — studies divisibility bijections to non-cyclic groups (nilpotent/supersolvable/Frobenius criteria), does not resolve simplicity for $\mathrm{PSL}(2, 2^f)$ or general simple $S$.
   - **P. J. Cameron & H. K. Dey (2025):** *On the Order Sequence of a Group*, *Electron. J. Combin.* **32**(2) (2025), #P2.9 (`https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p9/pdf/`, arXiv: `https://arxiv.org/pdf/2310.06516`) — studies order-sequence domination; does not resolve Kourovka 21.2.
   - **Vasil'ev, Grechkoseeva, Mazurov (2009):** *Characterization of the finite simple groups by spectrum and order*, *Algebra and Logic* **48**(6) (2009), 385–409 — solves Kourovka 12.39 assuming **exact equality** $\omega(G) = \omega(S)$ and $|G| = |S|$ (via CFSG). Problem 21.2 is strictly weaker in hypothesis (allows strict divisibility $|x| \mid |f(x)|$, so $\omega(G) \subseteq \omega(S)$ can be proper).
   - **arXiv 2026 check:** `https://arxiv.org/pdf/2604.08040` (*Group Structure from Subgroup and Cyclic Subgroup Counts*, Apr/Sep 2026) — unrelated to Kourovka 21.2.
5. **Forums & Formalization Repositories:**
   - Checked MathOverflow, MathStackExchange, Left to Solve, Google Scholar, and GitHub Lean/Coq/Isabelle repositories for `"Kourovka" "21.2"`, `"Amiri" "simple" "bijection" "divides"`, and `"PSL(2, 2^f)" "bijection" "order"`. Zero existing proofs, counterexamples, or Lean formalizations found.
6. **Local Anti-Duplication Check:**
   - Checked `attempted_graveyard.json` (88 prior entries) and `staged_proofs/` (21 directories): Problem 21.2 had never been attempted or staged.
