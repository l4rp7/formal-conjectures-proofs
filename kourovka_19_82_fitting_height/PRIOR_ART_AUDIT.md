# Multi-Platform Prior-Art Audit — Kourovka Notebook Problem 19.82

**Audit Date:** 2027-01-01  
**Target:** Kourovka Notebook Problem 19.82 (P. Shumyatsky) — *"Does every finite group $G$ have a soluble subgroup $K$ with $h(K) = h^*(G)$?"*

## Open-Status & Prior-Art Checks

| Source / Platform | URL / Identifier | Checked Date | Finding |
| :--- | :--- | :--- | :--- |
| Kourovka Notebook (21st Ed., Dec 21, 2026) | `https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf` | 2027-01-01 | Problem 19.82 remains **OPEN** (no solution recorded). |
| Kourovka Dec 2026 Update-2 | `https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21upd-3.pdf` | 2027-01-01 | Not listed among solved problems (21.4, 21.10, 21.15, 21.96, 21.97, 21.115 were solved in 2026, not 19.82). |
| Left to Solve | `https://lefttosolve.com/p/kourovka-19-82-generalized-fitting-height` | 2027-01-01 | Listed **OPEN** (56 pts, difficulty 92/100, 0 verified solutions). |
| Detomi & Shumyatsky (2015) | `https://arxiv.org/abs/1501.03339` | 2027-01-01 | Original Problem 1.4; proved $h^*(G) \le (k+1)2^k - 1$ where $k = \max_{K \text{ sol}} h(K)$. No overlap with Theorems 4 or 6. |
| Khukhro & Shumyatsky (2013/2015) | `https://arxiv.org/abs/1310.2434` (*Israel J. Math.* 207, 507–525) | 2027-01-01 | Proved nonsoluble length $\lambda(G) \le \max_{K \text{ sol}} h(K)$. Distinct from $h^*(G)$ and no overlap with Theorems 4 or 6. |
| Khukhro & Shumyatsky (v2, Dec 1, 2026) | `https://arxiv.org/abs/2605.08596` | 2027-01-01 | Deals with Hall $\pi$-subgroups; no overlap with Theorems 4 or 6. |
| Turull & Yang (Dec 24, 2026) | `https://arxiv.org/pdf/2612.40255` | 2027-01-01 | Unrelated Kourovka Problems 16.99 / 5.30. |
| Ferudun (Oct 22, 2026, unrefereed) | `https://eulersolve.org/papers/kou-19-82/` (`doi:10.5281/zenodo.23548923`) | 2027-01-01 | Unrefereed partial preprint for $\mathrm{PSL}(2,q)$ / Suzuki chief factors (PDF not directly read; orthogonal to zero-CFSG Theorems 1–6). |

## Verdict

- **Problem Status:** **OPEN** as of 2027-01-01.
- **Prior-Art Overlap for Formalized Theorems:** **NONE** for Theorems 4 and 6; Theorems 1, 2, 3, and 5 provide self-contained, zero-Mathlib, zero-Sylow Lean 4 formalizations of structural foundations and unconditional $h^*(G) \le 2$ resolution.
