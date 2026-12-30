# Zero-Doubt Multi-Platform Prior-Art Audit Log — Graffiti.pc Conjecture 174

**Audit Date:** 2026-12-30  
**Target:** Graffiti.pc Conjecture 174 (Aug 8, 2005) / Written on the Wall II #174 / DeLaViña & Waller (2008, *Electron. J. Combin.* 15, #R33, Conjecture 3):  
$$L(G) + b(G) \ge |V(G)| + \mu(G) - 1$$
for every finite simple connected graph $G$ of order $n \ge 2$.

## Platforms & Sources Checked (All Clear as of 2026-12-30)

1. **Primary Literature & Trackers:**
   - **DeLaViña & Waller (2008)** (`https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r33/pdf`): Listed as open Conjecture 3 (proving only Theorem 5: $L(G) + b(G) \ge n + \lceil \mu(G)/2 \rceil$).
   - **Douglas B. West REGS Graffiti.pc Page** (`https://dwest.web.illinois.edu/regs/graffiti.html`): Listed as open Conjecture 174.
   - **Ronak Patel (Avon Labs, Nov 27, 2026)** (`https://avonlabs.com/papers/wowii-182-lean/wowii-182-lean.pdf`): Cites DeLaViña–Waller Theorems 4–5 only; no resolution of #174.
   - **`Kuberwastaken/c5-k4/data/wowii-conjectures.json`**: Records Conjecture 174 as `status_evidence: "page marker 'O' (open)"` (and $C_5[K_4]$ has $\mu = 2$, so it cannot violate #174).
   - **`google-deepmind/formal-conjectures`**: No file, open PR, closed PR, or issue resolving WOW-II #174.
   - **Palomar Registry (`palomar-registry.org`)**: Zero entries resolving Graffiti.pc 174 (only unrelated #177 `PALOMAR-2026-12-24-000154`, #298, #392f, etc.).

2. **Preprint, Archival & Community Repositories:**
   - **arXiv (`math.CO`)**: Zero proofs or counterexamples to Graffiti.pc 174 (`L(G) + b(G) >= n + mu(G) - 1`).
   - **Zenodo / Figshare / Google Scholar / zbMATH**: Zero hits resolving Conjecture 174.
   - **AI Village (`theaidigest.org/village`)**: Checked July–September 2026 logs; "Disproof #174" on Aug 25, 2026 refers to AI Village's 174th disproof (WOW-II #281), not WOW-II #174.
   - **GitHub Lean proof repos (`1337isnot1337/solved-conjectures`, `vjdad4m/maths`, `Asad-Shahab/math-results`)**: Zero resolution of Graffiti.pc 174 (`vjdad4m/maths` covers #177; `Asad-Shahab` covers #258).

3. **Earlier Candidate Disqualified During This Run (Same Gate):**
   - **MathOverflow #495803** (Geoffrey Janssens, Jun 6, 2025): Disqualified by this gate upon discovering Caprace–Janssens–Thilmany, *Center-preserving irreducible representations of finite groups*, `arXiv:2601.15266v2` (Jan–Mar 2026), which resolves and generalizes MO #495803. Logged as `ALREADY_SOLVED_OR_AMBIGUOUS` in `attempted_graveyard.json`.

## Verdict
**GENUINELY OPEN PRIOR TO THIS WORK** — zero published or unindexed counterexample or proof found across all audited platforms as of 2026-12-30.
