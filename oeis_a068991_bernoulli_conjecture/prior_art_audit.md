# Zero-Doubt Multi-Platform Prior-Art Audit — OEIS A068991

- **Author:** Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: `l4rp7`)
- **Audit Timestamp:** 2026-12-27 (UTC)
- **Target:** OEIS A068991 (Benoit Cloitre, May 16, 2003) — *"Conjecture: if k is in the sequence and k is squarefree then the denominator of the 2k-th Bernoulli's number contains k."*
- **Verdict:** **VERIFIED UNSOLVED ACROSS ALL CHECKED PLATFORMS**

## Platform Checklist
1. **Primary Trackers**
   - `https://oeis.org/A068991` (live JSON, last modified `2022-09-08`): Conjecture listed open in COMMENTS with no proof or disproof.
   - `https://oeis.org/A106741` (live JSON, last modified `2025-02-16`): Mentions Kellner's 2005 proof of `denom(B_n) = n` only; no proof of A068991.
   - `https://oeis.org/A099008` (live JSON, last modified `2018-07-20`): Cloitre's sequence of counterexamples to the converse (`n | denom(B_{2n})` but `n ∉ A068991`, e.g., `1806`); no proof of A068991.
   - `https://oeis.org/A002445` (live JSON, last modified `2026-10-20`): No mention or proof of A068991.
   - `https://thsis.org/problems?page=90` (Thesis Open Problems Registry): Explicitly listed as `open, unknown, 0`.
2. **Preprints & Archival Repositories**
   - arXiv (`math.*`), aiXiv, HAL, Zenodo, Figshare, Preprints.org, ResearchGate: 0 matches for any proof or disproof of A068991.
3. **Community & Formalization Forums**
   - MathOverflow, MathStackExchange, Lean Zulip, Reddit `r/math`, X/Twitter: 0 matches for A068991.
4. **Literature Indexes & Code Hosts**
   - Google Scholar, zbMATH Open, Semantic Scholar, GitHub (including `google-deepmind/formal-conjectures`, `trureturing`, `PalomarArchive`): 0 matches for A068991.
5. **Personal Archive & Graveyard**
   - Checked `attempted_graveyard.json` and `staged_proofs/`: not previously attempted, solved, or archived.

## Candidates Disqualified by Prior-Art Gate During This Run
- `OEIS A120737` / `OEIS A070226`: Ctibor O. Zizka's Feb 5, 2009 conjecture proved on `A070226` by Amiram Eldar on Aug 6, 2026.
- `OEIS A111441`: Bamberger's Dec 2020 conjecture proved in OEIS comments by J. C. Munch-Andersen (Dec 13, 2020) and generalized by P. W. Dyson (Jan 2021).
- `OEIS A396798`: All 7 iteration conjectures proved by Dev D. Goyal (Oct 2026, ResearchGate `414625904`, Palomar `PALOMAR-2026-10-27-000006`).
- `WOW-II 2, 319, 322, 352, 358, 359, 427`: Solved/refuted in 2026 arXiv (`2607.24020`), ResearchGate (`410896646`), and Zenodo (`23252220`) preprints.
