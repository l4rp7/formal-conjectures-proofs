# Zero-Doubt Multi-Platform Prior-Art Audit: OEIS A088827 & OEIS A191432

- **Target**: John Tyler Rascoe's Conjecture (Jul 12, 2022) on [OEIS A088827](https://oeis.org/A088827) and [OEIS A191432](https://oeis.org/A191432)
- **Audit Date (UTC)**: 2026-12-27
- **Author**: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
- **Verdict**: **GENUINELY OPEN / NO PRIOR PROOF FOUND**

## Platform-by-Platform Verification
1. **Primary OEIS Records**:
   - `https://oeis.org/A088827` (last modified `2026-03-18`): FORMULA section explicitly lists Rascoe's Jul 12, 2022 statement as `Conjecture: a(n) = ((2*r) + 1)^2 * 2^(c+1) where r and c are the corresponding row and column of n in the table format of A191432, where the first row and column are 0.` No proof or resolution cited.
   - `https://oeis.org/A191432` (last modified `2024-10-20`): COMMENT section explicitly lists the dual statement as `Conjecture` with example `A088827(67) = (7^2) * (2^6) = 3136`. No proof cited.
   - Related XREFs `A001953` (`floor((n + 1/2)*sqrt(2))`) and `A001954` (`floor((n + 1/2)*(2 + sqrt(2)))`): neither mentions `A088827` or a proof of the dispersion rank identity.
2. **Open Problem Trackers**:
   - `https://thsis.org/problems?page=105` (`A088827 conjecture`) and `https://thsis.org/problems?page=161` (`A191432 conjecture`): both listed as `open`.
3. **Preprint & Archival Repositories**:
   - arXiv (`math.*`), aiXiv, HAL, Zenodo, Figshare, Preprints.org, ResearchGate: 0 matching proofs or preprints connecting `A088827` and `A191432` (only an unrelated marine biology ResearchGate hit containing specimen code `A088827`).
4. **Forums & Formalization Trackers**:
   - MathOverflow, MathStackExchange, Lean Zulip, Reddit `r/math`, X/Twitter, `lean4human.org`, `trureturing`: 0 hits for `A088827` or `A191432`.
5. **Literature & Code Hosts**:
   - Google Scholar, zbMATH Open, Semantic Scholar, GitHub: 0 hits for any proof or Lean/Coq/Isabelle formalization of `A088827` / `A191432`.
6. **Local Anti-Duplication State**:
   - Confirmed absent from `attempted_graveyard.json` and `staged_proofs/`.
