# Zero-Doubt Multi-Platform Prior-Art Audit: OEIS A367467, A367832, and A328987

- **Author:** Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
- **Audit Date:** 2026-12-28 (IST) / 2026-12-27 (UTC)
- **Verdict:** **PASS — Genuinely Unsolved / Unproved Across All Checked Platforms**

## Target Problems Audited
1. **OEIS A367467** (`https://oeis.org/A367467`, last modified 2023-12-17): Thomas Scheuerle's Nov 26, 2023 conjectures giving the exact piecewise Beatty closed form on `n ∉ A083051` and `n ∈ A083051`, plus the third dispersion column identity.
2. **OEIS A367832** (`https://oeis.org/A367832`, last modified 2026-05-30): Thomas Scheuerle's Nov 26, 2023 conjecture `T(n, 3) = A328987(n - 1) = floor(A184119(n) * (1 + 1/sqrt(2)))`.
3. **OEIS A328987** (`https://oeis.org/A328987`, last modified 2026-12-05):
   - Unproved closed-form identification of the mex triple `(A, B, C)` explicitly noted as lacking a proof in the literature by Alex Ashburn (`https://arxiv.org/html/2611.36931v1`, Nov 27, 2026: *"A328987 states these identifications without proof, and we did not find one in the literature."*).
   - Colin Barker's Nov 8, 2019 linear recurrence conjecture `a(n) = a(n-1) + a(n-12) - a(n-13)` for `n > 21` (refuted at `n = 61`).
   - Stefano Spezia's Nov 2, 2021 asymptotic conjecture `a(n) ~ 35*n/6` (refuted for all `n ≥ 1001`).

## Platforms Checked (Zero Existing Proofs Found)
- **Primary trackers:** `oeis.org` (`A367467`, `A367832`, `A328987`, `A083051`, `A184119`), `thsis.org/problems?page=365` (both `A367467` and `A367832` listed open).
- **Preprint & archival repositories:** arXiv (`math.*`), aiXiv, HAL, Zenodo, Figshare, Preprints.org, ResearchGate.
- **Forums & formalization hubs:** MathOverflow, MathStackExchange, Lean Zulip, Reddit `r/math`, X/Twitter math announcements, `lean4human.org`, `trureturing`, GitHub Lean/Coq/Isabelle repositories.
- **Local anti-duplication ledger:** `attempted_graveyard.json` and `staged_proofs/`.

## Disqualified Candidates in This Run (Logged to Graveyard)
- `OEIS_A055938`, `OEIS_A080578`: Proved by Fumitaka Yura (`https://arxiv.org/abs/2607.22202`, Jul 24, 2026).
- `OEIS_A098275`: Proved in Lean by Wentao Li (`VictorLiwentao/lean-oeis-proofs`) and Lien-Hung Su (Zenodo 23845034, Nov 1, 2026).
- `OEIS_A111869`: Proved on ResearchGate (416322558, Oct 21, 2026) and flagged on `the-omega-institute/trureturing#6375`.
- `OEIS_A191450`: Marked `[Proved above.]` on transpose sequence `A254051`.
