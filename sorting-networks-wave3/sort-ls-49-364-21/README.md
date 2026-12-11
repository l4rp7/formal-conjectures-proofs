# Low-Avg-Swaps Sorting Network N=49, L=364, D=21

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `sorterhunter`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

N=49 sorting network (L=364, D=21) with exact AVGSWAPS=122.85436277 (delta vs master -0.26433838, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_sorting + /usr/bin/cadical + package_wave.py format_sorterhunter_json`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: flat 2D 'nw' schema verified (comparator-identical to Wave 3 flattened proof), CaDiCaL exact UNSAT (0.093s), audit_sorting (FRONTIER_STATE_CAP_EXCEEDED, mc_z=0.604), Issue #25 disjoint, beats_pr24_strictly=True.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`Sort_LS_49_364_21.json`](Sort_LS_49_364_21.json) | `3371` | `b69af82f256bea605cb60a806864b52ce23523d4b9bb1b6939f59d51d81dcd55` |
