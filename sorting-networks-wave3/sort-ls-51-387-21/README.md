# Low-Avg-Swaps Sorting Network N=51, L=387, D=21

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `sorterhunter`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

N=51 sorting network (L=387, D=21) with exact AVGSWAPS=129.44863826 (delta vs master -0.17617685, CLEAN_NON_OVERLAP (not in PR #24)). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_sorting + /usr/bin/cadical + package_wave.py format_sorterhunter_json`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: flat 2D 'nw' schema verified (comparator-identical to Wave 3 flattened proof), CaDiCaL exact UNSAT (0.149s), audit_sorting (FRONTIER_STATE_CAP_EXCEEDED, mc_z=1.088), Issue #25 disjoint, beats_pr24_strictly=CLEAN_NON_OVERLAP.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`Sort_LS_51_387_21.json`](Sort_LS_51_387_21.json) | `3576` | `819723ad03d5b41a37a196b08f070a9def485b6ccbe5d6046b815bdd03b22b8d` |
