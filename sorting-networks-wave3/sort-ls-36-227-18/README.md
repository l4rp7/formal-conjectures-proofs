# Low-Avg-Swaps Sorting Network N=36, L=227, D=18

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `sorterhunter`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

N=36 sorting network (L=227, D=18) with exact AVGSWAPS=79.07271260 (delta vs master -0.47591280, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_sorting + /usr/bin/cadical + package_wave.py format_sorterhunter_json`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: flat 2D 'nw' schema verified (comparator-identical to Wave 3 flattened proof), CaDiCaL exact UNSAT (0.057s), audit_sorting (EXACT_FRONTIER_CLOSURE, mc_z=0.527), Issue #25 disjoint, beats_pr24_strictly=True.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`Sort_LS_36_227_18.json`](Sort_LS_36_227_18.json) | `2134` | `642cbfa32e6c09fcbe3f17f5fc1f86ea4c5045908d4070a04b4b606a887ccfba` |
