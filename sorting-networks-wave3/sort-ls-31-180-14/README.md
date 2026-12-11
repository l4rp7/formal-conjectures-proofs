# Low-Avg-Swaps Sorting Network N=31, L=180, D=14

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `sorterhunter`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

N=31 sorting network (L=180, D=14) with exact AVGSWAPS=62.79380832 (delta vs master -0.95374462, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_sorting + /usr/bin/cadical + package_wave.py format_sorterhunter_json`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: flat 2D 'nw' schema verified (comparator-identical to Wave 3 flattened proof), CaDiCaL exact UNSAT (0.024s), audit_sorting (EXACT_FRONTIER_CLOSURE, mc_z=0.009), Issue #25 disjoint, beats_pr24_strictly=True.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`Sort_LS_31_180_14.json`](Sort_LS_31_180_14.json) | `1698` | `29ad2f60236357bfbb25ecc8fc37f60e0e643f9facc4148fd6911231f694099c` |
