# Low-Avg-Swaps Sorting Network N=19, L=85, D=12

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `sorterhunter`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

N=19 sorting network (L=85, D=12) with exact AVGSWAPS=30.01321520 (delta vs master -0.30194522, beats_pr24_strictly: true). Independently verified in Wave 3.5: official SorterHunter flat 2D 'nw' schema, CaDiCaL exact Tseitin UNSAT sorting proof, audit_sorting MC/exact AVGSWAPS agreement, Issue #25 disjoint, and strict dominance over master/PR #24.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_sorting + /usr/bin/cadical + package_wave.py format_sorterhunter_json`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: flat 2D 'nw' schema verified (comparator-identical to Wave 3 flattened proof), CaDiCaL exact UNSAT (0.006s), audit_sorting (BIT_PARALLEL_2_POW_N, mc_z=1.616), Issue #25 disjoint, beats_pr24_strictly=True.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`Sort_LS_19_85_12.json`](Sort_LS_19_85_12.json) | `851` | `1337cac8086313f99436767abdde90b8379d73c2f373dc5eb2779c41d99d86f8` |
