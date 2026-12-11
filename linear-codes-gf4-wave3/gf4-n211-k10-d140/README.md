# Linear Code [211, 10, 140]_4 over GF(4) (beats CodeTables LB 139)

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `codetables`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

[211, 10, 140]_4 linear code over GF(4) improving CodeTables.de lower bound from 139 to 140 (+1, A_140=2754). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 140, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=140, A_d=2754.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_linear_code + cross-format equality + package_wave.py magma check`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: .magma patched with MinimumWeight(C) + assert d eq 140; .magma==.txt==.json generator matrix equality verified; SA9 audit_linear_code confirmed rank=10, min_distance=140, num_min_weight_codewords=2754 (349,525 projective codewords), strictly beats live codetables.de LB=139.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`gf4_n211_k10_d140.magma`](gf4_n211_k10_d140.magma) | `5892` | `ac155c7956132de2d91a3593d4348e5eaa3fbd43161180d04f365e990f40f5dc` |
| [`gf4_n211_k10_d140.txt`](gf4_n211_k10_d140.txt) | `4229` | `8cb82dc631f1be38ff88d20dfd5df1e77bfe0f75e554d17806e4db34d5ed6395` |
| [`gf4_n211_k10_d140.json`](gf4_n211_k10_d140.json) | `23266` | `5d62dd6c8785c324feebb6b1f36e14e94a0dbd05514f0e2fdc94bcb3f1a67ec3` |
