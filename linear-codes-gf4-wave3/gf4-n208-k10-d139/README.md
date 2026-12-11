# Linear Code [208, 10, 139]_4 over GF(4) (beats CodeTables LB 137)

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `codetables`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

[208, 10, 139]_4 linear code over GF(4) improving CodeTables.de lower bound from 137 to 139 (+2, A_139=4905). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 139, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=139, A_d=4905.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_linear_code + cross-format equality + package_wave.py magma check`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: .magma patched with MinimumWeight(C) + assert d eq 139; .magma==.txt==.json generator matrix equality verified; SA9 audit_linear_code confirmed rank=10, min_distance=139, num_min_weight_codewords=4905 (349,525 projective codewords), strictly beats live codetables.de LB=137.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`gf4_n208_k10_d139.magma`](gf4_n208_k10_d139.magma) | `5832` | `e943e4bf0cadcd15ac4e8de254d2435b4f8f3816826a6bda5a1c1a3885250851` |
| [`gf4_n208_k10_d139.txt`](gf4_n208_k10_d139.txt) | `4169` | `73819dab15492e879fbbffa78a9d7dab25a6e969cffddad2707f07a2588995e0` |
| [`gf4_n208_k10_d139.json`](gf4_n208_k10_d139.json) | `22988` | `f232e9f7b8e0c8ad57181d411e9f7b21e5a0094476290091d09ddf58e39e8df5` |
