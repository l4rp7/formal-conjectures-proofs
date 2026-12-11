# Linear Code [209, 10, 140]_4 over GF(4) (beats CodeTables LB 138)

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `codetables`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

[209, 10, 140]_4 linear code over GF(4) improving CodeTables.de lower bound from 138 to 140 (+2, A_140=9495). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 140, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=140, A_d=9495.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_linear_code + cross-format equality + package_wave.py magma check`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: .magma patched with MinimumWeight(C) + assert d eq 140; .magma==.txt==.json generator matrix equality verified; SA9 audit_linear_code confirmed rank=10, min_distance=140, num_min_weight_codewords=9495 (349,525 projective codewords), strictly beats live codetables.de LB=138.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`gf4_n209_k10_d140.magma`](gf4_n209_k10_d140.magma) | `5862` | `6f03d52d4253cb94f7a0674c2487f6881569f999986b20430ec4bfb9e780c3c4` |
| [`gf4_n209_k10_d140.txt`](gf4_n209_k10_d140.txt) | `4189` | `2acc40424ada4e16e6043dc5a07049df45ff9f650e3c6f2a46b88c419595d0f5` |
| [`gf4_n209_k10_d140.json`](gf4_n209_k10_d140.json) | `23129` | `9badf79b80a791702c9ebb877dac304048f3c4224d19eb7861532f2c5ab3d305` |
