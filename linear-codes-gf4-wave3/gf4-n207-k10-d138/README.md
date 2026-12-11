# Linear Code [207, 10, 138]_4 over GF(4) (beats CodeTables LB 136)

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `codetables`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

[207, 10, 138]_4 linear code over GF(4) improving CodeTables.de lower bound from 136 to 138 (+2, A_138=3729). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 138, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=138, A_d=3729.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_linear_code + cross-format equality + package_wave.py magma check`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: .magma patched with MinimumWeight(C) + assert d eq 138; .magma==.txt==.json generator matrix equality verified; SA9 audit_linear_code confirmed rank=10, min_distance=138, num_min_weight_codewords=3729 (349,525 projective codewords), strictly beats live codetables.de LB=136.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`gf4_n207_k10_d138.magma`](gf4_n207_k10_d138.magma) | `5810` | `587d5be05d1ce303763ac888dc47d9c729ffe4d6374b8224af34749e02e4a11d` |
| [`gf4_n207_k10_d138.txt`](gf4_n207_k10_d138.txt) | `4149` | `25e9ab73692cb274dd8cac69e50b51a4aa54f3de45b22691dfa48532575a1550` |
| [`gf4_n207_k10_d138.json`](gf4_n207_k10_d138.json) | `22824` | `f67ae1c24b86f3ee89aa60799c0bf20916f3c8885c31eae15602c2a0841d30c8` |
