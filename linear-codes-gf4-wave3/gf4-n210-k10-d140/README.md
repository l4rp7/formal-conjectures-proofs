# Linear Code [210, 10, 140]_4 over GF(4) (beats CodeTables LB 138)

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `codetables`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

[210, 10, 140]_4 linear code over GF(4) improving CodeTables.de lower bound from 138 to 140 (+2, A_140=3930). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 140, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=140, A_d=3930.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_linear_code + cross-format equality + package_wave.py magma check`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: .magma patched with MinimumWeight(C) + assert d eq 140; .magma==.txt==.json generator matrix equality verified; SA9 audit_linear_code confirmed rank=10, min_distance=140, num_min_weight_codewords=3930 (349,525 projective codewords), strictly beats live codetables.de LB=138.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`gf4_n210_k10_d140.magma`](gf4_n210_k10_d140.magma) | `5874` | `395248c573652cd9d853c3aa6df0abcbc083cd9b3ab69d6b58272abeae99b062` |
| [`gf4_n210_k10_d140.txt`](gf4_n210_k10_d140.txt) | `4209` | `a118b40b3b5ec3e1026a8aa9c376d28830caa3b40484ce9ecc392f60f3d92f68` |
| [`gf4_n210_k10_d140.json`](gf4_n210_k10_d140.json) | `23227` | `62f25d6491332f2348bf6db631e20db4591a8efaef57af550584b03386ebf893` |
