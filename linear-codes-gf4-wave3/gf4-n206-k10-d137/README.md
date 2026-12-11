# Linear Code [206, 10, 137]_4 over GF(4) (beats CodeTables LB 136)

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `codetables`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:47:45Z`

## Verified Result Summary

[206, 10, 137]_4 linear code over GF(4) improving CodeTables.de lower bound from 136 to 137 (+1, A_137=2352). Independently verified in Wave 3.5: .magma contains MinimumWeight(C) + assert d eq 137, generator matrix matches .txt and .json identically, and SA9 audit_linear_code confirmed rank=10, exact d=137, A_d=2352.

## Independent Verification

- **Verifier Command:** `/tmp/math_build/sa9/verifiers/audit_linear_code + cross-format equality + package_wave.py magma check`
- **Audit Notes:** Wave 3.5 CRITIC_PASS: .magma patched with MinimumWeight(C) + assert d eq 137; .magma==.txt==.json generator matrix equality verified; SA9 audit_linear_code confirmed rank=10, min_distance=137, num_min_weight_codewords=2352 (349,525 projective codewords), strictly beats live codetables.de LB=136.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`gf4_n206_k10_d137.magma`](gf4_n206_k10_d137.magma) | `5791` | `76dd0abcb00319261ca57bcb9d790d1ccc6541f3da2ef6648c5f196b6faf5a67` |
| [`gf4_n206_k10_d137.txt`](gf4_n206_k10_d137.txt) | `4129` | `c7e2aa3a5c32162f230dd869c685f12978da771c20dca38e819edd38b5055265` |
| [`gf4_n206_k10_d137.json`](gf4_n206_k10_d137.json) | `22797` | `42ac1b039fc0f2d109cb371b5e518d7458715d77f2fe58c149fb463623e5815c` |
