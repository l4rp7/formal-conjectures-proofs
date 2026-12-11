# Erdős #1011 (r=4): RWWY eq. (3.9) Multi-Edge Contraction Repair & Sharpened Thresholds (n >= 29, 31, 34)

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `erdosproblemaday`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

Identifies and repairs a multi-edge contraction gap in Ren-Wang-Wang-Yang (arXiv:2404.07486v2, eq. 3.9) for 1 <= q <= 3 and tightens all three analytic thresholds: f_4(n)=floor((n-3)^2/4)+6 for n >= 29 (closing n=29..32: 175, 188, 202, 216), uniqueness at +5 for n >= 31, and RWWY Thm 1.5 at +17 for n >= 34.

## Independent Verification

- **Verifier Command:** `g++ -O3 erdos_1011_verify.cpp -o /tmp/math_build/sa9/sa2_1011_verify && ./sa2_1011_verify + source audit`
- **Audit Notes:** Independent compilation & run passed in 5.352s (1,568,176 TF-8 graphs, max_C_nonK44=15, max_C_all=16, sharp controls n=28/30/33, G_29..G_32 witnesses).

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`REPORT.md`](REPORT.md) | `13769` | `0c1cb10918fd9c031247f77af881fc27ff1f1cff16ef8aa21592666d97d4cf32` |
| [`erdos_1011_verify.cpp`](erdos_1011_verify.cpp) | `19329` | `9dafc244531a4175d4599ef5c9f4405789da4fb8ba67c0a22687ed3aa0a7b413` |
| [`erdos_1011_verify.py`](erdos_1011_verify.py) | `18623` | `59ce320f1c2086d323b01fabfc10e6e0b7b0b934bef6bc074ff74bdb08fc184e` |
| [`erdos_1011_certificates.json`](erdos_1011_certificates.json) | `47158` | `3da2665cb2c96abbdc974f378d2b3516bf084e6b4439f8370cf7b3a5c13eedb9` |
