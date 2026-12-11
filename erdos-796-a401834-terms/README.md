# Erdős #796 (OEIS A401834): Ten New Consecutive Exact Terms g_3(66)..g_3(75)

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `erdosproblemaday`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

Extends OEIS A401834 past n=65 (50) by 10 consecutive exact terms: g_3(66..75) = 50, 51, 51, 52, 53, 54, 54, 55, 56, 57, dual-verified by OR-Tools SCIP MILP and CaDiCaL CDCL SAT with independent witness and UNSAT optimality audits.

## Independent Verification

- **Verifier Command:** `SA9 independent strict a<b witness verifier (14/14) + independent CaDiCaL SAT/UNSAT optimality (n=65,66,68)`
- **Audit Notes:** All 14 SCIP & CaDiCaL witnesses verified collision-free under strict a<b; independent CaDiCaL confirmed exact UNSAT optimality on n=65,66,68.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`REPORT.md`](REPORT.md) | `13769` | `0c1cb10918fd9c031247f77af881fc27ff1f1cff16ef8aa21592666d97d4cf32` |
| [`erdos_796_verify.py`](erdos_796_verify.py) | `12603` | `b9fcf6a2a38fe85d3de2bce6d018fe7a27ff9752a82d2f29473404f6f753c4e1` |
| [`erdos_796_certificates.json`](erdos_796_certificates.json) | `21190` | `7530dc80a2a1a074751eec6cf840186bef874574d5df17146d886d488a13db3f` |
