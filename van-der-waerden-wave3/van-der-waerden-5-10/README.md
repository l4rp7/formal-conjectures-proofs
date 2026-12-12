# Van der Waerden Lower Bound W(5, 10) >= 13,086,046,371

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `leaps-in-bounds`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

Strict new lower bound improving `W(5, 10)` by **+1 over the BCT/Kim/Xu–Monroe recurrence closure (`13,086,046,370`)** via Theorem 3.1 slack extension on Pigeonhole `q = 11` (+1) o `Xu(p = 11497, +1)` over `W(2, 10)` (coloring length `13,086,046,370`, modulus `126,467`). Also provides an explicit constructive witness exceeding the older `leapsinbounds.org` board entry `8,327,484,047` (Daniel Monroe, `arXiv:1603.03301` / *JCMCC* 2026; Kim `arXiv:2610.32000`). See [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872).

## Independent Verification

- **Verifier Command:** `audit_ramsey_vdw + audit_sa4_adversarial + stream/SHA-256 + YAML schema check`
- **Audit Notes:** Base coloring & factor/slack blocks verified 0 violations; slack boundary extension proved AP-free via omitted-color residue algebra; YAML/size <= 512KB & PR #471/#472 beat verified.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`van-der-waerden-5-10-lower-13086046371.yml`](van-der-waerden-5-10-lower-13086046371.yml) | `755` | `a54ac7dfcd17db83e7c29e9b90af3680a6a57f2dd2e354a168a5636270967629` |
| [`van-der-waerden-5-10-lower-13086046371.py`](van-der-waerden-5-10-lower-13086046371.py) | `28038` | `66a0270adc665dd6b597095bb5979387e2315f2af109ec155d649456d8e14c71` |
