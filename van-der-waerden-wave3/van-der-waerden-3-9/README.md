# Van der Waerden Lower Bound W(3, 9) >= 4,002,707

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `leaps-in-bounds`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

**Strict New Record (MERGED in [`leaps-in-bounds#478`](https://github.com/daniel-munro/leaps-in-bounds/pull/478), 2026-12-12):** Improves `W(3, 9)` from `4,002,706` (Kim `arXiv:2610.32000`, Oct 2026) to `4,002,707` (+1) via Cubic `p = 97` (`g = 5`) +1 slack residue on `W(2, 9)` (coloring length `4,002,706`, modulus `97`). See [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872).

## Independent Verification

- **Verifier Command:** `audit_ramsey_vdw + audit_sa4_adversarial + stream/SHA-256 + YAML schema check`
- **Audit Notes:** Base coloring & factor/slack blocks verified 0 violations; slack boundary extension proved AP-free via omitted-color residue algebra; YAML/size <= 512KB & PR #471/#472 beat verified.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`van-der-waerden-3-9-lower-4002707.yml`](van-der-waerden-3-9-lower-4002707.yml) | `722` | `adf6db3b5706ca66d46ba9c6f30feb9f11b86ec0edddee309e2e604d43b31619` |
| [`van-der-waerden-3-9-lower-4002707.py`](van-der-waerden-3-9-lower-4002707.py) | `11523` | `b1d0ec2d1e80f7085993b1af08b579a40d7ff28663b17c37f318a2672484f485` |
