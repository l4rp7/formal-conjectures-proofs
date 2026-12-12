# Van der Waerden Lower Bound W(5, 8) >= 132,123,533

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `leaps-in-bounds`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

**Strict New Record (MERGED in [`leaps-in-bounds#478`](https://github.com/daniel-munro/leaps-in-bounds/pull/478), 2026-12-12):** Improves `W(5, 8)` from `86,017,086` (Daniel Monroe / PR #471) to `132,123,533` (+46,106,447) via `BCT(p = 7, +2 slack)` o `Xu(q = 1642)` on `W(2, 8)` (coloring length `132,123,532`, modulus `11,494`). See [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872).

## Independent Verification

- **Verifier Command:** `audit_ramsey_vdw + audit_sa4_adversarial + stream/SHA-256 + YAML schema check`
- **Audit Notes:** Base coloring & factor/slack blocks verified 0 violations; slack boundary extension proved AP-free via omitted-color residue algebra; YAML/size <= 512KB & PR #471/#472 beat verified.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`van-der-waerden-5-8-lower-132123533.yml`](van-der-waerden-5-8-lower-132123533.yml) | `812` | `15efd8031f0445732c0ec73572e51bb9b1000714993c237faadb5fe95182d29b` |
| [`van-der-waerden-5-8-lower-132123533.py`](van-der-waerden-5-8-lower-132123533.py) | `4376` | `797853be8bfacaec7f308e001ff597043f9b609c85d80f56722d9af7e16915de` |
