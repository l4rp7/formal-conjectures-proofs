# Van der Waerden Lower Bound W(3, 11) >= 210,813,869

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `leaps-in-bounds`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

**Strict New Record (MERGED in [`leaps-in-bounds#478`](https://github.com/daniel-munro/leaps-in-bounds/pull/478), 2026-12-12):** Improves `W(3, 11)` from `210,813,868` (Kim `arXiv:2610.32000`, Oct 2026) to `210,813,869` (+1) via Cubic `p = 1087` (`g = 3`) +1 slack residue on `W(2, 11)` (coloring length `210,813,868`, modulus `1,087`). See [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872).

## Independent Verification

- **Verifier Command:** `audit_ramsey_vdw + audit_sa4_adversarial + stream/SHA-256 + YAML schema check`
- **Audit Notes:** Base coloring & factor/slack blocks verified 0 violations; slack boundary extension proved AP-free via omitted-color residue algebra; YAML/size <= 512KB & PR #471/#472 beat verified.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`van-der-waerden-3-11-lower-210813869.yml`](van-der-waerden-3-11-lower-210813869.yml) | `734` | `275d509abe918ccf1c2b9d66209d3f5156fb92521d5da278d27967454fb13b0a` |
| [`van-der-waerden-3-11-lower-210813869.py`](van-der-waerden-3-11-lower-210813869.py) | `50309` | `d2eaade093ffae7f822c43c210cc6db723452998d8d9553b8f794c2f9f0fb0e1` |
