# Van der Waerden Lower Bound W(4, 10) >= 1,189,640,580

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `leaps-in-bounds`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

**Explicit Recurrence Certificate (MERGED in [`leaps-in-bounds#478`](https://github.com/daniel-munro/leaps-in-bounds/pull/478), 2026-12-12):** Realizes the `+1` slack residue in Xu (2013) / Daniel Monroe (`arXiv:1603.03301` Sec. 2; *JCMCC* 2026) over the `1,189,640,579` literature entry via `Xu(p = 11497)` +1 slack on `W(2, 10)` (coloring length `1,189,640,579`, modulus `11,497`). See [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872).

## Independent Verification

- **Verifier Command:** `audit_ramsey_vdw + audit_sa4_adversarial + stream/SHA-256 + YAML schema check`
- **Audit Notes:** Base coloring & factor/slack blocks verified 0 violations; slack boundary extension proved AP-free via omitted-color residue algebra; YAML/size <= 512KB & PR #471/#472 beat verified.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`van-der-waerden-4-10-lower-1189640580.yml`](van-der-waerden-4-10-lower-1189640580.yml) | `738` | `4f5478fe411f01463baaa036ee2c987d75611ecbecc50139ae6b87f1e1d385e5` |
| [`van-der-waerden-4-10-lower-1189640580.py`](van-der-waerden-4-10-lower-1189640580.py) | `27510` | `e7c18c72699dbb10d38ea77b74b4cf3dafc237c904807f8d7ba9e7e68bad0ea0` |
