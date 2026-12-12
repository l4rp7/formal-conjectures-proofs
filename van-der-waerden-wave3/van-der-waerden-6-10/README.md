# Van der Waerden Lower Bound W(6, 10) >= 132,050,104,270

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `leaps-in-bounds`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

**Explicit Recurrence Certificate:** Applies Horton's `q = 111` doubled twisted-cubic block (`doi:10.5281/zenodo.24899245`; prior Horton `W(6, 10) >= 132,050,104,159`, `doi:10.5281/zenodo.24872105`) to the explicit `W(4, 10) >= 1,189,640,580` witness (+111, coloring length `132,050,104,269`, modulus `111`). See [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872).

## Independent Verification

- **Verifier Command:** `audit_ramsey_vdw + audit_sa4_adversarial + stream/SHA-256 + YAML schema check`
- **Audit Notes:** Base coloring & factor/slack blocks verified 0 violations; slack boundary extension proved AP-free via omitted-color residue algebra; YAML/size <= 512KB & PR #471/#472 beat verified.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`van-der-waerden-6-10-lower-132050104270.yml`](van-der-waerden-6-10-lower-132050104270.yml) | `644` | `5e15b979725e5f80193fd437b8b98c367534cb738c4df06b83f14f9f4d1be49e` |
| [`van-der-waerden-6-10-lower-132050104270.py`](van-der-waerden-6-10-lower-132050104270.py) | `28060` | `c8f0338f0d8488a126f1810e3f5d859be7d33835f1dcd333e4c8be50e23ebfea` |
