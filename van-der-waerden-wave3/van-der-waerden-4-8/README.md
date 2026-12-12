# Van der Waerden Lower Bound W(4, 8) >= 18,874,791

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `leaps-in-bounds`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

**Strict New Record (MERGED in [`leaps-in-bounds#478`](https://github.com/daniel-munro/leaps-in-bounds/pull/478), 2026-12-12):** Improves `W(4, 8)` from `12,288,156` (Daniel Monroe, `arXiv:1603.03301` / *JCMCC* 2026) to `18,874,791` (+6,586,635) via Zipped-Legendre `Xu(q = 1642 = 2 * 821)` on `W(2, 8)` (coloring length `18,874,790`, modulus `1,642`). See [`aiXiv:2612.03872v2`](https://aixiv.online/abs/2612.03872).

## Independent Verification

- **Verifier Command:** `audit_ramsey_vdw + audit_sa4_adversarial + stream/SHA-256 + YAML schema check`
- **Audit Notes:** Base coloring & factor/slack blocks verified 0 violations; slack boundary extension proved AP-free via omitted-color residue algebra; YAML/size <= 512KB & PR #471/#472 beat verified.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`van-der-waerden-4-8-lower-18874791.yml`](van-der-waerden-4-8-lower-18874791.yml) | `709` | `f39be7e3ac105da616f5ef3fc16bfd38329933b66524d43bc64355427aaa978d` |
| [`van-der-waerden-4-8-lower-18874791.py`](van-der-waerden-4-8-lower-18874791.py) | `3914` | `ccd61d9c33190a7e94ff00cfc2febff8cb408d32a99d72a8502f1f07dee20f94` |
