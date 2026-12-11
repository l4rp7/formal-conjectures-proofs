# New Lower Bound f(4) > 4.441 via Simultaneous 13-Cone Self-Similar Surgery

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `erdosproblemaday`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

Simultaneous 13-cone self-similar surgery (X_13, U_7) on Walker's S_55 Kempner set yields a strictly 4-AP-free set A** with certified harmonic sum in [4.441002127480, 4.441002316216] > 4.441, beating Walker's 5,603-core-hour record ([4.439753254017, 4.439753442697]) by > +0.001248684783 and showing Walker's S_55 set is non-maximal via 8 zero-deletion cones.

## Independent Verification

- **Verifier Command:** `python3 verify_erdos_169.py + SA9 independent box [0,579336] enumerator + proof audit`
- **Audit Notes:** Independent exact int/Fraction verification (1.897s) + independent box check (9 APs, 0 uncovered) + airtight proof of Lemma 1-2 & Theorem 1.

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`proof_erdos_169.md`](proof_erdos_169.md) | `21776` | `59ea4e37b52b41cea805ba16b73d377ce857d2be4d094b3b444dd5c6a1cfed36` |
| [`verify_erdos_169.py`](verify_erdos_169.py) | `23465` | `5662906c1dbb41219636d4ece648e9348cb3aba95a9e886cc3c0dea799774d9e` |
| [`verify_erdos_169.log`](verify_erdos_169.log) | `2636` | `19d016cad5b9405ae417ff6efb2acd87467069aaa3b76648442485ebb24bf7b6` |
