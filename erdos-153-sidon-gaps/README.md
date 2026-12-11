# Unconditional Bound liminf f(n) > 28 and Quantitative Near-Extremal Divergence for Sidon Sumset Gaps

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Target Board:** `erdosproblemaday`  
**Critic Audit:** `CRITIC_PASS` by `SA9 (Adversarial Critic & Negative-Control Gatekeeper)` on `2026-12-11T18:34:59Z`

## Verified Result Summary

Establishes liminf_{n->inf} f(n) >= 78553515076/2804263935 = 28.0121689316 > 28 (+75.08% over classical Cauchy-Schwarz 16) via exact rational deg-120 Legendre-Hankel positive-definite duality, and proves explicit finite-n near-extremal divergence F(A) >= 8*ln(1/(max(eps,0) + 6*n^(-1/2))) - 45 for all Sidon sets with n >= 100.

## Independent Verification

- **Verifier Command:** `python3 verify_erdos_153.py + SA9 independent Fraction/mpmath proof audit of Lemma 1-4 & Thm 1-2`
- **Audit Notes:** Exact Fraction certification verified (2.871s); independent M00/M11 and Thm 2 constant checks passed. Minor non-blocking note: Lemma 3 general statement implicitly uses RHS<=50 for fixed cutoffs 2n^2/5n (satisfied by 28.012<50 in Thm 1).

## Files & SHA-256 Manifest

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [`proof_erdos_153.md`](proof_erdos_153.md) | `18600` | `2a6ca0203aab10a5cd648d26dbd2314fc358ff8989dad1b098b1789c8bc93ee5` |
| [`verify_erdos_153.py`](verify_erdos_153.py) | `10828` | `b75b343efd44afcd62212fd1afea8d070758c7af1081f6e76f09c48e06153cc5` |
| [`verify_erdos_153.log`](verify_erdos_153.log) | `1400` | `505348399b5bb91454e3fb5da18b11b2d6afae55b9b33238014e954e5ba1333b` |
