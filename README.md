# Formal Conjectures — Verified Lean 4 Proofs

[`Lean v4.33.1`](lean-toolchain) · [`Apache 2.0`](LICENSE)

Kernel-verified Lean 4 (`v4.33.1`) proofs and disproofs of open conjectures from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## Verification Guarantee

Every declaration compiles cleanly with `lake --wfail build`:
- **0 warnings**
- **0 `sorry`**, **0 `admit`**, **0 `native_decide`**
- Passes `#print axioms` with strictly `[propext, Classical.choice, Quot.sound]`

## Verified Results

Submitted in `google-deepmind/formal-conjectures` PR #8598.

| File | OEIS | Declaration | Result | Method | PR |
| --- | --- | --- | --- | --- | --- |
| [`Proofs/OEIS_189286.lean`](Proofs/OEIS_189286.lean) | [A189286](https://oeis.org/A189286) | `OeisA189286.conjecture_3` (+ `conjecture_1`) | **Proved** | Exact 2-adic valuation of binomial sums ($a(n)/8$ odd iff $n = 2^k$) | PR #8598 |
| [`Proofs/OEIS_212334.lean`](Proofs/OEIS_212334.lean) | [A212334](https://oeis.org/A212334) | `OeisA212334.conjecture_1` | **Proved** | Wolstenholme's theorem + Chu-Vandermonde ($a(p) \equiv 1 \pmod{p^5}$ for primes $p \ge 5$) | PR #8598 |
| [`Proofs/OEIS_189409.lean`](Proofs/OEIS_189409.lean) | [A189409](https://oeis.org/A189409) | `OeisA189409.conjecture_1` | **Disproved** | Explicit counterexample $n = 9$: $29^2 \mid (p_9\#)^2 + 1 = 49770428644836901$ | PR #8598 |
| [`Proofs/OEIS_86766.lean`](Proofs/OEIS_86766.lean) | [A086766](https://oeis.org/A086766) | `OeisA86766.conjecture2` | **Disproved** | Algebraic difference-of-squares factorization at $n = 104040$ | PR #8598 |

## How to Verify Locally

1. Clone this repository and ensure [elan](https://github.com/leanprover/elan) is installed (it will automatically select `v4.33.1` from `lean-toolchain`).
2. Copy or link the `Proofs/*.lean` files into a configured `google-deepmind/formal-conjectures` checkout (or run Lean with Mathlib + `FormalConjectures` dependencies available).
3. Run:
   ```bash
   lake --wfail build
   ```
