/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# $a(1)=1, a(2)=1, a(n)=(2^{a(n-1)} + 1)/a(n-2)$

The sequence is defined by $a(1) = 1, a(2) = 1$, and for $n \ge 3$,
$$a(n) = \frac{2^{a(n-1)} + 1}{a(n-2)}$$

*References:*
- [A078590](https://oeis.org/A078590)-/

@[expose] public section

namespace OeisA78590

/-- $a(1)=1, a(2)=1, a(n)=(2^{a(n-1)} + 1)/a(n-2)$. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => (2 ^ a (n + 2) + 1) / a (n + 1)

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  rfl

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  rfl

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by
  rfl

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 9 := by
  rfl

/-- Value of the sequence `a` at 5. -/
@[category test, AMS 11]
theorem a_5 : a 5 = 171 := by
  rfl

private lemma pow_two_171_mod_162 : 2 ^ 171 % 162 = 26 := by
  have h9 : 2 ^ 9 % 162 = 26 := by decide
  have h2 : 26 ^ 2 % 162 = 28 := by decide
  have h4 : 26 ^ 4 % 162 = 136 := by
    rw [show (26 : ℕ) ^ 4 = (26 ^ 2) ^ 2 by ring, Nat.pow_mod, h2]
  have h8 : 26 ^ 8 % 162 = 28 := by
    rw [show (26 : ℕ) ^ 8 = (26 ^ 4) ^ 2 by ring, Nat.pow_mod, h4]
  have h16 : 26 ^ 16 % 162 = 136 := by
    rw [show (26 : ℕ) ^ 16 = (26 ^ 8) ^ 2 by ring, Nat.pow_mod, h8]
  have h19p : 26 ^ 19 % 162 = 26 := by
    rw [show (26 : ℕ) ^ 19 = 26 ^ 16 * (26 ^ 2 * 26) by ring, Nat.mul_mod, h16,
        Nat.mul_mod (26 ^ 2), h2]
  rw [show (2 : ℕ) ^ 171 = (2 ^ 9) ^ 19 by ring, Nat.pow_mod, h9, h19p]

private lemma a_6_mod_18 : a 6 % 18 = 3 := by
  have ha6_eq : a 6 = (2 ^ 171 + 1) / 9 := by
    have hstep : a 6 = (2 ^ a 5 + 1) / a 4 := a.eq_4 3
    rw [hstep, a_5, a_4]
  rw [ha6_eq]
  have hmod : (2 ^ 171 + 1) % 162 = 27 := by
    rw [Nat.add_mod, pow_two_171_mod_162]
  have hq := Nat.div_add_mod (2 ^ 171 + 1) 162
  omega

private lemma not_dvd_nineteen_of_mod_18 {x : ℕ} (hx : x % 18 = 3) : ¬ 19 ∣ 2 ^ x + 1 := by
  intro h19
  have hpow19 : (2 ^ x + 1) % 19 = 9 := by
    have hdecomp : x = 18 * (x / 18) + 3 := by omega
    rw [hdecomp, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    have h2_18 : 2 ^ 18 % 19 = 1 := by decide
    rw [h2_18, one_pow]
    decide
  have h0 : (2 ^ x + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h19
  exact absurd (hpow19.symm.trans h0) (by decide)

set_option linter.style.formal_proof_palomar false in
/--
Are all terms integers?

No. Exact divisibility first fails at $n = 7$; the corresponding rational term has reduced
denominator $19$.
-/
@[category research solved, question, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a078590-counterexample/blob/3bdf1cee8e7e4cbc4fe83354e4be8ca1eee46de3/lean/OeisA78590CounterexampleFC.lean#L55-L61"]
theorem conjecture :
    ¬ ∀ n : ℕ, 3 ≤ n → a (n - 2) ∣ 2 ^ a (n - 1) + 1 := by
  intro h
  have h7 := h 7 (by decide)
  have hsub1 : (7 - 2 : ℕ) = 5 := rfl
  have hsub2 : (7 - 1 : ℕ) = 6 := rfl
  rw [hsub1, hsub2, a_5] at h7
  have h19 : 19 ∣ 2 ^ a 6 + 1 := dvd_trans (by decide : 19 ∣ 171) h7
  exact not_dvd_nineteen_of_mod_18 a_6_mod_18 h19

end OeisA78590
