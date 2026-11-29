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
# Primes congruent to $\{3, 5, 6\} \pmod 7$

Primes congruent to $3, 5, \text{ or } 6 \pmod 7$.

*References:*
- [A003625](https://oeis.org/A003625)
-/

@[expose] public section

namespace OeisA3625

/-- A prime $p$ is in A003625 if $p \equiv 3, 5, \text{ or } 6 \pmod 7$. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)

open Polynomial

/-- $3$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_3 : A 3 := by
  unfold A
  decide +native

/-- $5$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_5 : A 5 := by
  unfold A
  decide +native

/-- $13$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_13 : A 13 := by
  unfold A
  decide +native

/-- $17$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_17 : A 17 := by
  unfold A
  decide +native

/-- $19$ is in the sequence A003625. -/
@[category test, AMS 11]
theorem a_19 : A 19 := by
  unfold A
  decide +native

private lemma poly_natDegree (p : ℕ) [Fact p.Prime] :
    (X ^ 2 + X + 2 : (ZMod p)[X]).natDegree = 2 := by
  compute_degree!


private lemma poly_monic (p : ℕ) [Fact p.Prime] :
    (X ^ 2 + X + 2 : (ZMod p)[X]).Monic := by
  monicity!


/-- A degree-2 polynomial over a field is irreducible iff it has no root. -/
private lemma irreducible_iff_no_root (p : ℕ) [Fact p.Prime] :
    Irreducible (X ^ 2 + X + 2 : (ZMod p)[X]) ↔
      ∀ x : ZMod p, x ^ 2 + x + 2 ≠ 0 := by
  have hdeg : (X ^ 2 + X + 2 : (ZMod p)[X]).natDegree = 2 := poly_natDegree p
  have hne : (X ^ 2 + X + 2 : (ZMod p)[X]) ≠ 0 := (poly_monic p).ne_zero
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  simp only [Multiset.eq_zero_iff_forall_notMem, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    eval_add, eval_pow, eval_X, eval_ofNat]


/-- For an odd prime `p`, `x^2 + x + 2 = 0` has a solution in `ZMod p` iff `-7` is a square. -/
private lemma exists_root_iff_isSquare_neg_seven {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ x : ZMod p, x ^ 2 + x + 2 = 0) ↔ IsSquare (-7 : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * x + 1, ?_⟩
    have h4 : (4 : ZMod p) * (x ^ 2 + x + 2) = (2 * x + 1) ^ 2 + 7 := by ring
    rw [hx, mul_zero] at h4
    rw [sq] at h4; linear_combination h4
  · rintro ⟨y, hy⟩
    refine ⟨(y - 1) * (2 : ZMod p)⁻¹, ?_⟩
    have h4ne : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2
    apply mul_left_cancel₀ h4ne
    rw [mul_zero]
    have h2mul : (2 : ZMod p) * ((y - 1) * (2 : ZMod p)⁻¹) = y - 1 := by
      rw [mul_comm (y - 1), ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    calc
      (4 : ZMod p) * (((y - 1) * (2 : ZMod p)⁻¹) ^ 2 + (y - 1) * (2 : ZMod p)⁻¹ + 2)
          = (2 * ((y - 1) * (2 : ZMod p)⁻¹) + 1) ^ 2 + 7 := by ring
      _ = ((y - 1) + 1) ^ 2 + 7 := by rw [h2mul]
      _ = y * y + 7 := by ring
      _ = -7 + 7 := by rw [← hy]
      _ = 0 := by ring


/-- Quadratic reciprocity: for every odd prime `p ≠ 7`, `legendreSym p (-7) = legendreSym 7 p`. -/
private lemma legendreSym_neg_seven {p : ℕ} [Fact p.Prime] [Fact (Nat.Prime 7)] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    legendreSym p (-7 : ℤ) = legendreSym 7 (p : ℤ) := by
  have hmul : legendreSym p (-7 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (7 : ℤ) := by
    rw [show (-7 : ℤ) = (-1) * 7 by ring, legendreSym.mul]
  rw [hmul, legendreSym.at_neg_one hp2]
  have hrec := legendreSym.quadratic_reciprocity hp2 (by decide : (7 : ℕ) ≠ 2) hp7
  have hsign : (-1 : ℤ) ^ (p / 2 * (7 / 2)) = (-1 : ℤ) ^ (p / 2) := by
    have : p / 2 * (7 / 2) = p / 2 + 2 * (p / 2) := by omega
    rw [this, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  have hp7_ne : ((p : ℤ) : ZMod 7) ≠ 0 := by
    intro h
    have hdvd : 7 ∣ p := (ZMod.natCast_eq_zero_iff p 7).mp (by simpa using h)
    exact hp7 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) Fact.out).mp hdvd).symm
  have hsq7 : legendreSym 7 (p : ℤ) ^ 2 = 1 := legendreSym.sq_one 7 hp7_ne
  have h7 : legendreSym p (7 : ℤ) = (-1 : ℤ) ^ (p / 2) * legendreSym 7 (p : ℤ) := by
    rw [hsign] at hrec
    linear_combination legendreSym 7 (p : ℤ) * hrec - legendreSym p (7 : ℤ) * hsq7
  rw [h7]
  have hsq2 : (ZMod.χ₄ (p : ZMod 4) : ℤ) = (-1 : ℤ) ^ (p / 2) := by
    have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · have hp4 : (p : ZMod 4) = 1 := by
        rw [← Nat.mod_add_div p 4, h1]
        push_cast
        change (1 : ZMod 4) + (0 : ZMod 4) * _ = 1
        simp
      rw [hp4]
      have hev : Even (p / 2) := ⟨p / 4, by omega⟩
      rw [hev.neg_one_pow]; decide
    · have hp4 : (p : ZMod 4) = 3 := by
        rw [← Nat.mod_add_div p 4, h3]
        push_cast
        change (3 : ZMod 4) + (0 : ZMod 4) * _ = 3
        simp
      rw [hp4]
      have hodd' : Odd (p / 2) := ⟨p / 4, by omega⟩
      rw [hodd'.neg_one_pow]; decide
  rw [hsq2, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm (p / 2) 2, pow_mul]
  norm_num


/-- `legendreSym 7 p = -1` iff `p % 7 ∈ {3, 5, 6}`. -/
private lemma legendreSym_seven_eq_neg_one_iff [Fact (Nat.Prime 7)] (p : ℕ) :
    legendreSym 7 (p : ℤ) = -1 ↔ p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
  have hleg : legendreSym 7 (p : ℤ) = legendreSym 7 ((p % 7 : ℕ) : ℤ) := by
    rw [legendreSym.mod 7 (p : ℤ), ← Int.natCast_emod]
  rw [hleg]
  have hlt : p % 7 < 7 := Nat.mod_lt p (by decide)
  have hval : ∀ r : ℕ, r < 7 → (legendreSym 7 (r : ℤ) = -1 ↔ r = 3 ∨ r = 5 ∨ r = 6) := by
    intro r hr
    rw [legendreSym.eq_neg_one_iff 7]
    interval_cases r
    · simp only [Nat.cast_zero, Int.cast_zero, IsSquare.zero, not_true_eq_false, false_iff]
      decide
    · simp only [Nat.cast_one, Int.cast_one, IsSquare.one, not_true_eq_false, false_iff]
      decide
    · constructor
      · intro h; exfalso; exact h ⟨3, rfl⟩
      · intro h; rcases h with h | h | h <;> omega
    · constructor
      · intro _; left; rfl
      · intro _ ⟨x, hx⟩; fin_cases x <;> (simp only [Nat.cast_ofNat, Int.cast_ofNat] at hx; cases hx)
    · constructor
      · intro h; exfalso; exact h ⟨2, rfl⟩
      · intro h; rcases h with h | h | h <;> omega
    · constructor
      · intro _; right; left; rfl
      · intro _ ⟨x, hx⟩; fin_cases x <;> (simp only [Nat.cast_ofNat, Int.cast_ofNat] at hx; cases hx)
    · constructor
      · intro _; right; right; rfl
      · intro _ ⟨x, hx⟩; fin_cases x <;> (simp only [Nat.cast_ofNat, Int.cast_ofNat] at hx; cases hx)
  exact hval (p % 7) hlt

set_option linter.style.formal_proof_palomar false in
/--
Conjecture: Represents primes $p$ where the polynomial $x^2 + x + 2$ is irreducible over $\text{GF}(p)$.
- _Federico Provvedi_, Jul 21 2018

Answer: true, the equivalence is classical (complete the square: $4(x^2+x+2) = (2x+1)^2 + 7$,
then use quadratic reciprocity).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a003625-irreducibility/blob/d6c9f90827805142d81eee4e3d9099c8b48cbcc8/lean/OeisA3625FC.lean#L103-L104"]
theorem conjecture (p : ℕ) (hp : p.Prime) :
    A p ↔ Irreducible (X ^ 2 + X + 2 : (ZMod p)[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [irreducible_iff_no_root p]
  by_cases hp2 : p = 2
  · subst hp2
    constructor
    · intro hA; simp [A] at hA
    · intro hno; exact absurd (by rfl : (0 : ZMod 2) ^ 2 + 0 + 2 = 0) (hno 0)
  by_cases hp7 : p = 7
  · subst hp7
    constructor
    · intro hA; simp [A] at hA
    · intro hno; exact absurd (by rfl : (3 : ZMod 7) ^ 2 + 3 + 2 = 0) (hno 3)
  have hne7 : ((-7 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd : (p : ℤ) ∣ -7 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-7) p).mp h
    have hdvd' : p ∣ 7 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    rcases (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hdvd' with rfl
    exact hp7 rfl
  have hno_iff : (∀ x : ZMod p, x ^ 2 + x + 2 ≠ 0) ↔ ¬ IsSquare (-7 : ZMod p) := by
    rw [← not_exists, exists_root_iff_isSquare_neg_seven hp2]
  rw [hno_iff]
  have hsq_iff : ¬ IsSquare ((-7 : ℤ) : ZMod p) ↔ legendreSym p (-7 : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
  simpa [A, hp, legendreSym_neg_seven hp2 hp7, legendreSym_seven_eq_neg_one_iff] using hsq_iff.symm

end OeisA3625
