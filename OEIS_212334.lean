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
# Balanced walks on a 4-dimensional cubic lattice with neighbor steps

The sequence $a(n)$ counts the words over a $4$-ary alphabet (either empty or starting with the
first letter) in which each letter occurs $n$ times and adjacent letters are equal or adjacent in
the alphabet. Equivalently,
$$a(n) = \sum_{k=0}^{n-1} \binom{n}{k} \binom{n-1}{k} \binom{n+k-1}{k}^2$$
for $n \ge 1$ and $a(0) = 1$.

*References:*
- [A212334](https://oeis.org/A212334)
-/

@[expose] public section

namespace OeisA212334

/-- Number of words over a $4$-ary alphabet where each letter occurs $n$ times and adjacent
letters are equal or neighbors, given by
$a(n) = \sum_{k=0}^{n-1} \binom{n}{k} \binom{n-1}{k} \binom{n+k-1}{k}^2$ for $n \ge 1$ and
$a(0) = 1$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    ∑ k ∈ Finset.range n, n.choose k * (n - 1).choose k * (n + k - 1).choose k ^ 2

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 9 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 163 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3593 := by decide

@[category API, AMS 11]
private lemma zmod_mul_p_eq_zero_of_cast_eq_zero {p : ℕ} (hp : 0 < p) (x : ZMod (p ^ 2))
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hcast : ((x.val : ℕ) : ZMod (p ^ 2)) = x := ZMod.natCast_zmod_val x
  have hdvd : p ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hval : (x.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x := by
      rw [← map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)), hcast]
    rw [hval, hx]
  obtain ⟨m, hm⟩ := hdvd
  rw [← hcast, hm]
  push_cast
  have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ 2)
  calc (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)))
      = (p : ZMod (p ^ 2)) ^ 2 * (m : ZMod (p ^ 2)) := by ring
    _ = 0 := by rw [hp2, zero_mul]

@[category API, AMS 11]
private lemma isUnit_natCast_zmod_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    IsUnit (k : ZMod (p ^ 2)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkp)).symm).pow_right 2

@[category API, AMS 11]
private lemma choose_prod_mod_sq {p : ℕ} (hp : p.Prime) :
    ∀ j < p, (((p - 1).choose j * (p + j).choose j : ℕ) : ZMod (p ^ 2)) =
      (-1 : ZMod (p ^ 2)) ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hjp
    have h1 : (p - 1).choose (j + 1) * (j + 1) = (p - 1).choose j * (p - (j + 1)) := by
      have h := Nat.choose_succ_right_eq (p - 1) j
      have hsub : p - 1 - j = p - (j + 1) := by omega
      rwa [hsub] at h
    have h2 : (p + j + 1).choose (j + 1) * (j + 1) = (p + j + 1) * (p + j).choose j := by
      have h := Nat.add_one_mul_choose_eq (p + j) j
      linarith
    have hmul_nat :
        ((j + 1) ^ 2) * ((p - 1).choose (j + 1) * (p + (j + 1)).choose (j + 1)) =
          ((p - (j + 1)) * (p + (j + 1))) * ((p - 1).choose j * (p + j).choose j) := by
      have h2' : (p + (j + 1)).choose (j + 1) * (j + 1) = (p + (j + 1)) * (p + j).choose j := by
        simpa [Nat.add_assoc] using h2
      calc ((j + 1) ^ 2) * ((p - 1).choose (j + 1) * (p + (j + 1)).choose (j + 1))
          = ((p - 1).choose (j + 1) * (j + 1)) * ((p + (j + 1)).choose (j + 1) * (j + 1)) := by ring
        _ = ((p - 1).choose j * (p - (j + 1))) * ((p + (j + 1)) * (p + j).choose j) := by
            rw [h1, h2']
        _ = ((p - (j + 1)) * (p + (j + 1))) * ((p - 1).choose j * (p + j).choose j) := by ring
    have hmul_zmod := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hmul_nat
    push_cast at hmul_zmod
    rw [Nat.cast_sub (by omega : j + 1 ≤ p)] at hmul_zmod
    push_cast at hmul_zmod
    have hih := ih (by omega)
    push_cast at hih
    rw [hih] at hmul_zmod
    have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
      exact_mod_cast ZMod.natCast_self (p ^ 2)
    have hdiff : ((p : ZMod (p ^ 2)) - ((j : ZMod (p ^ 2)) + 1)) *
        ((p : ZMod (p ^ 2)) + ((j : ZMod (p ^ 2)) + 1)) = -(((j : ZMod (p ^ 2)) + 1) ^ 2) := by
      calc ((p : ZMod (p ^ 2)) - ((j : ZMod (p ^ 2)) + 1)) *
            ((p : ZMod (p ^ 2)) + ((j : ZMod (p ^ 2)) + 1))
          = (p : ZMod (p ^ 2)) ^ 2 - ((j : ZMod (p ^ 2)) + 1) ^ 2 := by ring
        _ = -(((j : ZMod (p ^ 2)) + 1) ^ 2) := by rw [hp2, zero_sub]
    rw [hdiff] at hmul_zmod
    have hunit : IsUnit (((j + 1 : ℕ) : ZMod (p ^ 2)) ^ 2) :=
      (isUnit_natCast_zmod_sq hp (by omega) hjp).pow 2
    push_cast at hunit
    apply hunit.mul_left_cancel
    push_cast
    rw [hmul_zmod]
    ring

@[category API, AMS 11]
private lemma sum_inv_pow_four_zmod_p {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹ ^ 4) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hg4_ne : (g : ZMod p) ^ 4 ≠ 1 := by
    intro h
    have hunit : g ^ 4 = 1 := Units.ext (by simpa using h)
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hunit
    have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hsum_eq : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹ ^ 4) =
      ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ 4 := by
    symm
    refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => ((x⁻¹ : (ZMod p)ˣ) : ZMod p).val) ?_ ?_ ?_ ?_
    · intro x _
      rw [Finset.mem_Ico]
      have hne : ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
      have hpos : 0 < ((x⁻¹ : (ZMod p)ˣ) : ZMod p).val :=
        Nat.pos_of_ne_zero (fun h0 => hne ((ZMod.val_eq_zero _).mp h0))
      exact ⟨hpos, ZMod.val_lt _⟩
    · intro x₁ _ x₂ _ h
      have hcast : ((x₁⁻¹ : (ZMod p)ˣ) : ZMod p) = ((x₂⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        rw [← ZMod.natCast_zmod_val ((x₁⁻¹ : (ZMod p)ˣ) : ZMod p),
            ← ZMod.natCast_zmod_val ((x₂⁻¹ : (ZMod p)ˣ) : ZMod p), h]
      exact inv_injective (Units.ext hcast)
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hne : (k : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) hk.2 hdvd
      refine ⟨(Units.mk0 (k : ZMod p) hne)⁻¹, Finset.mem_univ _, ?_⟩
      simp [ZMod.val_natCast_of_lt hk.2]
    · intro x _
      rw [ZMod.natCast_zmod_val, Units.val_inv_eq_inv_val, inv_inv]
  rw [hsum_eq]
  set S := ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ 4
  have hmul : (g : ZMod p) ^ 4 * S = S := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => g * x) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun y _ => ⟨g⁻¹ * y, Finset.mem_univ _, by simp⟩) ?_
    intro x _
    simp [mul_pow]
  have hsub : ((g : ZMod p) ^ 4 - 1) * S = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg4_ne)

@[category API, AMS 11]
private lemma sum_p_mul_inv_pow_four_zmod_sq {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ ^ 4) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Finset.mul_sum]
  apply zmod_mul_p_eq_zero_of_cast_eq_zero hp.pos
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.Ico 1 p,
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ((k : ZMod (p ^ 2))⁻¹ ^ 4) =
        ((k : ZMod p)⁻¹ ^ 4) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [map_pow]
    congr 1
    have hu : IsUnit (k : ZMod (p ^ 2)) := isUnit_natCast_zmod_sq hp hk.1 hk.2
    have hmul : (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    have hmap := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) hmul
    rw [map_mul, map_one, map_natCast] at hmap
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk.2 ((ZMod.natCast_eq_zero_iff k p).mp h0)
    exact mul_left_cancel₀ hk_ne (by rw [hmap, mul_inv_cancel₀ hk_ne])
  rw [Finset.sum_congr rfl hterm]
  exact sum_inv_pow_four_zmod_p hp7

@[category API, AMS 11]
private lemma sum_inv_pow_three_zmod_sq {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹ ^ 3) = 0 := by
  set S₃ := ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹ ^ 3)
  have hrefl : S₃ = ∑ k ∈ Finset.Ico 1 p, (((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3) := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨p - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Ico] at hk; congr 3; omega
  have h2S : (2 : ZMod (p ^ 2)) * S₃ =
      ∑ k ∈ Finset.Ico 1 p, (((k : ZMod (p ^ 2))⁻¹ ^ 3) + (((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3)) := by
    rw [two_mul, Finset.sum_add_distrib]
    exact congrArg (S₃ + ·) hrefl
  have hpair : ∀ k ∈ Finset.Ico 1 p,
      ((k : ZMod (p ^ 2))⁻¹ ^ 3) + (((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3) =
        (-3 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ ^ 4) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hu_k : IsUnit (k : ZMod (p ^ 2)) := isUnit_natCast_zmod_sq hp hk.1 hk.2
    have hu_pk : IsUnit ((p - k : ℕ) : ZMod (p ^ 2)) :=
      isUnit_natCast_zmod_sq hp (by omega) (by omega)
    have hk_inv : (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu_k
    have hpk_inv : ((p - k : ℕ) : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hu_pk
    have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
      exact_mod_cast ZMod.natCast_self (p ^ 2)
    have hpk_cast : ((p - k : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2)) :=
      Nat.cast_sub (by omega)
    have hsum_cubes : (k : ZMod (p ^ 2)) ^ 3 + ((p - k : ℕ) : ZMod (p ^ 2)) ^ 3 =
        3 * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 2 := by
      rw [hpk_cast]
      calc (k : ZMod (p ^ 2)) ^ 3 + ((p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2))) ^ 3
          = (p : ZMod (p ^ 2)) ^ 2 * ((p : ZMod (p ^ 2)) - 3 * (k : ZMod (p ^ 2))) +
              3 * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 2 := by ring
        _ = 3 * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 2 := by rw [hp2, zero_mul, zero_add]
    have hp_swap : (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ =
        (p : ZMod (p ^ 2)) * (-(k : ZMod (p ^ 2))⁻¹) := by
      rw [← sub_eq_zero, ← mul_sub]
      apply zmod_mul_p_eq_zero_of_cast_eq_zero hp.pos
      have : Fact p.Prime := ⟨hp⟩
      set φ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      have h1 : φ ((p - k : ℕ) : ZMod (p ^ 2)) * φ (((p - k : ℕ) : ZMod (p ^ 2))⁻¹) = 1 := by
        rw [← map_mul, hpk_inv, map_one]
      have h2 : φ (k : ZMod (p ^ 2)) * φ ((k : ZMod (p ^ 2))⁻¹) = 1 := by
        rw [← map_mul, hk_inv, map_one]
      have h3 : φ ((p - k : ℕ) : ZMod (p ^ 2)) = -φ (k : ZMod (p ^ 2)) := by
        rw [hpk_cast, map_sub, map_natCast, ZMod.natCast_self, zero_sub]
      have hk_ne : φ (k : ZMod (p ^ 2)) ≠ 0 := by
        rw [map_natCast]
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) hk.2 ((ZMod.natCast_eq_zero_iff k p).mp h0)
      rw [map_sub, map_neg, sub_neg_eq_add]
      apply mul_left_cancel₀ hk_ne
      rw [mul_zero, mul_add, h2]
      have h1' : -(φ (k : ZMod (p ^ 2)) * φ (((p - k : ℕ) : ZMod (p ^ 2))⁻¹)) = 1 := by
        rw [← neg_mul, ← h3, h1]
      linear_combination -h1'
    have hp_swap3 : (p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3 =
        (p : ZMod (p ^ 2)) * (-(k : ZMod (p ^ 2))⁻¹ ^ 3) := by
      have step : ∀ a b : ZMod (p ^ 2), (p : ZMod (p ^ 2)) * a = (p : ZMod (p ^ 2)) * b →
          (p : ZMod (p ^ 2)) * a ^ 3 = (p : ZMod (p ^ 2)) * b ^ 3 := by
        intro a b hab
        calc (p : ZMod (p ^ 2)) * a ^ 3 = ((p : ZMod (p ^ 2)) * a) * a ^ 2 := by ring
          _ = ((p : ZMod (p ^ 2)) * b) * a ^ 2 := by rw [hab]
          _ = ((p : ZMod (p ^ 2)) * a) * (a * b) := by ring
          _ = ((p : ZMod (p ^ 2)) * b) * (a * b) := by rw [hab]
          _ = ((p : ZMod (p ^ 2)) * a) * b ^ 2 := by ring
          _ = ((p : ZMod (p ^ 2)) * b) * b ^ 2 := by rw [hab]
          _ = (p : ZMod (p ^ 2)) * b ^ 3 := by ring
      have h3 : (-(k : ZMod (p ^ 2))⁻¹) ^ 3 = -(k : ZMod (p ^ 2))⁻¹ ^ 3 := by ring
      simpa [h3] using step _ _ hp_swap
    have hfactor : ((k : ZMod (p ^ 2))⁻¹ ^ 3) + (((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3) =
        ((k : ZMod (p ^ 2)) ^ 3 + ((p - k : ℕ) : ZMod (p ^ 2)) ^ 3) *
          ((k : ZMod (p ^ 2))⁻¹ ^ 3 * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3) := by
      have h1' : (k : ZMod (p ^ 2)) ^ 3 * (k : ZMod (p ^ 2))⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, hk_inv, one_pow]
      have h2' : ((p - k : ℕ) : ZMod (p ^ 2)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, hpk_inv, one_pow]
      calc ((k : ZMod (p ^ 2))⁻¹ ^ 3) + (((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3)
          = 1 * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3 + 1 * (k : ZMod (p ^ 2))⁻¹ ^ 3 := by ring
        _ = ((k : ZMod (p ^ 2)) ^ 3 * (k : ZMod (p ^ 2))⁻¹ ^ 3) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3 +
            (((p - k : ℕ) : ZMod (p ^ 2)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3) *
              (k : ZMod (p ^ 2))⁻¹ ^ 3 := by rw [h1', h2']
        _ = ((k : ZMod (p ^ 2)) ^ 3 + ((p - k : ℕ) : ZMod (p ^ 2)) ^ 3) *
              ((k : ZMod (p ^ 2))⁻¹ ^ 3 * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3) := by ring
    rw [hfactor, hsum_cubes]
    have hsq_cancel : (k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2))⁻¹ ^ 3 = (k : ZMod (p ^ 2))⁻¹ := by
      calc (k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2))⁻¹ ^ 3
          = ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) ^ 2 * (k : ZMod (p ^ 2))⁻¹ := by ring
        _ = (k : ZMod (p ^ 2))⁻¹ := by rw [hk_inv, one_pow, one_mul]
    calc 3 * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 2 *
          ((k : ZMod (p ^ 2))⁻¹ ^ 3 * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3)
        = 3 * ((k : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2))⁻¹ ^ 3) *
            ((p : ZMod (p ^ 2)) * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ ^ 3) := by ring
      _ = 3 * (k : ZMod (p ^ 2))⁻¹ * ((p : ZMod (p ^ 2)) * (-(k : ZMod (p ^ 2))⁻¹ ^ 3)) := by
          rw [hsq_cancel, hp_swap3]
      _ = (-3 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ ^ 4) := by ring
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, sum_p_mul_inv_pow_four_zmod_sq hp hp7,
    mul_zero] at h2S
  have hu2 : IsUnit (2 : ZMod (p ^ 2)) :=
    by simpa using isUnit_natCast_zmod_sq (k := 2) hp (by omega) (by omega)
  exact hu2.mul_left_cancel (by simpa using h2S)

/--
"It appears that for primes $p \ge 5$, $a(p) \equiv 1 \pmod{p^5}$."
- _Peter Bala_, Dec 12 2021
-/
@[category research solved, AMS 11]
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    a p % (p ^ 5) = 1 := by
  by_cases hp_eq5 : p = 5
  · subst hp_eq5; decide
  have hp7 : 7 ≤ p := by
    have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
    omega
  have ha_split : a p = 1 + ∑ k ∈ Finset.Ico 1 p,
      p.choose k * (p - 1).choose k * (p + k - 1).choose k ^ 2 := by
    unfold a
    rw [if_neg hp.ne_zero]
    rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
    rw [Finset.sum_insert (by simp)]
    simp
  let term (k : ℕ) : ℕ := (p.choose k / p) * (p - 1).choose k * ((p + k - 1).choose k / p) ^ 2
  have hterm_mul : ∀ k ∈ Finset.Ico 1 p,
      p.choose k * (p - 1).choose k * (p + k - 1).choose k ^ 2 = p ^ 3 * term k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hcop : Nat.Coprime p k :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk.2)
    have hd1 : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk.2
    have hmul2 : (p + k - 1).choose k * k = (p + k - 1).choose (k - 1) * p := by
      have h := Nat.choose_succ_right_eq (p + k - 1) (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      have hsub : p + k - 1 - (k - 1) = p := by omega
      rw [hk1, hsub] at h
      exact h
    have hd2 : p ∣ (p + k - 1).choose k := by
      apply hcop.dvd_of_dvd_mul_right
      exact ⟨(p + k - 1).choose (k - 1), by linarith⟩
    have hc1 : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hd1
    have hc2 : p * ((p + k - 1).choose k / p) = (p + k - 1).choose k := Nat.mul_div_cancel' hd2
    dsimp only [term]
    calc p.choose k * (p - 1).choose k * (p + k - 1).choose k ^ 2
        = (p * (p.choose k / p)) * (p - 1).choose k * (p * ((p + k - 1).choose k / p)) ^ 2 := by
            rw [hc1, hc2]
      _ = p ^ 3 * ((p.choose k / p) * (p - 1).choose k * ((p + k - 1).choose k / p) ^ 2) := by ring
  have hterm_zmod : ∀ k ∈ Finset.Ico 1 p,
      (term k : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ ^ 4 - (k : ZMod (p ^ 2))⁻¹ ^ 3 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hcop : Nat.Coprime p k :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk.2)
    have hd1 : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk.2
    have hmul1 : p * (p - 1).choose (k - 1) = p.choose k * k := by
      have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      have hp1 : p - 1 + 1 = p := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hp1, hk1] at h
      linarith
    have hc1_k : k * (p.choose k / p) = (p - 1).choose (k - 1) := by
      have hc1 : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hd1
      have : p * (k * (p.choose k / p)) = p * (p - 1).choose (k - 1) := by
        calc p * (k * (p.choose k / p)) = (p * (p.choose k / p)) * k := by ring
          _ = p.choose k * k := by rw [hc1]
          _ = p * (p - 1).choose (k - 1) := hmul1.symm
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hmul2 : (p + k - 1).choose k * k = (p + k - 1).choose (k - 1) * p := by
      have h := Nat.choose_succ_right_eq (p + k - 1) (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      have hsub : p + k - 1 - (k - 1) = p := by omega
      rw [hk1, hsub] at h
      exact h
    have hd2 : p ∣ (p + k - 1).choose k := by
      apply hcop.dvd_of_dvd_mul_right
      exact ⟨(p + k - 1).choose (k - 1), by linarith⟩
    have hc2_k : k * ((p + k - 1).choose k / p) = (p + (k - 1)).choose (k - 1) := by
      have hc2 : p * ((p + k - 1).choose k / p) = (p + k - 1).choose k := Nat.mul_div_cancel' hd2
      have hadd : p + k - 1 = p + (k - 1) := by omega
      have : p * (k * ((p + k - 1).choose k / p)) = p * (p + (k - 1)).choose (k - 1) := by
        calc p * (k * ((p + k - 1).choose k / p)) = (p * ((p + k - 1).choose k / p)) * k := by ring
          _ = (p + k - 1).choose k * k := by rw [hc2]
          _ = (p + k - 1).choose (k - 1) * p := hmul2
          _ = p * (p + (k - 1)).choose (k - 1) := by rw [hadd, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hc3_k : k * (p - 1).choose k = (p - k) * (p - 1).choose (k - 1) := by
      have h := Nat.choose_succ_right_eq (p - 1) (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      have hsub : p - 1 - (k - 1) = p - k := by omega
      rw [hk1, hsub] at h
      linarith
    have hk4_term : k ^ 4 * term k =
        (p - k) * ((p - 1).choose (k - 1) * (p + (k - 1)).choose (k - 1)) ^ 2 := by
      dsimp only [term]
      calc k ^ 4 * ((p.choose k / p) * (p - 1).choose k * ((p + k - 1).choose k / p) ^ 2)
          = (k * (p.choose k / p)) * (k * (p - 1).choose k) *
              (k * ((p + k - 1).choose k / p)) ^ 2 := by ring
        _ = (p - 1).choose (k - 1) * ((p - k) * (p - 1).choose (k - 1)) *
              (p + (k - 1)).choose (k - 1) ^ 2 := by rw [hc1_k, hc3_k, hc2_k]
        _ = (p - k) * ((p - 1).choose (k - 1) * (p + (k - 1)).choose (k - 1)) ^ 2 := by ring
    have hcast := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hk4_term
    push_cast at hcast
    rw [Nat.cast_sub (by omega : k ≤ p)] at hcast
    have hprod := choose_prod_mod_sq hp (k - 1) (by omega)
    push_cast at hprod
    rw [hprod] at hcast
    have hsq1 : ((-1 : ZMod (p ^ 2)) ^ (k - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hsq1, mul_one] at hcast
    have hu : IsUnit (k : ZMod (p ^ 2)) := isUnit_natCast_zmod_sq hp hk.1 hk.2
    have hkinv : (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    have h4 : (k : ZMod (p ^ 2)) ^ 4 * (k : ZMod (p ^ 2))⁻¹ ^ 4 = 1 := by
      rw [← mul_pow, hkinv, one_pow]
    calc (term k : ZMod (p ^ 2))
        = 1 * (term k : ZMod (p ^ 2)) := (one_mul _).symm
      _ = ((k : ZMod (p ^ 2)) ^ 4 * (k : ZMod (p ^ 2))⁻¹ ^ 4) * (term k : ZMod (p ^ 2)) := by
          rw [h4]
      _ = ((k : ZMod (p ^ 2)) ^ 4 * (term k : ZMod (p ^ 2))) * (k : ZMod (p ^ 2))⁻¹ ^ 4 := by ring
      _ = ((p : ZMod (p ^ 2)) - (k : ZMod (p ^ 2))) * (k : ZMod (p ^ 2))⁻¹ ^ 4 := by rw [hcast]
      _ = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ ^ 4 -
            ((k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹) * (k : ZMod (p ^ 2))⁻¹ ^ 3 := by ring
      _ = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ ^ 4 - (k : ZMod (p ^ 2))⁻¹ ^ 3 := by
          rw [hkinv, one_mul]
  have hsum_zero : ((∑ k ∈ Finset.Ico 1 p, term k : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    rw [Finset.sum_congr rfl hterm_zmod, Finset.sum_sub_distrib,
      sum_p_mul_inv_pow_four_zmod_sq hp hp7, sum_inv_pow_three_zmod_sq hp hp7, sub_self]
  have hdvd_p2 : p ^ 2 ∣ ∑ k ∈ Finset.Ico 1 p, term k :=
    (ZMod.natCast_eq_zero_iff _ _).mp hsum_zero
  obtain ⟨q, hq⟩ := hdvd_p2
  have ha_eq : a p = 1 + p ^ 5 * q := by
    rw [ha_split, Finset.sum_congr rfl hterm_mul, ← Finset.mul_sum, hq]
    ring
  rw [ha_eq, Nat.add_mul_mod_self_left]
  have h1lt : 1 < p ^ 5 := one_lt_pow₀ hp.one_lt (by decide)
  exact Nat.mod_eq_of_lt h1lt

/--
"Conjecture: for $r \ge 2$, and all primes $p \ge 5$,
$a(p^r) \equiv a(p^{r-1}) \pmod{p^{3r+3}}$."
- _Peter Bala_, Oct 13 2022
-/
@[category research open, AMS 11]
theorem conjecture_2 (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr2 : 2 ≤ r) :
    a (p ^ r) % (p ^ (3 * r + 3)) = a (p ^ (r - 1)) % (p ^ (3 * r + 3)) := by
  sorry

end OeisA212334
