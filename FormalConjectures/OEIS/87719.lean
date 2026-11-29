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
# Conjectures associated with A087719

Define $\varsigma(n)$ the smallest prime factor of $n$ (`Nat.minFac`). Let $a_n$ be the least
number such that the count of numbers $k \le a_n$ with $k > \varsigma(k)^n$ exceeds the count
of numbers with $k \le \varsigma(k)^n$.

The conjecture states that $a_n = 3^n + 3 \cdot 2^n + 6$ for $n \ge 1$.

*References:*
- [A087719](https://oeis.org/A087719)
-/

@[expose] public section

namespace OeisA87719

open Nat

/-- Count of numbers k in {1, ..., m} where k > (minFac k)^n. -/
def countExceeding (n m : ℕ) : ℕ :=
  (Finset.Icc 1 m).filter (fun k => k > k.minFac ^ n) |>.card

/-- Count of numbers k in {1, ..., m} where k ≤ (minFac k)^n. -/
def countNotExceeding (n m : ℕ) : ℕ :=
  (Finset.Icc 1 m).filter (fun k => k ≤ k.minFac ^ n) |>.card

/-- There exists m such that countExceeding n m > countNotExceeding n m. -/
@[category textbook, AMS 11]
theorem a_exists (n : ℕ) : ∃ m, countExceeding n m > countNotExceeding n m := by
  -- Take `m = 6 * (3 ^ n + 1)`. A number `k > 3 ^ n` that is divisible by `2` or `3` exceeds
  -- `minFac k ^ n`. So a number that does not exceed is at most `3 ^ n` or coprime to `6`.
  set M := 3 ^ n + 1 with hM
  refine ⟨6 * M, ?_⟩
  have hpart : countExceeding n (6 * M) + countNotExceeding n (6 * M) = 6 * M := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (6 * M))
      (fun k => k > k.minFac ^ n)
    simpa [countExceeding, countNotExceeding, not_lt] using this
  have hsub : (Finset.Icc 1 (6 * M)).filter (fun k => k ≤ k.minFac ^ n) ⊆
      Finset.Icc 1 (3 ^ n) ∪ ((Finset.range M).image (fun j => 6 * j + 1) ∪
        (Finset.range M).image (fun j => 6 * j + 5)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1a, hk1b⟩ := Finset.mem_Icc.mp hk1
    by_cases hle : k ≤ 3 ^ n
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hk1a, hle⟩)
    · refine Finset.mem_union_right _ ?_
      have h23 := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) n
      have h2 : ¬ 2 ∣ k := fun h => by
        have := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (le_refl 2) h) n
        omega
      have h3 : ¬ 3 ∣ k := fun h => by
        have := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (show 2 ≤ 3 by norm_num) h) n
        omega
      have hmod : k % 6 = 1 ∨ k % 6 = 5 := by omega
      rcases hmod with h | h
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k / 6, Finset.mem_range.mpr (by omega), by omega⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k / 6, Finset.mem_range.mpr (by omega), by omega⟩)
  have hcard : countNotExceeding n (6 * M) ≤ 3 ^ n + (M + M) := by
    unfold countNotExceeding
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add (by simp) ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  omega

/-- The sequence a(n): least m such that countExceeding n m > countNotExceeding n m. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.find (a_exists n)

/-- a(1) = 15. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 15 := by
  rw [a, Nat.find_eq_iff]
  refine ⟨by decide +native, ?_⟩
  intro m hm
  interval_cases m <;> decide +native

/-- a(2) = 27. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 27 := by
  rw [a, Nat.find_eq_iff]
  refine ⟨by decide +native, ?_⟩
  intro m hm
  interval_cases m <;> decide +native

/-- a(3) = 57. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 57 := by
  rw [a, Nat.find_eq_iff]
  refine ⟨by decide +native, ?_⟩
  intro m hm
  interval_cases m <;> decide +native

private lemma bound_lt_five_pow {n : ℕ} (hn : 3 ≤ n) :
    3 ^ n + 3 * 2 ^ n + 6 < 5 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 3 ^ (k + 1) + 3 * 2 ^ (k + 1) + 6 ≤ 5 * (3 ^ k + 3 * 2 ^ k + 6) := by
      rw [pow_succ, pow_succ]
      omega
    have h2 : 5 * (3 ^ k + 3 * 2 ^ k + 6) < 5 * 5 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
    rw [pow_succ'] at *
    omega

private lemma three_pow_mod_six {n : ℕ} (hn : 1 ≤ n) : 3 ^ n % 6 = 3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private lemma countExceeding_eq {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 3 ^ n + 3 * 2 ^ n + 6) :
    countExceeding n m = (m / 2 - 2 ^ (n - 1)) + ((m + 3) / 6 - (3 ^ n + 3) / 6) := by
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have h3mod : 3 ^ n % 6 = 3 := three_pow_mod_six (by omega)
  have h23 : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
  let E2 := (Finset.Icc 1 m).filter (fun k => 2 ∣ k ∧ k > 2 ^ n)
  let E3 := (Finset.Icc 1 m).filter (fun k => ¬ 2 ∣ k ∧ 3 ∣ k ∧ k > 3 ^ n)
  have hdisj : Disjoint E2 E3 := by
    rw [Finset.disjoint_filter]
    intro k _ h2 h3
    exact h3.1 h2.1
  have hunion : (Finset.Icc 1 m).filter (fun k => k > k.minFac ^ n) = E2 ∪ E3 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, E2, E3]
    constructor
    · rintro ⟨hk, hgt⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq : k = 1 := by omega
        subst hk_eq
        simp at hgt
      have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
      have hp_lt5 : k.minFac < 5 := by
        by_contra hge
        push Not at hge
        have hpow5 : 5 ^ n ≤ k.minFac ^ n := Nat.pow_le_pow_left hge n
        by_cases hn3 : 3 ≤ n
        · have h5 := bound_lt_five_pow hn3; omega
        · have hn2 : n = 2 := by omega
          subst hn2
          have hk26 : k = 26 ∨ k = 27 := by omega
          rcases hk26 with rfl | rfl
          · have : Nat.minFac 26 ≤ 2 := Nat.minFac_le_of_dvd (by decide) (by decide)
            omega
          · have : Nat.minFac 27 ≤ 3 := Nat.minFac_le_of_dvd (by decide) (by decide)
            omega
      have hp2 : 2 ≤ k.minFac := hp.two_le
      interval_cases hmf : k.minFac
      · left
        refine ⟨hk, ?_, by simpa [hmf] using hgt⟩
        rw [← hmf]
        exact Nat.minFac_dvd k
      · right
        refine ⟨hk, ?_, ?_, by simpa [hmf] using hgt⟩
        · intro h2
          have := Nat.minFac_le_of_dvd (le_refl 2) h2
          omega
        · rw [← hmf]
          exact Nat.minFac_dvd k
      · exact absurd hp (by norm_num)
    · rintro (⟨hk, h2, hgt⟩ | ⟨hk, hn2, h3, hgt⟩)
      · refine ⟨hk, ?_⟩
        have hle : k.minFac ≤ 2 := Nat.minFac_le_of_dvd (le_refl 2) h2
        have := Nat.pow_le_pow_left hle n
        omega
      · refine ⟨hk, ?_⟩
        have hle : k.minFac ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) h3
        have := Nat.pow_le_pow_left hle n
        omega
  have hE2_card : E2.card = m / 2 - 2 ^ (n - 1) := by
    have hE2_eq : E2 = (Finset.Ioc (2 ^ (n - 1)) (m / 2)).image (fun j => 2 * j) := by
      ext k
      simp only [E2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hk1, hkm⟩, ⟨j, rfl⟩, hgt⟩
        exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩, by omega⟩
    rw [hE2_eq, Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Ioc]
  have hE3_card : E3.card = (m + 3) / 6 - (3 ^ n + 3) / 6 := by
    have hE3_eq : E3 = (Finset.Ico ((3 ^ n + 3) / 6) ((m + 3) / 6)).image (fun j => 6 * j + 3) := by
      ext k
      simp only [E3, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hk1, hkm⟩, hn2, h3, hgt⟩
        refine ⟨k / 6, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega, ⟨2 * j + 1, by ring⟩, by omega⟩
    rw [hE3_eq, Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Ico]
  unfold countExceeding
  rw [hunion, Finset.card_union_of_disjoint hdisj, hE2_card, hE3_card]

private lemma minFac_lt_iff_not_prime {k : ℕ} (hk : 1 ≤ k) :
    k > k.minFac ^ 1 ↔ (2 ≤ k ∧ ¬ k.Prime) := by
  rw [pow_one]
  constructor
  · intro h
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp at h
    refine ⟨hk2, fun hp => ?_⟩
    rw [hp.minFac_eq] at h; omega
  · rintro ⟨hk2, hnp⟩
    have hle : k.minFac ≤ k := Nat.minFac_le (by omega)
    have hne : k.minFac ≠ k := fun h => hnp (h ▸ Nat.minFac_prime (by omega))
    omega

private lemma a_1_pure : a 1 = 15 := by
  have hpart : ∀ m, countExceeding 1 m + countNotExceeding 1 m = m := fun m => by
    have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 m)
      (fun k => k > k.minFac ^ 1)
    simpa [countExceeding, countNotExceeding, not_lt] using this
  have hce : ∀ m, countExceeding 1 m =
      ((Finset.Icc 1 m).filter (fun k => 2 ≤ k ∧ ¬ k.Prime)).card := fun m => by
    unfold countExceeding
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact and_congr_right fun hk => minFac_lt_iff_not_prime hk.1
  rw [a, Nat.find_eq_iff]
  constructor
  · have hp := hpart 15
    have h8 : countExceeding 1 15 = 8 := by rw [hce]; decide
    omega
  · intro m hm
    have hp := hpart m
    have hle : countExceeding 1 m * 2 ≤ m := by
      rw [hce]
      interval_cases m <;> decide
    omega

/-- We have the following formula: $a(n) = 3^n + 3 * 2^n + 6$ for $n \geq 1$. -/
@[category textbook, AMS 11,
  formal_proof using formal_conjectures at
    "https://github.com/google-deepmind/formal-conjectures/blob/7a286754f623759d69a3dd18f482c53c1d70959b/FormalConjectures/OEIS/87719.lean#L640"]
theorem a_formula {n : ℕ} (hn : n ≥ 1) : a n = 3 ^ n + 3 * 2 ^ n + 6 := by
  by_cases hn1 : n = 1
  · subst hn1; exact a_1_pure
  have hn2 : 2 ≤ n := by omega
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have h3mod : 3 ^ n % 6 = 3 := three_pow_mod_six (by omega)
  have h23 : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
  have hpart : ∀ m, countExceeding n m + countNotExceeding n m = m := fun m => by
    have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 m)
      (fun k => k > k.minFac ^ n)
    simpa [countExceeding, countNotExceeding, not_lt] using this
  rw [a, Nat.find_eq_iff]
  constructor
  · have hce := countExceeding_eq hn2 (le_refl (3 ^ n + 3 * 2 ^ n + 6))
    have hp := hpart (3 ^ n + 3 * 2 ^ n + 6)
    omega
  · intro m hm
    have hce := countExceeding_eq hn2 (le_of_lt hm)
    have hp := hpart m
    omega

end OeisA87719
