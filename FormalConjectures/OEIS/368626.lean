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
# A generating function with powers two and three

The sequence consists of the coefficients of
$A(x)=1+x(A(x)^2-A(-x)^2)/2+x(A(x)^3+A(-x)^3)/2$.

*References:*
- [A368626](https://oeis.org/A368626)
- [Li26] Wentao Li, [Generating-function bridge and parity for A368626](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/9d4a205da2a4094800f9c600a7b0b5223eda51ce/proofs/new-proofs/A368626/PROOF.md), 2026.
-/

@[expose] public section

namespace OeisA368626

/-- Coefficients of the square of a power series with coefficient sequence $b$. -/
def conv2 (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), b k * b (n - k)

/-- Coefficients of the cube of a power series with coefficient sequence $b$. -/
def conv3 (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), conv2 b k * b (n - k)

/-- Coefficients of $A(x)=1+x(A(x)^2-A(-x)^2)/2+x(A(x)^3+A(-x)^3)/2$. -/
def a : ℕ → ℕ :=
  Nat.strongRec fun n ih =>
    if n = 0 then 1
    else
      let b : ℕ → ℕ := fun m => if h : m < n then ih m h else 0
      if Even n then conv2 b (n - 1)
      else conv3 b (n - 1)

/-- The coefficient recurrence unfolded at an index. -/
@[category API, AMS 11]
theorem a_eq (n : ℕ) :
    a n = if n = 0 then 1 else
      if Even n then conv2 (fun m => if m < n then a m else 0) (n - 1)
      else conv3 (fun m => if m < n then a m else 0) (n - 1) := by
  rw [a, Nat.strongRec_eq]
  simp only [a, dite_eq_ite]

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  rw [a_eq]
  norm_num

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  rw [a_eq]
  norm_num [conv3, conv2, Finset.sum_range_succ, a_0]

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  rw [a_eq]
  norm_num [conv3, conv2, Finset.sum_range_succ, a_0, a_1]

@[category test, AMS 11]
theorem a_3 : a 3 = 9 := by
  rw [a_eq]
  norm_num [conv3, conv2, Finset.sum_range_succ, a_0, a_1, a_2]

@[category test, AMS 11]
theorem a_4 : a 4 = 22 := by
  rw [a_eq]
  norm_num [conv3, conv2, Finset.sum_range_succ, a_0, a_1, a_2, a_3]

@[category test, AMS 11]
theorem a_5 : a 5 = 138 := by
  rw [a_eq]
  norm_num [conv3, conv2, Finset.sum_range_succ, a_0, a_1, a_2, a_3, a_4]

private lemma conv2_congr {b₁ b₂ : ℕ → ℕ} {m : ℕ} (h : ∀ k ≤ m, b₁ k = b₂ k) :
    conv2 b₁ m = conv2 b₂ m := by
  unfold conv2
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [h k hkm, h (m - k) (Nat.sub_le m k)]

private lemma conv3_congr {b₁ b₂ : ℕ → ℕ} {m : ℕ} (h : ∀ k ≤ m, b₁ k = b₂ k) :
    conv3 b₁ m = conv3 b₂ m := by
  unfold conv3
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [conv2_congr (fun j hj => h j (le_trans hj hkm)), h (m - k) (Nat.sub_le m k)]

private lemma conv2_mod_two (b : ℕ → ℕ) (m : ℕ) :
    conv2 b m % 2 = if m % 2 = 0 then b (m / 2) % 2 else 0 := by
  unfold conv2
  set S := Finset.range (m + 1)
  have hsplit1 : ∑ k ∈ S, b k * b (m - k) =
      (∑ k ∈ S.filter (fun k => 2 * k < m), b k * b (m - k)) +
      (∑ k ∈ S.filter (fun k => ¬ 2 * k < m), b k * b (m - k)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun k => 2 * k < m) _).symm
  have hsplit2 : ∑ k ∈ S.filter (fun k => ¬ 2 * k < m), b k * b (m - k) =
      (∑ k ∈ (S.filter (fun k => ¬ 2 * k < m)).filter (fun k => 2 * k = m), b k * b (m - k)) +
      (∑ k ∈ (S.filter (fun k => ¬ 2 * k < m)).filter (fun k => ¬ 2 * k = m), b k * b (m - k)) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun k => 2 * k = m) _).symm
  have hbij : ∑ k ∈ S.filter (fun k => 2 * k < m), b k * b (m - k) =
      ∑ k ∈ (S.filter (fun k => ¬ 2 * k < m)).filter (fun k => ¬ 2 * k = m), b k * b (m - k) := by
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨m - j, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_range]
      omega
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk
      rw [show m - (m - k) = k by omega, mul_comm]
  rw [hsplit1, hsplit2, ← hbij]
  have hmid : (S.filter (fun k => ¬ 2 * k < m)).filter (fun k => 2 * k = m) =
      if m % 2 = 0 then {m / 2} else ∅ := by
    split_ifs with hm
    · ext k
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    · ext k
      simp [S]
      omega
  rw [hmid]
  split_ifs with hm
  · simp only [Finset.sum_singleton]
    have hsub : m - m / 2 = m / 2 := by omega
    rw [hsub]
    have hsq : (b (m / 2) * b (m / 2)) % 2 = b (m / 2) % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (b (m / 2)) with h | h <;> simp [Nat.mul_mod, h]
    omega
  · simp only [Finset.sum_empty, zero_add]
    omega

private lemma not_exists_pow_two_sub_one_of_pos_even {m : ℕ} (hm0 : m ≠ 0) (hme : m % 2 = 0) :
    ¬ ∃ k : ℕ, m = 2 ^ k - 1 := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ'] at hk
    omega

open scoped Classical in
private lemma a_mod_two (n : ℕ) :
    a n % 2 = if ∃ k : ℕ, n = 2 ^ k - 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [a_0]
      simp [show ∃ k : ℕ, 0 = 2 ^ k - 1 from ⟨0, by norm_num⟩]
    · rw [a_eq]
      simp only [hn0, ↓reduceIte]
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]
        have hcongr : conv2 (fun m => if m < n then a m else 0) (n - 1) = conv2 a (n - 1) := by
          apply conv2_congr
          intro k hk
          have : k < n := by omega
          simp [this]
        have hodd : (n - 1) % 2 ≠ 0 := by
          rw [Nat.even_iff] at hev
          omega
        rw [hcongr, conv2_mod_two, if_neg hodd]
        have hno := not_exists_pow_two_sub_one_of_pos_even hn0 (Nat.even_iff.mp hev)
        simp [hno]
      · simp only [hev, ↓reduceIte]
        have hcongr : conv3 (fun m => if m < n then a m else 0) (n - 1) = conv3 a (n - 1) := by
          apply conv3_congr
          intro k hk
          have : k < n := by omega
          simp [this]
        have hpar : (n - 1) % 2 = 0 := by
          rw [Nat.even_iff] at hev
          omega
        rw [hcongr]
        unfold conv3
        rw [Finset.sum_range_succ, Nat.sub_self, a_0, mul_one]
        have hdvd : 2 ∣ ∑ k ∈ Finset.range (n - 1), conv2 a k * a (n - 1 - k) := by
          apply Finset.dvd_sum
          intro k hk
          have hklt : k < n - 1 := Finset.mem_range.mp hk
          by_cases hkpar : k % 2 = 0
          · apply dvd_mul_of_dvd_right
            have hlt' : n - 1 - k < n := by omega
            have hih := ih (n - 1 - k) hlt'
            have hno := not_exists_pow_two_sub_one_of_pos_even (m := n - 1 - k) (by omega) (by omega)
            rw [if_neg hno] at hih
            exact Nat.dvd_of_mod_eq_zero hih
          · apply dvd_mul_of_dvd_left
            have hc := conv2_mod_two a k
            rw [if_neg hkpar] at hc
            exact Nat.dvd_of_mod_eq_zero hc
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod_of_dvd _ (dvd_refl 2),
          conv2_mod_two, if_pos hpar]
        have hlt : (n - 1) / 2 < n := by omega
        rw [ih ((n - 1) / 2) hlt]
        have hiff : (∃ k : ℕ, (n - 1) / 2 = 2 ^ k - 1) ↔ (∃ k : ℕ, n = 2 ^ k - 1) := by
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k + 1, ?_⟩
            have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [pow_succ']
            omega
          · rintro ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k =>
              refine ⟨k, ?_⟩
              have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              rw [pow_succ'] at hk
              omega
        simp [hiff]

set_option linter.style.formal_proof_palomar false in
/--
"Conjecture: $a(n)$ is odd when $n = 2^k - 1$ for $k \ge 0$ and even elsewhere."
- Paul D. Hanna, Jan 09 2024.

Lean proof by Wentao Li, with AI assistance; see [Li26].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/VictorLiwentao/lean-oeis-proofs/blob/9d4a205da2a4094800f9c600a7b0b5223eda51ce/LeanOeisProofs/NewProofs/A368626.lean#L529"]
theorem conjecture (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
  rw [Nat.odd_iff, a_mod_two]
  split_ifs with h <;> simp [h]

end OeisA368626