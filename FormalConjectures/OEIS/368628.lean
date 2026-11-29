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
# A generating function with powers two and four

The sequence consists of the coefficients of
$A(x)=1+x(A(x)^2-A(-x)^2)/2+x(A(x)^4+A(-x)^4)/2$.

*References:*
- [A368628](https://oeis.org/A368628)
- [Li26] Wentao Li, [Generating-function bridge and parity for A368628](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/b5eabe63ce276d12170d18f91b5b7327130c4cbe/proofs/new-formalization/A368628/PROOF.md), 2026.
-/

@[expose] public section

namespace OeisA368628

/-- Coefficients of the square of a power series with coefficient sequence $b$. -/
def conv2 (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), b k * b (n - k)

/-- Coefficients of the fourth power of a power series with coefficient sequence $b$. -/
def conv4 (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  conv2 (conv2 b) n

/-- Coefficients of $A(x)=1+x(A(x)^2-A(-x)^2)/2+x(A(x)^4+A(-x)^4)/2$. -/
def a : ℕ → ℕ :=
  Nat.strongRec fun n ih =>
    if n = 0 then 1
    else
      let b : ℕ → ℕ := fun m => if h : m < n then ih m h else 0
      if Even n then conv2 b (n - 1) else conv4 b (n - 1)

/-- The coefficient recurrence unfolded at an index. -/
@[category API, AMS 11]
theorem a_eq (n : ℕ) :
    a n = if n = 0 then 1 else
      if Even n then conv2 (fun m => if m < n then a m else 0) (n - 1)
      else conv4 (fun m => if m < n then a m else 0) (n - 1) := by
  rw [a, Nat.strongRec_eq]
  simp only [a, dite_eq_ite]

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  rw [a_eq]
  norm_num

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  rw [a_eq]
  norm_num [conv4, conv2, Finset.sum_range_succ, a_0]

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  rw [a_eq]
  norm_num [conv4, conv2, Finset.sum_range_succ, a_0, a_1]

@[category test, AMS 11]
theorem a_3 : a 3 = 14 := by
  rw [a_eq]
  norm_num [conv4, conv2, Finset.sum_range_succ, a_0, a_1, a_2]

@[category test, AMS 11]
theorem a_4 : a 4 = 32 := by
  rw [a_eq]
  norm_num [conv4, conv2, Finset.sum_range_succ, a_0, a_1, a_2, a_3]

@[category test, AMS 11]
theorem a_5 : a 5 = 345 := by
  rw [a_eq]
  norm_num [conv4, conv2, Finset.sum_range_succ, a_0, a_1, a_2, a_3, a_4]

private lemma conv2_congr {b₁ b₂ : ℕ → ℕ} {m : ℕ} (h : ∀ k ≤ m, b₁ k = b₂ k) :
    conv2 b₁ m = conv2 b₂ m := by
  unfold conv2
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [h k hkm, h (m - k) (Nat.sub_le m k)]

private lemma conv4_congr {b₁ b₂ : ℕ → ℕ} {m : ℕ} (h : ∀ k ≤ m, b₁ k = b₂ k) :
    conv4 b₁ m = conv4 b₂ m := by
  unfold conv4
  apply conv2_congr
  intro k hk
  exact conv2_congr (fun j hj => h j (le_trans hj hk))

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

private lemma conv4_mod_two (b : ℕ → ℕ) (m : ℕ) :
    conv4 b m % 2 = if m % 4 = 0 then b (m / 4) % 2 else 0 := by
  unfold conv4
  rw [conv2_mod_two]
  by_cases h2 : m % 2 = 0
  · rw [if_pos h2, conv2_mod_two]
    by_cases h4 : m % 4 = 0
    · have h2' : (m / 2) % 2 = 0 := by omega
      have hdiv : m / 2 / 2 = m / 4 := by omega
      rw [if_pos h2', if_pos h4, hdiv]
    · have h2' : (m / 2) % 2 ≠ 0 := by omega
      rw [if_neg h2', if_neg h4]
  · have h4 : m % 4 ≠ 0 := by omega
    rw [if_neg h2, if_neg h4]

private lemma three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    refine ⟨4 * q + 1, ?_⟩
    rw [pow_succ']
    omega

private lemma four_pow_sub_one_div_three_succ (k : ℕ) :
    (4 ^ (k + 1) - 1) / 3 = 4 * ((4 ^ k - 1) / 3) + 1 := by
  rcases three_dvd_four_pow_sub_one k with ⟨q, hq⟩
  have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  rw [pow_succ']
  omega

open scoped Classical in
private lemma a_mod_two (n : ℕ) :
    a n % 2 = if ∃ k : ℕ, n = (4 ^ k - 1) / 3 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [a_0]
      simp [show ∃ k : ℕ, 0 = (4 ^ k - 1) / 3 from ⟨0, by norm_num⟩]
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
        have hno : ¬ ∃ k : ℕ, n = (4 ^ k - 1) / 3 := by
          rintro ⟨k, hk⟩
          rw [Nat.even_iff] at hev
          cases k with
          | zero => simp at hk; omega
          | succ k =>
            rw [four_pow_sub_one_div_three_succ] at hk
            omega
        simp [hno]
      · simp only [hev, ↓reduceIte]
        have hcongr : conv4 (fun m => if m < n then a m else 0) (n - 1) = conv4 a (n - 1) := by
          apply conv4_congr
          intro k hk
          have : k < n := by omega
          simp [this]
        rw [hcongr, conv4_mod_two]
        by_cases h4 : (n - 1) % 4 = 0
        · rw [if_pos h4]
          have hlt : (n - 1) / 4 < n := by omega
          rw [ih ((n - 1) / 4) hlt]
          have hiff : (∃ k : ℕ, (n - 1) / 4 = (4 ^ k - 1) / 3) ↔
              (∃ k : ℕ, n = (4 ^ k - 1) / 3) := by
            constructor
            · rintro ⟨k, hk⟩
              refine ⟨k + 1, ?_⟩
              rw [four_pow_sub_one_div_three_succ]
              omega
            · rintro ⟨k, hk⟩
              cases k with
              | zero => simp at hk; omega
              | succ k =>
                refine ⟨k, ?_⟩
                rw [four_pow_sub_one_div_three_succ] at hk
                omega
          simp [hiff]
        · rw [if_neg h4]
          have hno : ¬ ∃ k : ℕ, n = (4 ^ k - 1) / 3 := by
            rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk; omega
            | succ k =>
              rw [four_pow_sub_one_div_three_succ] at hk
              omega
          simp [hno]

set_option linter.style.formal_proof_palomar false in
/--
"Conjecture: $a(n)$ is odd when $n = (4^k - 1)/3$ for $k \ge 0$, and even elsewhere."
- Paul D. Hanna, Jan 10 2024.

Lean formalization by Wentao Li, with AI assistance; see [Li26].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/VictorLiwentao/lean-oeis-proofs/blob/b5eabe63ce276d12170d18f91b5b7327130c4cbe/LeanOeisProofs/NewFormalization/A368628.lean#L523"]
theorem conjecture (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n = (4 ^ k - 1) / 3 := by
  rw [Nat.odd_iff, a_mod_two]
  split_ifs with h <;> simp [h]

end OeisA368628