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
# A differential generating function

The generating function satisfies $A(x)=x+(xA(x)^2)'$. Its constant term is zero.
Seiichi Manyama's recurrence is $a(1)=1$ and
$a(n)=(n+1)\sum_{k=1}^{n-1}a(k)a(n-k)$ for $n>1$.

*References:*
- [A397588](https://oeis.org/A397588)
- [Li26] Wentao Li, [Parity and divisibility for A397588](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/0a23974e54b90afd1453ef02c27cf8f617bad940/proofs/new-formalization/A397588/PROOF.md), 2026.
-/

@[expose] public section

namespace OeisA397588

/-- Manyama's coefficient recurrence, extended by $a(0)=0$. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (n + 3) * ∑ k ∈ (Finset.Icc 1 (n + 1)).attach, a k.1 * a (n + 2 - k.1)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2
  · exact Nat.sub_lt (Nat.succ_pos _) (Finset.mem_Icc.mp k.2).1

/-- The recurrence without attached membership proofs. -/
@[category API, AMS 11]
theorem a_succ_succ (n : ℕ) :
    a (n + 2) = (n + 3) * ∑ k ∈ Finset.Icc 1 (n + 1), a k * a (n + 2 - k) := by
  simp only [a]
  exact congrArg (fun t => (n + 3) * t)
    (Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun k => a k * a (n + 2 - k)))

/-- Manyama's recurrence for every index greater than one. -/
@[category API, AMS 11]
theorem a_of_gt_one {n : ℕ} (hn : 1 < n) :
    a n = (n + 1) * ∑ k ∈ Finset.Icc 1 (n - 1), a k * a (n - k) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n => simp [a_succ_succ]

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  simp only [a]

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  simp only [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  have hI : Finset.Icc (1 : ℕ) (2 - 1) = {1} := by decide
  rw [a_of_gt_one (by decide : 1 < 2), hI]
  norm_num [a_1]

@[category test, AMS 11]
theorem a_3 : a 3 = 24 := by
  have hI : Finset.Icc (1 : ℕ) (3 - 1) = {1, 2} := by decide
  rw [a_of_gt_one (by decide : 1 < 3), hI]
  norm_num [a_1, a_2]

@[category test, AMS 11]
theorem a_4 : a 4 = 285 := by
  have hI : Finset.Icc (1 : ℕ) (4 - 1) = {1, 2, 3} := by decide
  rw [a_of_gt_one (by decide : 1 < 4), hI]
  norm_num [a_1, a_2, a_3]

@[category test, AMS 11]
theorem a_5 : a 5 = 4284 := by
  have hI : Finset.Icc (1 : ℕ) (5 - 1) = {1, 2, 3, 4} := by decide
  rw [a_of_gt_one (by decide : 1 < 5), hI]
  norm_num [a_1, a_2, a_3, a_4]

private lemma sum_Icc_conv_mod_two (n : ℕ) (hn : 1 < n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), a k * a (n - k)) % 2 =
      if n % 2 = 0 then a (n / 2) % 2 else 0 := by
  set S := Finset.Icc 1 (n - 1)
  have hsplit1 : ∑ k ∈ S, a k * a (n - k) =
      (∑ k ∈ S.filter (fun k => 2 * k < n), a k * a (n - k)) +
      (∑ k ∈ S.filter (fun k => ¬ 2 * k < n), a k * a (n - k)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun k => 2 * k < n) _).symm
  have hsplit2 : ∑ k ∈ S.filter (fun k => ¬ 2 * k < n), a k * a (n - k) =
      (∑ k ∈ (S.filter (fun k => ¬ 2 * k < n)).filter (fun k => 2 * k = n), a k * a (n - k)) +
      (∑ k ∈ (S.filter (fun k => ¬ 2 * k < n)).filter (fun k => ¬ 2 * k = n), a k * a (n - k)) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun k => 2 * k = n) _).symm
  have hbij : ∑ k ∈ S.filter (fun k => 2 * k < n), a k * a (n - k) =
      ∑ k ∈ (S.filter (fun k => ¬ 2 * k < n)).filter (fun k => ¬ 2 * k = n), a k * a (n - k) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj
      refine ⟨n - j, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [show n - (n - k) = k by omega, mul_comm]
  rw [hsplit1, hsplit2, ← hbij]
  have hmid : (S.filter (fun k => ¬ 2 * k < n)).filter (fun k => 2 * k = n) =
      if n % 2 = 0 then {n / 2} else ∅ := by
    split_ifs with hm
    · ext k
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      omega
    · ext k
      simp [S]
      omega
  rw [hmid]
  split_ifs with hm
  · simp only [Finset.sum_singleton]
    have hsub : n - n / 2 = n / 2 := by omega
    rw [hsub]
    have hsq : (a (n / 2) * a (n / 2)) % 2 = a (n / 2) % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (a (n / 2)) with h | h <;> simp [Nat.mul_mod, h]
    omega
  · simp only [Finset.sum_empty, zero_add]
    omega

open scoped Classical in
private lemma a_mod_two (n : ℕ) (hn : 1 ≤ n) :
    a n % 2 = if ∃ k : ℕ, n = 2 ^ k then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [a_1]
      simp [show ∃ k : ℕ, 1 = 2 ^ k from ⟨0, by norm_num⟩]
    · rw [a_of_gt_one hgt, Nat.mul_mod, sum_Icc_conv_mod_two n hgt]
      by_cases hpar : n % 2 = 0
      · rw [if_pos hpar]
        have hnp1 : (n + 1) % 2 = 1 := by omega
        rw [hnp1, one_mul, Nat.mod_mod_of_dvd _ (dvd_refl 2)]
        have hlt : n / 2 < n := by omega
        have hpos : 1 ≤ n / 2 := by omega
        rw [ih (n / 2) hlt hpos]
        have hiff : (∃ k : ℕ, n / 2 = 2 ^ k) ↔ (∃ k : ℕ, n = 2 ^ k) := by
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k + 1, ?_⟩
            rw [pow_succ']
            omega
          · rintro ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k =>
              refine ⟨k, ?_⟩
              rw [pow_succ'] at hk
              omega
        simp [hiff]
      · rw [if_neg hpar, mul_zero, Nat.zero_mod]
        have hno : ¬ ∃ k : ℕ, n = 2 ^ k := by
          rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k =>
            rw [pow_succ'] at hk
            omega
        simp [hno]

set_option linter.style.formal_proof_palomar false in
/--
"Conjecture: $a(n)$ is odd iff $n$ is a power of $2$ for $n \ge 1$."
- Paul D. Hanna, Jul 03 2026.

Lean formalization by Wentao Li, with AI assistance; see [Li26].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/VictorLiwentao/lean-oeis-proofs/blob/0a23974e54b90afd1453ef02c27cf8f617bad940/LeanOeisProofs/NewFormalization/A397588.lean#L211"]
theorem conjecture_parity (n : ℕ) (hn : 1 ≤ n) :
    Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  rw [Nat.odd_iff, a_mod_two n hn]
  split_ifs with h <;> simp [h]

set_option linter.style.formal_proof_palomar false in
/--
"$a(n)$ divisible by $3$ for $n > 1$."
- Paul D. Hanna, Jul 03 2026.

Lean formalization by Wentao Li, with AI assistance; see [Li26].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/VictorLiwentao/lean-oeis-proofs/blob/0a23974e54b90afd1453ef02c27cf8f617bad940/LeanOeisProofs/NewFormalization/A397588.lean#L325"]
theorem three_dvd_a (n : ℕ) (hn : 1 < n) : 3 ∣ a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst h2; rw [a_2]
    · by_cases h3 : n = 3
      · subst h3; rw [a_3]; decide
      · rw [a_of_gt_one hn]
        apply dvd_mul_of_dvd_right
        apply Finset.dvd_sum
        intro k hk
        have hkm := Finset.mem_Icc.mp hk
        by_cases hk1 : k = 1
        · apply dvd_mul_of_dvd_right
          exact ih (n - k) (by omega) (by omega)
        · apply dvd_mul_of_dvd_left
          exact ih k (by omega) (by omega)

end OeisA397588