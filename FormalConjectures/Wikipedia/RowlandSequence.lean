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
# Verified Solution: `RowlandSequence.rowland_diff_eq_one_or_prime`

Source shard: `FormalConjectures/Wikipedia/RowlandSequence.lean`
Theorem solved: `RowlandSequence.rowland_diff_eq_one_or_prime` (Rowland's theorem, 2008).
Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

namespace RowlandSequence

/-- Rowland's sequence (`OEIS A106108`), starting at $a(1) = 7$ with recurrence
$a(n) = a(n - 1) + \gcd(n, a(n - 1))$ for $n \ge 2$ (and $a(0) = 0$). -/
def rowlandSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | n + 2 =>
    let prev := rowlandSeq (n + 1)
    prev + Nat.gcd (n + 2) prev

/-- Step increment $d(n) = a(n) - a(n - 1)$ of `rowlandSeq`. -/
def rowlandDiff (n : ℕ) : ℕ :=
  rowlandSeq n - rowlandSeq (n - 1)

private lemma rowlandSeq_succ {n : ℕ} (hn : 1 ≤ n) :
    rowlandSeq (n + 1) = rowlandSeq n + Nat.gcd (n + 1) (rowlandSeq n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

private lemma rowlandDiff_eq_gcd {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = Nat.gcd n (rowlandSeq (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [rowlandDiff, Nat.add_sub_cancel]
  rw [rowlandSeq_succ (by omega), Nat.add_sub_cancel_left]

/--
Rowland's key block invariant: if $n_1 \ge 5$ and $a(n_1) = 3 n_1$, then there is a step $k \ge 1$
such that $d(n_1 + j) = 1$ for all $1 \le j < k$, $d(n_1 + k) = 2k + 1$ is prime, and
$a(n_1 + k) = 3(n_1 + k)$.
-/
private lemma rowland_block {n₁ : ℕ} (hn₁ : 5 ≤ n₁) (ha : rowlandSeq n₁ = 3 * n₁) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ j, 1 ≤ j → j < k → rowlandDiff (n₁ + j) = 1) ∧
      (rowlandDiff (n₁ + k)).Prime ∧
      rowlandSeq (n₁ + k) = 3 * (n₁ + k) := by
  classical
  have hex : ∃ j : ℕ, 1 ≤ j ∧ 1 < Nat.gcd (n₁ + j) (2 * n₁ - 1) := by
    refine ⟨n₁ - 1, by omega, ?_⟩
    have hsum : n₁ + (n₁ - 1) = 2 * n₁ - 1 := by omega
    rw [hsum, Nat.gcd_self]
    omega
  set k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ 1 < Nat.gcd (n₁ + k) (2 * n₁ - 1) := Nat.find_spec hex
  have hk_min : ∀ j, j < k → ¬ (1 ≤ j ∧ 1 < Nat.gcd (n₁ + j) (2 * n₁ - 1)) :=
    fun j hj => Nat.find_min hex hj
  have hgcd_one : ∀ j, 1 ≤ j → j < k → Nat.gcd (n₁ + j) (2 * n₁ - 1) = 1 := by
    intro j hj1 hjk
    have hle : Nat.gcd (n₁ + j) (2 * n₁ - 1) ≤ 1 := by
      by_contra hgt
      exact hk_min j hjk ⟨hj1, by omega⟩
    have hpos : 0 < Nat.gcd (n₁ + j) (2 * n₁ - 1) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  have hseq_lt : ∀ j, j < k → rowlandSeq (n₁ + j) = 3 * n₁ + j := by
    intro j
    induction j with
    | zero => intro _; simpa using ha
    | succ j ih =>
      intro hjk
      have hj_lt : j < k := by omega
      have hprev := ih hj_lt
      have hsucc : n₁ + (j + 1) = (n₁ + j) + 1 := by omega
      rw [hsucc, rowlandSeq_succ (by omega), hprev]
      have hsplit : 3 * n₁ + j = (2 * n₁ - 1) + (n₁ + (j + 1)) := by omega
      rw [← hsucc, hsplit, Nat.gcd_add_self_right, hgcd_one (j + 1) (by omega) hjk]
      omega
  have hdiff_lt : ∀ j, 1 ≤ j → j < k → rowlandDiff (n₁ + j) = 1 := by
    intro j hj1 hjk
    rw [rowlandDiff_eq_gcd (by omega)]
    have hsub : n₁ + j - 1 = n₁ + (j - 1) := by omega
    rw [hsub, hseq_lt (j - 1) (by omega)]
    have hsplit : 3 * n₁ + (j - 1) = (2 * n₁ - 1) + (n₁ + j) := by omega
    rw [hsplit, Nat.gcd_add_self_right, hgcd_one j hj1 hjk]
  -- Now analyze the jump at n₁ + k
  have hdiff_k : rowlandDiff (n₁ + k) = Nat.gcd (n₁ + k) (2 * n₁ - 1) := by
    rw [rowlandDiff_eq_gcd (by omega)]
    have hsub : n₁ + k - 1 = n₁ + (k - 1) := by omega
    rw [hsub, hseq_lt (k - 1) (by omega)]
    have hsplit : 3 * n₁ + (k - 1) = (2 * n₁ - 1) + (n₁ + k) := by omega
    rw [hsplit, Nat.gcd_add_self_right]
  set g := Nat.gcd (n₁ + k) (2 * n₁ - 1)
  have hg_gt1 : 1 < g := hk_spec.2
  have hg_dvd_sum : g ∣ n₁ + k := Nat.gcd_dvd_left _ _
  have hg_dvd_odd : g ∣ 2 * n₁ - 1 := Nat.gcd_dvd_right _ _
  have hg_dvd_2k1 : g ∣ 2 * k + 1 := by
    have h1 : g ∣ 2 * (n₁ + k) := dvd_mul_of_dvd_right hg_dvd_sum 2
    have h2 : 2 * (n₁ + k) = (2 * n₁ - 1) + (2 * k + 1) := by omega
    rw [h2] at h1
    exact (Nat.dvd_add_right hg_dvd_odd).mp h1
  set p := g.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_g : p ∣ g := Nat.minFac_dvd g
  have hp_dvd_sum : p ∣ n₁ + k := dvd_trans hp_dvd_g hg_dvd_sum
  have hp_dvd_odd : p ∣ 2 * n₁ - 1 := dvd_trans hp_dvd_g hg_dvd_odd
  have hp_dvd_2k1 : p ∣ 2 * k + 1 := dvd_trans hp_dvd_g hg_dvd_2k1
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hp_dvd_odd
    have hev : Even (2 * n₁ - 1) := even_iff_two_dvd.mpr hp_dvd_odd
    have hodd : Odd (2 * n₁ - 1) := ⟨n₁ - 1, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
  obtain ⟨j, hp_eq⟩ := hp_odd
  have hj_pos : 1 ≤ j := by have := hp_prime.two_le; omega
  have hp_le_g : p ≤ g := Nat.le_of_dvd (by omega) hp_dvd_g
  have hg_le_2k1 : g ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hg_dvd_2k1
  have hj_le_k : j ≤ k := by omega
  have hp_dvd_2kj : p ∣ 2 * (k - j) := by
    have hsplit : 2 * k + 1 = p + 2 * (k - j) := by omega
    rw [hsplit] at hp_dvd_2k1
    exact (Nat.dvd_add_right (dvd_refl p)).mp hp_dvd_2k1
  have hp_cop2 : p.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hp_ne2 (by
      have := hp_prime.eq_one_or_self_of_dvd 2 h
      omega)).symm
  have hp_dvd_kj : p ∣ k - j := hp_cop2.dvd_of_dvd_mul_left hp_dvd_2kj
  have hp_dvd_nj : p ∣ n₁ + j := by
    have hsplit : n₁ + k = (n₁ + j) + (k - j) := by omega
    rw [hsplit] at hp_dvd_sum
    exact (Nat.dvd_add_left hp_dvd_kj).mp hp_dvd_sum
  have hp_dvd_gcdj : p ∣ Nat.gcd (n₁ + j) (2 * n₁ - 1) :=
    Nat.dvd_gcd hp_dvd_nj hp_dvd_odd
  have hgcdj_gt1 : 1 < Nat.gcd (n₁ + j) (2 * n₁ - 1) := by
    have hpos : 0 < Nat.gcd (n₁ + j) (2 * n₁ - 1) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    have hle : p ≤ Nat.gcd (n₁ + j) (2 * n₁ - 1) := Nat.le_of_dvd hpos hp_dvd_gcdj
    have := hp_prime.two_le
    omega
  have hk_le_j : k ≤ j := by
    by_contra hlt
    exact hk_min j (by omega) ⟨hj_pos, hgcdj_gt1⟩
  have hg_eq_p : g = p := by omega
  have hg_eq_2k1 : g = 2 * k + 1 := by omega
  have hseq_k : rowlandSeq (n₁ + k) = 3 * (n₁ + k) := by
    have hsucc : n₁ + k = (n₁ + (k - 1)) + 1 := by omega
    rw [hsucc, rowlandSeq_succ (by omega), hseq_lt (k - 1) (by omega)]
    rw [← hsucc]
    have hsplit : 3 * n₁ + (k - 1) = (2 * n₁ - 1) + (n₁ + k) := by omega
    rw [hsplit, Nat.gcd_add_self_right]
    change (2 * n₁ - 1) + (n₁ + k) + g = 3 * (n₁ + k)
    omega
  refine ⟨k, hk_spec.1, hdiff_lt, ?_, hseq_k⟩
  rw [hdiff_k, hg_eq_p]
  exact hp_prime

private lemma rowland_diff_from_reset :
    ∀ d : ℕ, 1 ≤ d → ∀ n₁ : ℕ, 5 ≤ n₁ → rowlandSeq n₁ = 3 * n₁ →
      rowlandDiff (n₁ + d) = 1 ∨ (rowlandDiff (n₁ + d)).Prime := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd n₁ hn₁ ha
    obtain ⟨k, hk_pos, hlt, hk_prime, ha_k⟩ := rowland_block hn₁ ha
    rcases lt_trichotomy d k with hdk | rfl | hkd
    · exact Or.inl (hlt d hd hdk)
    · exact Or.inr hk_prime
    · have hsub : n₁ + d = (n₁ + k) + (d - k) := by omega
      rw [hsub]
      exact ih (d - k) (by omega) (by omega) (n₁ + k) (by omega) ha_k

/--
Rowland's theorem (2008): for every $n \ge 2$, the step $d(n) = a(n) - a(n - 1)$ equals $1$ or is
prime.
-/
@[category research solved, AMS 11]
theorem rowland_diff_eq_one_or_prime {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = 1 ∨ (rowlandDiff n).Prime := by
  by_cases h5 : n ≤ 5
  · interval_cases n <;> decide
  · have h5eq : rowlandSeq 5 = 3 * 5 := by decide
    have hsplit : n = 5 + (n - 5) := by omega
    rw [hsplit]
    exact rowland_diff_from_reset (n - 5) (by omega) 5 (by omega) h5eq

end RowlandSequence
