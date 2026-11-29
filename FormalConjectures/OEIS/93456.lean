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
# Product of composite numbers in triangular intervals

Product of all composite numbers between $n(n-1)/2+1$ and $n(n+1)/2$ (including boundaries),
where $n(n-1)/2 = \binom{n}{2}$ and $n(n+1)/2 = \binom{n+1}{2}$.

*References:*
- [A093456](https://oeis.org/A093456)-/

@[expose] public section

namespace OeisA93456

/-- Product of all composite numbers in the interval $[\binom{n}{2} + 1, \binom{n+1}{2}]$. -/
def a (n : ℕ) : ℕ :=
  let L := n.choose 2 + 1
  let R := (n + 1).choose 2
  ((Finset.Icc L R).filter fun k => 1 < k ∧ ¬ k.Prime).prod id

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +native

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +native

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +native

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 24 := by decide +native

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 720 := by decide +native

set_option linter.style.formal_proof_palomar false in
/--
Conjecture: There are finitely many numbers such that $a(n)$ is not $\equiv 0 \pmod{a(n-1)}$.
(Also mentioned in A093455.) In fact there are infinitely many such numbers.-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/epoch-research/LeanOpenProblems-results/blob/f02efd9a8c5fc6a735d2a90c33e24f7278ce0ffc/runs/oeis-full-50usd-ant-j0j0g4uzligm1k41/oeis_93456_conjecture_0/Submission/Spec.lean#L109"]
theorem conjecture :
    ¬ Set.Finite {n : ℕ | 1 < n ∧ ¬ (a (n - 1) ∣ a n)} := by
  rw [Set.not_finite]
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  let M := max N 10
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((M + 1).choose 2 + 1)
  have hS : ∃ m : ℕ, 2 * p ≤ (m + 1).choose 2 := by
    refine ⟨2 * p, ?_⟩
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hmul : 4 * p ≤ (2 * p + 1) * (2 * p) := by nlinarith
    omega
  classical
  let m := Nat.find hS
  have hm_ge : 2 * p ≤ (m + 1).choose 2 := Nat.find_spec hS
  have hm_gt_M : M < m := by
    by_contra hle
    push Not at hle
    have hch : (m + 1).choose 2 ≤ (M + 1).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    omega
  have hm_ge11 : 11 ≤ m := by omega
  have hm_lt : m.choose 2 < 2 * p := by
    have h := Nat.find_min hS (m := m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at h
    omega
  refine ⟨m + 1, ?_, by omega⟩
  refine ⟨by omega, ?_⟩
  simp only [Nat.add_sub_cancel]
  have hp_dvd_am : p ∣ a m := by
    have hmem : 2 * p ∈ (Finset.Icc (m.choose 2 + 1) ((m + 1).choose 2)).filter
        (fun k => 1 < k ∧ ¬ k.Prime) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, hm_ge⟩, by have := hp_prime.two_le; omega, ?_⟩
      intro h2p
      rcases h2p.eq_one_or_self_of_dvd 2 ⟨p, rfl⟩ with h1 | h2
      · omega
      · have := hp_prime.two_le; omega
    exact dvd_trans ⟨2, by dsimp [id]; ring⟩ (Finset.dvd_prod_of_mem id hmem)
  have hp_ndvd_am1 : ¬ p ∣ a (m + 1) := by
    unfold a
    rw [hp_prime.prime.dvd_finsetProd_iff]
    push Not
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hk_gt : 2 * p < k := by omega
    have hdiff : (m + 1 + 1).choose 2 = m.choose 2 + (2 * m + 1) := by
      have h1 : (m + 1 + 1).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 :=
        Nat.choose_succ_succ (m + 1) 1
      have h2 : (m + 1).choose 2 = m.choose 1 + m.choose 2 :=
        Nat.choose_succ_succ m 1
      rw [h1, h2, Nat.choose_one_right, Nat.choose_one_right]
      omega
    have h4m : 4 * m + 2 ≤ m.choose 2 := by
      rw [Nat.choose_two_right]
      have hsub : 2 * (4 * m + 2) ≤ m * (m - 1) := by
        zify [show 1 ≤ m by omega]
        nlinarith
      omega
    have hk_lt : k < 3 * p := by omega
    rintro ⟨q, rfl⟩
    have : 2 < q := by nlinarith
    have : q < 3 := by nlinarith
    omega
  intro hdvd
  exact hp_ndvd_am1 (dvd_trans hp_dvd_am hdvd)

end OeisA93456
