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
# Prime gaps

Differences between consecutive primes: $a(n) = p_{n+1} - p_n$.

*References:*
- [A001223](https://oeis.org/A001223)
-/

@[expose] public section

namespace OeisA1223

/-- Prime gaps: differences between consecutive primes. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

/-- Helper definition for extracting a finite subsequence (pattern) as a list. -/
noncomputable def gapSubsequence (startIndex length : ℕ) : List ℕ :=
  (List.range length).map (fun i => a (startIndex + i))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  change Nat.nth Nat.Prime 1 - Nat.nth Nat.Prime 0 = 1
  rw [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  change Nat.nth Nat.Prime 2 - Nat.nth Nat.Prime 1 = 2
  rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by
  change Nat.nth Nat.Prime 3 - Nat.nth Nat.Prime 2 = 2
  rw [Nat.nth_prime_three_eq_seven, Nat.nth_prime_two_eq_five]

private lemma eq_five_of_gap_pattern {q : ℕ}
    (hq0 : q.Prime)
    (hq1 : (q + 2).Prime)
    (hq2 : (q + 6).Prime)
    (hq3 : (q + 8).Prime)
    (hq5 : (q + 14).Prime) : q = 5 := by
  have h5 : Nat.Prime 5 := by decide
  have hmod : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4
  · have hdvd : 5 ∣ q := Nat.dvd_of_mod_eq_zero h0
    exact ((Nat.prime_dvd_prime_iff_eq h5 hq0).mp hdvd).symm
  · have hdvd : 5 ∣ q + 14 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq h5 hq5).mp hdvd
    omega
  · have hdvd : 5 ∣ q + 8 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq h5 hq3).mp hdvd
    omega
  · have hdvd : 5 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq h5 hq1).mp hdvd
    have hq3' : q = 3 := by omega
    subst hq3'
    exact absurd hq2 (by decide)
  · have hdvd : 5 ∣ q + 6 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq h5 hq2).mp hdvd
    omega

private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_prime_four_eq_eleven

private lemma nth_prime_5 : Nat.nth Nat.Prime 5 = 13 :=
  Nat.nth_count (by decide : Nat.Prime 13)

private lemma nth_prime_6 : Nat.nth Nat.Prime 6 = 17 :=
  Nat.nth_count (by decide : Nat.Prime 17)

private lemma nth_prime_7 : Nat.nth Nat.Prime 7 = 19 :=
  Nat.nth_count (by decide : Nat.Prime 19)

private lemma a_4 : a 4 = 4 := by
  change Nat.nth Nat.Prime 4 - Nat.nth Nat.Prime 3 = 4
  rw [nth_prime_4, Nat.nth_prime_three_eq_seven]

private lemma a_5 : a 5 = 2 := by
  change Nat.nth Nat.Prime 5 - Nat.nth Nat.Prime 4 = 2
  rw [nth_prime_5, nth_prime_4]

private lemma a_6 : a 6 = 4 := by
  change Nat.nth Nat.Prime 6 - Nat.nth Nat.Prime 5 = 4
  rw [nth_prime_6, nth_prime_5]

private lemma a_7 : a 7 = 2 := by
  change Nat.nth Nat.Prime 7 - Nat.nth Nat.Prime 6 = 2
  rw [nth_prime_7, nth_prime_6]

private lemma eq_three_of_gaps {k : ℕ} (hk : 1 ≤ k)
    (hg0 : a k = 2) (hg1 : a (k + 1) = 4) (hg2 : a (k + 2) = 2)
    (hg3 : a (k + 3) = 4) (hg4 : a (k + 4) = 2) : k = 3 := by
  have ha_pos : ∀ m, 1 ≤ m → a m = Nat.nth Nat.Prime m - Nat.nth Nat.Prime (m - 1) := by
    intro m hm; unfold a; rw [if_neg (by omega)]
  rw [ha_pos k hk] at hg0
  rw [ha_pos (k + 1) (by omega), show k + 1 - 1 = k by omega] at hg1
  rw [ha_pos (k + 2) (by omega), show k + 2 - 1 = k + 1 by omega] at hg2
  rw [ha_pos (k + 3) (by omega), show k + 3 - 1 = k + 2 by omega] at hg3
  rw [ha_pos (k + 4) (by omega), show k + 4 - 1 = k + 3 by omega] at hg4
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt0 : Nat.nth Nat.Prime (k - 1) < Nat.nth Nat.Prime k := hmono (by omega)
  have hlt1 : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := hmono (by omega)
  have hlt2 : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) := hmono (by omega)
  have hlt3 : Nat.nth Nat.Prime (k + 2) < Nat.nth Nat.Prime (k + 3) := hmono (by omega)
  have hlt4 : Nat.nth Nat.Prime (k + 3) < Nat.nth Nat.Prime (k + 4) := hmono (by omega)
  have hp0 : (Nat.nth Nat.Prime (k - 1)).Prime := Nat.prime_nth_prime _
  have hp1 : (Nat.nth Nat.Prime (k - 1) + 2).Prime := by
    have : Nat.nth Nat.Prime (k - 1) + 2 = Nat.nth Nat.Prime k := by omega
    rw [this]; exact Nat.prime_nth_prime _
  have hp2 : (Nat.nth Nat.Prime (k - 1) + 6).Prime := by
    have : Nat.nth Nat.Prime (k - 1) + 6 = Nat.nth Nat.Prime (k + 1) := by omega
    rw [this]; exact Nat.prime_nth_prime _
  have hp3 : (Nat.nth Nat.Prime (k - 1) + 8).Prime := by
    have : Nat.nth Nat.Prime (k - 1) + 8 = Nat.nth Nat.Prime (k + 2) := by omega
    rw [this]; exact Nat.prime_nth_prime _
  have hp5 : (Nat.nth Nat.Prime (k - 1) + 14).Prime := by
    have : Nat.nth Nat.Prime (k - 1) + 14 = Nat.nth Nat.Prime (k + 4) := by omega
    rw [this]; exact Nat.prime_nth_prime _
  have hq5 : Nat.nth Nat.Prime (k - 1) = 5 := eq_five_of_gap_pattern hp0 hp1 hp2 hp3 hp5
  have hinj : k - 1 = 2 := hmono.injective (by simpa [Nat.nth_prime_two_eq_five] using hq5)
  omega

set_option linter.style.formal_proof_palomar false in
/--
Any subsequence a(n .. n+m) with n > 2 (as to exclude the
untypical primes 2 and 3) should occur infinitely many times at other starting points k.

This is false. The five-term block starting at $n = 3$ is $(2,4,2,4,2)$, and a congruence
modulo $5$ shows that it occurs only at $n = 3$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/epoch-research/LeanOpenProblems-results/blob/f02efd9a8c5fc6a735d2a90c33e24f7278ce0ffc/runs/oeis-full-50usd-oai-jajpvieznaevpoyg/prime_gap_subsequences_occur_infinitely_often/Submission/Spec.lean#L134"]
theorem conjecture :
    ¬ ∀ (n m : ℕ), n ≥ 3 →
      Set.Infinite {k : ℕ | gapSubsequence k (m + 1) = gapSubsequence n (m + 1)} := by
  intro hall
  have hinf := hall 3 4 (by omega)
  have hgap3 : gapSubsequence 3 5 = [2, 4, 2, 4, 2] := by
    simp [gapSubsequence, List.range_succ, a_3, a_4, a_5, a_6, a_7]
  have hsub : {k : ℕ | gapSubsequence k 5 = gapSubsequence 3 5} ⊆ Set.Iic 3 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; exact Nat.zero_le 3
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [Set.mem_ofPred_eq, hgap3] at hk
      simp only [gapSubsequence, List.range_succ, List.range_zero,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append,
        Nat.add_zero, List.cons.injEq, and_true] at hk
      obtain ⟨g0, g1, g2, g3, g4⟩ := hk
      have hk3 : k = 3 := eq_three_of_gaps hk1 g0 g1 g2 g3 g4
      subst hk3
      exact Set.mem_Iic.mpr le_rfl
  exact hinf ((Set.finite_Iic 3).subset hsub)

end OeisA1223
