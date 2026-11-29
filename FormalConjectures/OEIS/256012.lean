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
# Partitions of $n$ into distinct non-squarefree parts for $n > 23$


a: Number of partitions of $n$ into distinct parts that are not squarefree.
This is the number of finite subsets of positive integers $P$ such that
$\sum_{k \in P} k = n$ and every element $k \in P$ is not squarefree.


*References:*
- [A256012](https://oeis.org/A256012)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/


@[expose] public section


namespace OeisA256012




open Nat Finset


/--
a: Number of partitions of $n$ into distinct parts that are not squarefree.
This is the number of finite subsets of positive integers $P$ such that
$\sum_{k \in P} k = n$ and every element $k \in P$ is not squarefree.
-/
def a (n : ℕ) : ℕ :=
  -- The parts must be $\le n$ to sum to $n$.
  -- This is $\{1, 2, \dots, n\}$
  let potential_parts : Finset ℕ := range (n + 1) \ {0}


  -- We count all subsets P of potential_parts that satisfy the sum and the property.
  card <| filter (fun P : Finset ℕ =>
    P.sum id = n ∧
    (∀ k ∈ P, ¬ Squarefree k)
  ) (powerset potential_parts)




@[category test, AMS 11]
lemma a_0 : a 0 = 1 := by decide


@[category test, AMS 11]
lemma a_1 : a 1 = 0 := by decide +kernel


@[category test, AMS 11]
lemma a_2 : a 2 = 0 := by decide +kernel


@[category test, AMS 11]
lemma a_3 : a 3 = 0 := by decide +kernel


@[category test, AMS 11]
lemma a_4 : a 4 = 1 := by decide +kernel




private lemma not_squarefree_of_mul_sq {d k : ℕ} (hd : d ≠ 1) (h : d * d ∣ k) :
    ¬ Squarefree k := by
  intro hsq
  exact hd (Nat.isUnit_iff.mp (hsq d h))


private lemma exists_binary_finset (m : ℕ) :
    ∃ S : Finset ℕ, S.sum (fun i => 2 ^ i) = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · exact ⟨∅, by simp [hm]⟩
    · obtain ⟨S', hS'⟩ := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega))
      let S1 := S'.image (· + 1)
      have h0 : 0 ∉ S1 := by
        simp [S1]
      have hsum1 : S1.sum (fun i => 2 ^ i) = 2 * (m / 2) := by
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        calc ∑ i ∈ S', 2 ^ (i + 1)
            = ∑ i ∈ S', 2 * 2 ^ i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
          _ = 2 * ∑ i ∈ S', 2 ^ i := by rw [← Finset.mul_sum]
          _ = 2 * (m / 2) := by rw [hS']
      by_cases hpar : m % 2 = 0
      · exact ⟨S1, by omega⟩
      · refine ⟨insert 0 S1, ?_⟩
        rw [Finset.sum_insert h0, hsum1]
        omega


private lemma exists_mult4_finset (m : ℕ) :
    ∃ Q : Finset ℕ, Q.sum id = 4 * m ∧ (∀ k ∈ Q, 0 < k ∧ 4 ∣ k ∧ ¬ Squarefree k) := by
  obtain ⟨S, hS⟩ := exists_binary_finset m
  let Q := S.image (fun i => 4 * 2 ^ i)
  have hinj : Function.Injective (fun i : ℕ => 4 * 2 ^ i) := by
    intro a b hab
    have hpow : 2 ^ a = 2 ^ b := by dsimp at hab; omega
    exact Nat.pow_right_injective (by omega) hpow
  refine ⟨Q, ?_, ?_⟩
  · rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    calc ∑ i ∈ S, 4 * 2 ^ i
        = 4 * ∑ i ∈ S, 2 ^ i := by rw [← Finset.mul_sum]
      _ = 4 * m := by rw [hS]
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    refine ⟨by positivity, ⟨2 ^ i, rfl⟩, ?_⟩
    exact not_squarefree_of_mul_sq (d := 2) (by omega) ⟨2 ^ i, by ring⟩


private lemma exists_nonsquarefree_partition (n : ℕ) (hn : n > 23) :
    ∃ P : Finset ℕ, P.sum id = n ∧ (∀ k ∈ P, 0 < k ∧ ¬ Squarefree k) := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨Q, hsum, hQ⟩ := exists_mult4_finset (n / 4)
    exact ⟨Q, by omega, fun k hk => ⟨(hQ k hk).1, (hQ k hk).2.2⟩⟩
  · obtain ⟨Q, hsum, hQ⟩ := exists_mult4_finset ((n - 9) / 4)
    have h9 : 9 ∉ Q := fun hmem => by
      have hdvd := (hQ 9 hmem).2.1
      omega
    refine ⟨insert 9 Q, ?_, ?_⟩
    · rw [Finset.sum_insert h9, id, hsum]; omega
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkQ
      · exact ⟨by omega, not_squarefree_of_mul_sq (d := 3) (by omega) ⟨1, by norm_num⟩⟩
      · exact ⟨(hQ k hkQ).1, (hQ k hkQ).2.2⟩
  · obtain ⟨Q, hsum, hQ⟩ := exists_mult4_finset ((n - 18) / 4)
    have h18 : 18 ∉ Q := fun hmem => by
      have hdvd := (hQ 18 hmem).2.1
      omega
    refine ⟨insert 18 Q, ?_, ?_⟩
    · rw [Finset.sum_insert h18, id, hsum]; omega
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkQ
      · exact ⟨by omega, not_squarefree_of_mul_sq (d := 3) (by omega) ⟨2, by norm_num⟩⟩
      · exact ⟨(hQ k hkQ).1, (hQ k hkQ).2.2⟩
  · obtain ⟨Q, hsum, hQ⟩ := exists_mult4_finset ((n - 27) / 4)
    have h27 : 27 ∉ Q := fun hmem => by
      have hdvd := (hQ 27 hmem).2.1
      omega
    refine ⟨insert 27 Q, ?_, ?_⟩
    · rw [Finset.sum_insert h27, id, hsum]; omega
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkQ
      · exact ⟨by omega, not_squarefree_of_mul_sq (d := 3) (by omega) ⟨3, by norm_num⟩⟩
      · exact ⟨(hQ k hkQ).1, (hQ k hkQ).2.2⟩


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: $a(n) > 0$ for $n > 23$.


A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/256012.wip.lean#L91"]
theorem a_pos_of_gt (n : ℕ) (hn : n > 23) : a n > 0 := by
  obtain ⟨P, hsum, hP⟩ := exists_nonsquarefree_partition n hn
  unfold a
  dsimp only
  change 0 < _
  rw [Finset.card_pos]
  refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hsum, fun k hk => (hP k hk).2⟩⟩
  intro k hk
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
  have hpos := (hP k hk).1
  have hle : k ≤ P.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hk
  omega


end OeisA256012