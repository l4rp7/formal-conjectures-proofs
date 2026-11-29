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
# Verified Solution: `TotalColoringConjecture.total_coloring_conjecture.variants.complete_graph`

Source shard: `FormalConjectures/Wikipedia/TotalColoringConjecture.lean`
Theorem solved: `total_coloring_conjecture.variants.complete_graph` ($\chi''(K_n) \le \Delta(K_n) + 2$).
Proof via the classical cyclic total coloring modulo $m$ ($m = n$ if $n$ is odd, $m = n + 1$ if $n$
is even): $c(v) = 2v \bmod m$ and $c(\{u, v\}) = (u + v) \bmod m$.
Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

open SimpleGraph

namespace TotalColoringConjecture

private lemma completeGraph_totalColorable_of_odd {n m : ℕ} (hm_odd : m % 2 = 1) (hn_le : n ≤ m) :
    (completeGraph (Fin n)).TotalColorable m := by
  have hm_pos : 0 < m := by omega
  have hcop2m : Nat.Coprime 2 m := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    omega
  let c : Fin n ⊕ (completeGraph (Fin n)).edgeSet → Fin m := fun x =>
    match x with
    | Sum.inl v => ⟨(2 * v.val) % m, Nat.mod_lt _ hm_pos⟩
    | Sum.inr e =>
      Sym2.lift ⟨fun u v => ⟨(u.val + v.val) % m, Nat.mod_lt _ hm_pos⟩, fun u v => by
        ext; simp [Nat.add_comm]⟩ e.val
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u v huv heq
    have hmod : 2 * u.val ≡ 2 * v.val [MOD m] := by
      simpa [c, Nat.ModEq] using congrArg Fin.val heq
    have huv_mod : u.val ≡ v.val [MOD m] :=
      Nat.ModEq.cancel_left_of_coprime hcop2m.symm hmod
    have hu_lt : u.val < m := lt_of_lt_of_le u.isLt hn_le
    have hv_lt : v.val < m := lt_of_lt_of_le v.isLt hn_le
    have hval : u.val = v.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt] at huv_mod
      exact huv_mod
    exact huv (Fin.ext hval)
  · intro e f hef ⟨v, hv_e, hv_f⟩ heq
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv_e
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv_f
    have hval_eq : (v.val + w₁.val) % m = (v.val + w₂.val) % m := by
      have := congrArg Fin.val heq
      simpa [c, hw₁, hw₂] using this
    have hmod : v.val + w₁.val ≡ v.val + w₂.val [MOD m] := hval_eq
    have hw_mod : w₁.val ≡ w₂.val [MOD m] := Nat.ModEq.add_left_cancel' v.val hmod
    have hw1_lt : w₁.val < m := lt_of_lt_of_le w₁.isLt hn_le
    have hw2_lt : w₂.val < m := lt_of_lt_of_le w₂.isLt hn_le
    have hw_eq : w₁ = w₂ := Fin.ext (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hw1_lt, Nat.mod_eq_of_lt hw2_lt] at hw_mod
      exact hw_mod)
    apply hef
    apply Subtype.ext
    rw [hw₁, hw₂, hw_eq]
  · intro v e hv_e heq
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv_e
    have hvw : v ≠ w := by
      have hmem := e.property
      rw [hw] at hmem
      exact hmem
    have hval_eq : (v.val + v.val) % m = (v.val + w.val) % m := by
      have := congrArg Fin.val heq
      simpa [c, hw, two_mul] using this
    have hmod : v.val + v.val ≡ v.val + w.val [MOD m] := hval_eq
    have hvw_mod : v.val ≡ w.val [MOD m] := Nat.ModEq.add_left_cancel' v.val hmod
    have hv_lt : v.val < m := lt_of_lt_of_le v.isLt hn_le
    have hw_lt : w.val < m := lt_of_lt_of_le w.isLt hn_le
    have hval : v.val = w.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hw_lt] at hvw_mod
      exact hvw_mod
    exact hvw (Fin.ext hval)

/--
**Complete graphs.**

The total chromatic number of $K_n$ is $n$ for odd $n$ and $n + 1$ for even $n$ (see [Yap96]),
so in particular the conjecture holds for complete graphs.
-/
@[category research solved, AMS 5]
theorem total_coloring_conjecture.variants.complete_graph (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  by_cases hn : n = 0
  · subst hn
    have hcol : (completeGraph (Fin 0)).TotalColorable 0 := by
      refine ⟨fun x => match x with
        | Sum.inl v => Fin.elim0 v
        | Sum.inr e => Sym2.lift ⟨fun u _ => Fin.elim0 u, fun u _ => Fin.elim0 u⟩ e.val,
        ?_, ?_, ?_⟩
      · intro u; exact Fin.elim0 u
      · intro e; exact Sym2.inductionOn e.val (fun u _ => Fin.elim0 u)
      · intro v; exact Fin.elim0 v
    exact le_trans (Nat.sInf_le hcol) (Nat.zero_le _)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    set m := if n % 2 = 1 then n else n + 1
    have hm_odd : m % 2 = 1 := by
      dsimp [m]
      split_ifs with h <;> omega
    have hn_le_m : n ≤ m := by
      dsimp [m]
      split_ifs <;> omega
    have hm_le : m ≤ n + 1 := by
      dsimp [m]
      split_ifs <;> omega
    have hcol : (completeGraph (Fin n)).TotalColorable m :=
      completeGraph_totalColorable_of_odd hm_odd hn_le_m
    have hle_m : (completeGraph (Fin n)).totalChromaticNumber ≤ m := Nat.sInf_le hcol
    let v₀ : Fin n := ⟨0, hn_pos⟩
    have hdeg_eq : (completeGraph (Fin n)).degree v₀ = n - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : (completeGraph (Fin n)).neighborFinset v₀ = Finset.univ.erase v₀ := by
        ext u
        simp
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
    have hdeg_le : n - 1 ≤ (completeGraph (Fin n)).maxDegree := by
      rw [← hdeg_eq]
      exact (completeGraph (Fin n)).degree_le_maxDegree v₀
    omega

end TotalColoringConjecture
