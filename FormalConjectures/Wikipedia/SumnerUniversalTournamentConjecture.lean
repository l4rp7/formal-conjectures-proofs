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
# Verified Solution: `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp`

Source shard: `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean`
Theorem solved: `sumner_conjecture.variants.sharp` (sharpness of the $2n - 2$ bound via the
out-star on $n$ vertices vs. the regular cyclic tournament on $2n - 3$ vertices).
Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

open SimpleGraph Digraph

namespace SumnerUniversalTournamentConjecture

/-- An **oriented tree**: a digraph that is an orientation of a tree. -/
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

/-- The digraph `D` **embeds** in `D'`: there is an injective digraph homomorphism `D →g D'`. -/
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

private def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private def outStar (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val = 0 ∧ v.val ≠ 0

private def cyclicTournament (n : ℕ) : Digraph (Fin (2 * n - 3)) where
  Adj u v :=
    0 < (v.val + (2 * n - 3) - u.val) % (2 * n - 3) ∧
    (v.val + (2 * n - 3) - u.val) % (2 * n - 3) ≤ n - 2

private lemma starGraph_isTree {n : ℕ} (hn : 2 ≤ n) : (starGraph n).IsTree := by
  let zero : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨zero⟩
  constructor
  · refine ⟨fun u v => ?_⟩
    have hreach : ∀ w : Fin n, (starGraph n).Reachable zero w := by
      intro w
      by_cases hw : w.val = 0
      · have : w = zero := Fin.ext hw
        subst this
        exact SimpleGraph.Reachable.refl zero
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)
    exact (hreach u).symm.trans (hreach v)
  · intro u p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    cases p with
    | nil => simp at hlen
    | @cons _ v₁ _ h₁ p₁ =>
      cases p₁ with
      | nil => simp at hlen
      | @cons _ v₂ _ h₂ p₂ =>
        cases p₂ with
        | nil => simp at hlen
        | @cons _ v₃ _ h₃ p₃ =>
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
          by_cases hu : u.val = 0
          · have hv1 : v₁.val ≠ 0 := by
              rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd hu h
            have hv2 : v₂.val = 0 := by
              rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hv1
              · exact h
            have hv2_eq_u : v₂ = u := Fin.ext (hv2.trans hu.symm)
            have hlast : u ∈ p₃.support := SimpleGraph.Walk.end_mem_support p₃
            have hnotmem : v₂ ∉ p₃.support :=
              (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
            exact hnotmem (hv2_eq_u ▸ hlast)
          · have hv1 : v₁.val = 0 := by
              rcases h₁ with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hu
              · exact h
            have hv2 : v₂.val ≠ 0 := by
              rcases h₂ with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd hv1 h
            have hv3 : v₃.val = 0 := by
              rcases h₃ with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hv2
              · exact h
            have hv1_eq_v3 : v₁ = v₃ := Fin.ext (hv1.trans hv3.symm)
            have hnotmem := (List.nodup_cons.mp hnodup).1
            apply hnotmem
            rw [hv1_eq_v3, ← SimpleGraph.Walk.cons_tail_support p₃]
            exact List.mem_cons_of_mem v₂ List.mem_cons_self

private lemma outStar_isOrientedTree {n : ℕ} (hn : 2 ≤ n) : IsOrientedTree (outStar n) := by
  refine ⟨starGraph n, starGraph_isTree hn, ?_, ?_⟩
  · intro u v h
    exact Or.inl h
  · intro u v huv
    rcases huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · simp [outStar, hu, hv]
    · simp [outStar, hu, hv]

private lemma cyclicTournament_isTournament {n : ℕ} (hn : 2 ≤ n) :
    (cyclicTournament n).IsTournament := by
  set M := 2 * n - 3
  have hM : 1 ≤ M := by omega
  constructor
  · intro v ⟨hpos, _⟩
    have hzero : (v.val + M - v.val) % M = 0 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    change 0 < (v.val + M - v.val) % M at hpos
    omega
  · intro u v huv
    have hu : u.val < M := u.isLt
    have hv : v.val < M := v.isLt
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    set d₁ := (v.val + M - u.val) % M
    set d₂ := (u.val + M - v.val) % M
    have hsum : d₁ + d₂ = M := by
      by_cases hlt : u.val < v.val
      · have hd1 : d₁ = v.val - u.val := by
          dsimp [d₁]
          have : v.val + M - u.val = (v.val - u.val) + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hd2 : d₂ = M - (v.val - u.val) := by
          dsimp [d₂]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        omega
      · have hgt : v.val < u.val := by omega
        have hd1 : d₁ = M - (u.val - v.val) := by
          dsimp [d₁]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hd2 : d₂ = u.val - v.val := by
          dsimp [d₂]
          have : u.val + M - v.val = (u.val - v.val) + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hd1_pos : 0 < d₁ := by
      by_cases hlt : u.val < v.val
      · dsimp [d₁]
        have : v.val + M - u.val = (v.val - u.val) + M := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · dsimp [d₁]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have hd1_lt : d₁ < M := Nat.mod_lt _ (by omega)
    have hd2_pos : 0 < d₂ := by omega
    simp only [cyclicTournament]
    change (0 < d₁ ∧ d₁ ≤ n - 2) ↔ ¬ (0 < d₂ ∧ d₂ ≤ n - 2)
    omega

/--
**The bound $2n - 2$ would be sharp.**

For every $n \ge 2$ there is an oriented tree on $n$ vertices — the out-star, with arcs from a
centre to the $n - 1$ other vertices — that embeds in no regular tournament on $2n - 3$ vertices:
every vertex of such a tournament has out-degree $n - 2 < n - 1$.
-/
@[category research solved, AMS 5]
theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G := by
  classical
  refine ⟨Fin n, inferInstance, inferInstance, outStar n, inferInstance,
    Fintype.card_fin n, outStar_isOrientedTree hn,
    Fin (2 * n - 3), inferInstance, inferInstance, cyclicTournament n, inferInstance,
    Fintype.card_fin (2 * n - 3), cyclicTournament_isTournament hn, ?_⟩
  rintro ⟨f, hf⟩
  set M := 2 * n - 3
  have hM : 0 < M := by omega
  let zero : Fin n := ⟨0, by omega⟩
  set c : Fin M := f zero
  let S : Finset (Fin M) := (Finset.univ.erase zero).image f
  let outSet : Finset (Fin M) :=
    (Finset.Icc 1 (n - 2)).image (fun k => ⟨(c.val + k) % M, Nat.mod_lt _ hM⟩)
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ zero),
      Finset.card_fin]
  have hout_card : outSet.card ≤ n - 2 := by
    calc outSet.card ≤ (Finset.Icc 1 (n - 2)).card := Finset.card_image_le
      _ = n - 2 := by rw [Nat.card_Icc]; omega
  have hsub : S ⊆ outSet := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    have hw_ne : w.val ≠ 0 := by
      intro h0
      exact (Finset.mem_erase.mp hw).1 (Fin.ext h0)
    have hadj : (cyclicTournament n).Adj c (f w) := f.map_adj' ⟨rfl, hw_ne⟩
    set k := ((f w).val + M - c.val) % M
    have hk_mem : k ∈ Finset.Icc 1 (n - 2) := by
      rw [Finset.mem_Icc]
      exact ⟨hadj.1, hadj.2⟩
    refine Finset.mem_image.mpr ⟨k, hk_mem, ?_⟩
    apply Fin.ext
    dsimp [k]
    have hc_lt : c.val < M := c.isLt
    have hfw_lt : (f w).val < M := (f w).isLt
    have hmod : (c.val + ((f w).val + M - c.val) % M) % M = (f w).val := by
      rw [Nat.add_mod_mod]
      have hadd : c.val + ((f w).val + M - c.val) = (f w).val + M := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hfw_lt]
    exact hmod
  have hle : S.card ≤ outSet.card := Finset.card_le_card hsub
  omega

end SumnerUniversalTournamentConjecture
