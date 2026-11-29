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
# Verified Solution: `RamseyNumbers.ramsey_number_three_three`

Source shard: `FormalConjectures/Wikipedia/RamseyNumbers.lean`
Theorem solved: `RamseyNumbers.ramsey_number_three_three` ($R(3, 3) = 6$).
Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

namespace RamseyNumbers

/--
`IsGraphRamsey n k l` means that for every simple graph `G` on `n` vertices, either
`G` contains a clique of size `k`, or `Gᶜ` contains a clique of size `l`.
-/
def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

private theorem isGraphRamsey_succ (n k l : ℕ) :
    IsGraphRamsey n k l → IsGraphRamsey (n + 1) k l := by
  intro h G
  let H : SimpleGraph (Fin n) := G.comap (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))
  have emb : H ↪g G := SimpleGraph.Embedding.comap (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) G
  have embc : (Hᶜ) ↪g (Gᶜ) := (SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun emb
  rintro ⟨hG, hGc⟩
  have hH : H.CliqueFree k := SimpleGraph.CliqueFree.comap emb.isContained hG
  have hHc : (Hᶜ).CliqueFree l := SimpleGraph.CliqueFree.comap embc.isContained hGc
  exact (h H) ⟨hH, hHc⟩

private theorem isGraphRamsey_mono {m n k l : ℕ} (hmn : m ≤ n) :
    IsGraphRamsey m k l → IsGraphRamsey n k l := by
  induction hmn with
  | refl => exact id
  | step _ ih => exact fun h => isGraphRamsey_succ _ k l (ih h)

private theorem classicalRamsey_eq_sInf' (k l : ℕ) :
    SimpleGraph.classicalRamsey k l = sInf {n : ℕ | IsGraphRamsey n k l} := by
  classical
  simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
    IsGraphRamsey, not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]

private def cycle5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> fin_cases u <;> simp at h⟩

private lemma not_isGraphRamsey_five_three_three : ¬ IsGraphRamsey 5 3 3 := by
  intro h
  refine h cycle5 ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 : cycle5.Adj a b := hs.1 (by simp) (by simp) hab
    have h2 : cycle5.Adj a c := hs.1 (by simp) (by simp) hac
    have h3 : cycle5.Adj b c := hs.1 (by simp) (by simp) hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [cycle5]
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 : (cycle5ᶜ).Adj a b := hs.1 (by simp) (by simp) hab
    have h2 : (cycle5ᶜ).Adj a c := hs.1 (by simp) (by simp) hac
    have h3 : (cycle5ᶜ).Adj b c := hs.1 (by simp) (by simp) hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [cycle5]

private lemma isGraphRamsey_six_three_three : IsGraphRamsey 6 3 3 := by
  classical
  intro G ⟨hG, hGc⟩
  let v₀ : Fin 6 := 0
  let U : Finset (Fin 6) := Finset.univ.erase v₀
  let A : Finset (Fin 6) := U.filter (fun u => G.Adj v₀ u)
  let B : Finset (Fin 6) := U.filter (fun u => ¬ G.Adj v₀ u)
  have hU : U.card = 5 := by
    simp [U]
  have hsum : A.card + B.card = 5 := by
    simpa [A, B, hU] using Finset.card_filter_add_card_filter_not (s := U) (p := fun u => G.Adj v₀ u)
  have hcases : 3 ≤ A.card ∨ 3 ≤ B.card := by omega
  rcases hcases with hA | hB
  · obtain ⟨t, htA, ht3⟩ := Finset.exists_subset_card_eq hA
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    have haA : a ∈ A := htA (by simp)
    have hbA : b ∈ A := htA (by simp)
    have hcA : c ∈ A := htA (by simp)
    have ha0 : G.Adj v₀ a := (Finset.mem_filter.mp haA).2
    have hb0 : G.Adj v₀ b := (Finset.mem_filter.mp hbA).2
    have hc0 : G.Adj v₀ c := (Finset.mem_filter.mp hcA).2
    have hva : v₀ ≠ a := G.ne_of_adj ha0
    have hvb : v₀ ≠ b := G.ne_of_adj hb0
    have hvc : v₀ ≠ c := G.ne_of_adj hc0
    by_cases h1 : G.Adj a b
    · refine hG {v₀, a, b} ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy | exact ha0 | exact hb0 | exact ha0.symm | exact hb0.symm | exact h1 | exact h1.symm
      · rw [Finset.card_insert_of_notMem (by simp [hva, hvb]),
          Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    · by_cases h2 : G.Adj a c
      · refine hG {v₀, a, c} ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first | exact absurd rfl hxy | exact ha0 | exact hc0 | exact ha0.symm | exact hc0.symm | exact h2 | exact h2.symm
        · rw [Finset.card_insert_of_notMem (by simp [hva, hvc]),
            Finset.card_insert_of_notMem (by simp [hac]), Finset.card_singleton]
      · by_cases h3 : G.Adj b c
        · refine hG {v₀, b, c} ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals first | exact absurd rfl hxy | exact hb0 | exact hc0 | exact hb0.symm | exact hc0.symm | exact h3 | exact h3.symm
          · rw [Finset.card_insert_of_notMem (by simp [hvb, hvc]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        · refine hGc {a, b, c} ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals first
              | exact absurd rfl hxy
              | exact ⟨hxy, h1⟩
              | exact ⟨hxy, fun h => h1 h.symm⟩
              | exact ⟨hxy, h2⟩
              | exact ⟨hxy, fun h => h2 h.symm⟩
              | exact ⟨hxy, h3⟩
              | exact ⟨hxy, fun h => h3 h.symm⟩
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  · obtain ⟨t, htB, ht3⟩ := Finset.exists_subset_card_eq hB
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    have haB : a ∈ B := htB (by simp)
    have hbB : b ∈ B := htB (by simp)
    have hcB : c ∈ B := htB (by simp)
    have hva : v₀ ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp haB).1).1.symm
    have hvb : v₀ ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp hbB).1).1.symm
    have hvc : v₀ ≠ c := (Finset.mem_erase.mp (Finset.mem_filter.mp hcB).1).1.symm
    have ha0 : (Gᶜ).Adj v₀ a := ⟨hva, (Finset.mem_filter.mp haB).2⟩
    have hb0 : (Gᶜ).Adj v₀ b := ⟨hvb, (Finset.mem_filter.mp hbB).2⟩
    have hc0 : (Gᶜ).Adj v₀ c := ⟨hvc, (Finset.mem_filter.mp hcB).2⟩
    by_cases h1 : (Gᶜ).Adj a b
    · refine hGc {v₀, a, b} ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy | exact ha0 | exact hb0 | exact ha0.symm | exact hb0.symm | exact h1 | exact h1.symm
      · rw [Finset.card_insert_of_notMem (by simp [hva, hvb]),
          Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    · by_cases h2 : (Gᶜ).Adj a c
      · refine hGc {v₀, a, c} ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first | exact absurd rfl hxy | exact ha0 | exact hc0 | exact ha0.symm | exact hc0.symm | exact h2 | exact h2.symm
        · rw [Finset.card_insert_of_notMem (by simp [hva, hvc]),
            Finset.card_insert_of_notMem (by simp [hac]), Finset.card_singleton]
      · by_cases h3 : (Gᶜ).Adj b c
        · refine hGc {v₀, b, c} ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals first | exact absurd rfl hxy | exact hb0 | exact hc0 | exact hb0.symm | exact hc0.symm | exact h3 | exact h3.symm
          · rw [Finset.card_insert_of_notMem (by simp [hvb, hvc]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        · have hab_g : G.Adj a b := by
            by_contra h; exact h1 ⟨hab, h⟩
          have hac_g : G.Adj a c := by
            by_contra h; exact h2 ⟨hac, h⟩
          have hbc_g : G.Adj b c := by
            by_contra h; exact h3 ⟨hbc, h⟩
          refine hG {a, b, c} ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals first | exact absurd rfl hxy | exact hab_g | exact hab_g.symm | exact hac_g | exact hac_g.symm | exact hbc_g | exact hbc_g.symm
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- $R(3,3) = 6$. -/
@[category research solved, AMS 5]
theorem ramsey_number_three_three : SimpleGraph.classicalRamsey 3 3 = 6 := by
  rw [classicalRamsey_eq_sInf']
  apply le_antisymm
  · exact Nat.sInf_le isGraphRamsey_six_three_three
  · refine le_csInf ⟨6, isGraphRamsey_six_three_three⟩ ?_
    intro m hm
    by_contra hlt
    exact not_isGraphRamsey_five_three_three (isGraphRamsey_mono (by omega : m ≤ 5) hm)

end RamseyNumbers
