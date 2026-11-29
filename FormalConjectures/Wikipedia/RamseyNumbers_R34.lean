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
# Verified Solution: `RamseyNumbers.ramsey_number_three_four`

Source shard: `FormalConjectures/Wikipedia/RamseyNumbers.lean`
Theorem solved: `RamseyNumbers.ramsey_number_three_four` ($R(3, 4) = 9$).
- Lower bound: the 3-regular circulant graph on $\mathbb{Z}/8\mathbb{Z}$ with step set $\{1, 4, 7\}$
  is triangle-free and has independence number $3$.
- Upper bound: any $K_3$-free graph on $9$ vertices with $\alpha(G) \le 3$ has $\Delta(G) \le 3$
  and $\Delta(G^c) \le R(3,3) - 1 = 5$, forcing $G$ to be $3$-regular on $9$ vertices,
  contradicting the handshaking lemma ($9 \cdot 3 = 27$ is odd).
Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

namespace RamseyNumbers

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

private lemma isGraphRamsey_six_three_three : IsGraphRamsey 6 3 3 := by
  classical
  intro G ⟨hG, hGc⟩
  let v₀ : Fin 6 := 0
  let U : Finset (Fin 6) := Finset.univ.erase v₀
  let A : Finset (Fin 6) := U.filter (fun u => G.Adj v₀ u)
  let B : Finset (Fin 6) := U.filter (fun u => ¬ G.Adj v₀ u)
  have hU : U.card = 5 := by simp [U]
  have hsum : A.card + B.card = 5 := by
    simpa [A, B, hU] using
      Finset.card_filter_add_card_filter_not (s := U) (p := fun u => G.Adj v₀ u)
  have hcases : 3 ≤ A.card ∨ 3 ≤ B.card := by omega
  rcases hcases with hA | hB
  · obtain ⟨t, htA, ht3⟩ := Finset.exists_subset_card_eq hA
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    have ha0 : G.Adj v₀ a := (Finset.mem_filter.mp (htA (by simp))).2
    have hb0 : G.Adj v₀ b := (Finset.mem_filter.mp (htA (by simp))).2
    have hc0 : G.Adj v₀ c := (Finset.mem_filter.mp (htA (by simp))).2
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
              | exact absurd rfl hxy | exact ⟨hxy, h1⟩ | exact ⟨hxy, fun h => h1 h.symm⟩
              | exact ⟨hxy, h2⟩ | exact ⟨hxy, fun h => h2 h.symm⟩
              | exact ⟨hxy, h3⟩ | exact ⟨hxy, fun h => h3 h.symm⟩
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  · obtain ⟨t, htB, ht3⟩ := Finset.exists_subset_card_eq hB
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    have hva : v₀ ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp (htB (by simp))).1).1.symm
    have hvb : v₀ ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (htB (by simp))).1).1.symm
    have hvc : v₀ ≠ c := (Finset.mem_erase.mp (Finset.mem_filter.mp (htB (by simp))).1).1.symm
    have ha0 : (Gᶜ).Adj v₀ a := ⟨hva, (Finset.mem_filter.mp (htB (by simp))).2⟩
    have hb0 : (Gᶜ).Adj v₀ b := ⟨hvb, (Finset.mem_filter.mp (htB (by simp))).2⟩
    have hc0 : (Gᶜ).Adj v₀ c := ⟨hvc, (Finset.mem_filter.mp (htB (by simp))).2⟩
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
        · have hab_g : G.Adj a b := by by_contra h; exact h1 ⟨hab, h⟩
          have hac_g : G.Adj a c := by by_contra h; exact h2 ⟨hac, h⟩
          have hbc_g : G.Adj b c := by by_contra h; exact h3 ⟨hbc, h⟩
          refine hG {a, b, c} ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals first | exact absurd rfl hxy | exact hab_g | exact hab_g.symm | exact hac_g | exact hac_g.symm | exact hbc_g | exact hbc_g.symm
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- The 3-regular circulant graph on `Fin 8` with step set `{1, 4, 7}`. -/
private def circulant8 : SimpleGraph (Fin 8) where
  Adj u v :=
    (v.val + 8 - u.val) % 8 = 1 ∨ (v.val + 8 - u.val) % 8 = 4 ∨ (v.val + 8 - u.val) % 8 = 7
  symm := ⟨fun u v h => by
    have hu := u.isLt
    have hv := v.isLt
    omega⟩
  loopless := ⟨fun u h => by
    have hu := u.isLt
    omega⟩

private lemma not_isGraphRamsey_eight_three_four : ¬ IsGraphRamsey 8 3 4 := by
  intro h
  refine h circulant8 ⟨?_, ?_⟩
  · -- Triangle-free: no three elements of {1, 4, 7} sum to 0 mod 8
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 : circulant8.Adj a b := hs.1 (by simp) (by simp) hab
    have h2 : circulant8.Adj b c := hs.1 (by simp) (by simp) hbc
    have h3 : circulant8.Adj c a := hs.1 (by simp) (by simp) hac.symm
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    dsimp only [circulant8] at h1 h2 h3
    omega
  · -- Independence number ≤ 3: every 4-independent set must hit each antipodal pair {i, i+4}
    intro s hs
    let proj : Fin 8 → Fin 4 := fun x => ⟨x.val % 4, Nat.mod_lt _ (by omega)⟩
    have hinj : Set.InjOn proj (s : Set (Fin 8)) := by
      intro u hu v hv heq
      by_contra huv
      have hnc : (circulant8ᶜ).Adj u v := hs.1 hu hv huv
      have hval : u.val % 4 = v.val % 4 := congrArg Fin.val heq
      have hu8 := u.isLt; have hv8 := v.isLt
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hadj : circulant8.Adj u v := by
        dsimp only [circulant8]
        right; left; omega
      exact hnc.2 hadj
    have hcard_img : (s.image proj).card = 4 := by
      rw [Finset.card_image_of_injOn hinj, hs.2]
    have himg_univ : s.image proj = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard_img)
    have hex : ∀ i : Fin 4, ∃ x ∈ s, proj x = i := fun i => by
      have hi : i ∈ s.image proj := by rw [himg_univ]; exact Finset.mem_univ i
      exact Finset.mem_image.mp hi
    obtain ⟨x₀, hx₀, hp₀⟩ := hex 0
    obtain ⟨x₁, hx₁, hp₁⟩ := hex 1
    obtain ⟨x₂, hx₂, hp₂⟩ := hex 2
    obtain ⟨x₃, hx₃, hp₃⟩ := hex 3
    have hmod0 : x₀.val % 4 = 0 := congrArg Fin.val hp₀
    have hmod1 : x₁.val % 4 = 1 := congrArg Fin.val hp₁
    have hmod2 : x₂.val % 4 = 2 := congrArg Fin.val hp₂
    have hmod3 : x₃.val % 4 = 3 := congrArg Fin.val hp₃
    have h01 : ¬ circulant8.Adj x₀ x₁ := (hs.1 hx₀ hx₁ (by intro h; subst h; omega)).2
    have h12 : ¬ circulant8.Adj x₁ x₂ := (hs.1 hx₁ hx₂ (by intro h; subst h; omega)).2
    have h23 : ¬ circulant8.Adj x₂ x₃ := (hs.1 hx₂ hx₃ (by intro h; subst h; omega)).2
    have h30 : ¬ circulant8.Adj x₃ x₀ := (hs.1 hx₃ hx₀ (by intro h; subst h; omega)).2
    have h0 := x₀.isLt; have h1 := x₁.isLt; have h2 := x₂.isLt; have h3 := x₃.isLt
    dsimp only [circulant8] at h01 h12 h23 h30
    omega

private lemma isGraphRamsey_nine_three_four : IsGraphRamsey 9 3 4 := by
  classical
  intro G ⟨hG, hGc⟩
  -- Every vertex has degree ≤ 3 in G
  have hdeg_le3 : ∀ v : Fin 9, G.degree v ≤ 3 := by
    intro v
    by_contra hgt
    have h4 : 4 ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨t, ht_sub, ht4⟩ := Finset.exists_subset_card_eq h4
    refine hGc t ⟨?_, ht4⟩
    intro x hx y hy hxy
    refine ⟨hxy, fun hxyG => ?_⟩
    have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp (ht_sub hx)
    have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp (ht_sub hy)
    have hnvx : v ≠ x := G.ne_of_adj hvx
    have hnvy : v ≠ y := G.ne_of_adj hvy
    refine hG {v, x, y} ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first | exact absurd rfl hab | exact hvx | exact hvy | exact hvx.symm | exact hvy.symm | exact hxyG | exact hxyG.symm
    · rw [Finset.card_insert_of_notMem (by simp [hnvx, hnvy]),
        Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  -- Every vertex has degree ≤ 5 in Gᶜ (by R(3, 3) = 6)
  have hcdeg_le5 : ∀ v : Fin 9, (Gᶜ).degree v ≤ 5 := by
    intro v
    by_contra hgt
    have h6 : 6 ≤ ((Gᶜ).neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨t, ht_sub, ht6⟩ := Finset.exists_subset_card_eq h6
    have e : Fin 6 ≃ t := (Fintype.equivFinOfCardEq (by simp [ht6])).symm
    let emb : Fin 6 ↪ Fin 9 := e.toEmbedding.trans (Function.Embedding.subtype _)
    let H : SimpleGraph (Fin 6) := G.comap emb
    refine isGraphRamsey_six_three_three H ⟨?_, ?_⟩
    · intro s hs
      have hGemb : H ↪g G := SimpleGraph.Embedding.comap emb G
      exact SimpleGraph.CliqueFree.comap hGemb.isContained hG s hs
    · intro s hs
      let s' : Finset (Fin 9) := s.map emb
      have hv_notmem : v ∉ s' := by
        intro hv_mem
        rcases Finset.mem_map.mp hv_mem with ⟨u, _, hu⟩
        have hmem_t : emb u ∈ t := (e u).property
        rw [hu] at hmem_t
        have := (SimpleGraph.mem_neighborFinset (Gᶜ) v v).mp (ht_sub hmem_t)
        exact (Gᶜ).loopless.irrefl v this
      refine hGc (insert v s') ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx]
          rcases Finset.mem_map.mp hy with ⟨u, _, rfl⟩
          exact (SimpleGraph.mem_neighborFinset (Gᶜ) v (emb u)).mp (ht_sub (e u).property)
        · rw [hy]
          rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
          exact ((SimpleGraph.mem_neighborFinset (Gᶜ) v (emb u)).mp (ht_sub (e u).property)).symm
        · rcases Finset.mem_map.mp hx with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_map.mp hy with ⟨u₂, hu₂, rfl⟩
          have hu12 : u₁ ≠ u₂ := fun h => hxy (congrArg emb h)
          have hadj : (Hᶜ).Adj u₁ u₂ := hs.1 hu₁ hu₂ hu12
          exact ⟨hxy, hadj.2⟩
      · rw [Finset.card_insert_of_notMem hv_notmem, Finset.card_map, hs.2]
  -- Every vertex has G.degree v + (Gᶜ).degree v = 8, forcing G.degree v = 3 for all v
  have hdeg_eq3 : ∀ v : Fin 9, G.degree v = 3 := by
    intro v
    have hsum : G.degree v + (Gᶜ).degree v = 8 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have h1 : G.neighborFinset v = (Finset.univ.erase v).filter (fun u => G.Adj v u) := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨fun h => ⟨(G.ne_of_adj h).symm, h⟩, fun h => h.2⟩
      have h2 : (Gᶜ).neighborFinset v = (Finset.univ.erase v).filter (fun u => ¬ G.Adj v u) := by
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, and_true, SimpleGraph.compl_adj, ne_comm]
      rw [h1, h2, Finset.card_filter_add_card_filter_not]
      simp
    have h3 := hdeg_le3 v
    have h5 := hcdeg_le5 v
    omega
  -- Contradiction via the handshaking lemma: ∑ v, G.degree v = 27 is odd, but equals 2 * |E|
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsum27 : ∑ v : Fin 9, G.degree v = 27 := by
    simp [hdeg_eq3]
  omega

/-- $R(3,4) = 9$. -/
@[category research solved, AMS 5]
theorem ramsey_number_three_four : SimpleGraph.classicalRamsey 3 4 = 9 := by
  rw [classicalRamsey_eq_sInf']
  apply le_antisymm
  · exact Nat.sInf_le isGraphRamsey_nine_three_four
  · refine le_csInf ⟨9, isGraphRamsey_nine_three_four⟩ ?_
    intro m hm
    by_contra hlt
    exact not_isGraphRamsey_eight_three_four (isGraphRamsey_mono (by omega : m ≤ 8) hm)

end RamseyNumbers
