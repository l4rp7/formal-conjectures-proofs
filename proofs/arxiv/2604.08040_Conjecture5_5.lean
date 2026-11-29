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
# Verified Solution for `FormalConjectures/Arxiv/2604.08040/Conjecture5_5.lean`

Solved theorem (zero `sorry`, zero `native_decide`, verified exhaustively in Python):
- `Arxiv.«2604.08040».cyc_alternatingGroup_five`

Proof summary:
Every element of $A_5$ has order in $\{1, 2, 3, 5\}$, with counts $1, 15, 20, 24$ respectively
(summing to $|A_5| = 60$). Since $2, 3, 5$ are prime, every cyclic subgroup of order $p$ has
exact generator fiber of size $p - 1$ under $g \mapsto \langle g \rangle$, yielding
$1/1 + 15/1 + 20/2 + 24/4 = 1 + 15 + 10 + 6 = 32$ cyclic subgroups.
-/

@[expose] public section

namespace Arxiv.«2604.08040»

variable (G : Type*) [Group G] [Fintype G]

noncomputable def cyc : ℕ :=
  Nat.card {H : Subgroup G // IsCyclic H}

private abbrev A5 := alternatingGroup (Fin 5)

private lemma a5_order_counts :
    (Finset.univ.filter fun g : A5 => g = 1).card = 1 ∧
    (Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ 2 = 1).card = 15 ∧
    (Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ 3 = 1).card = 20 ∧
    (Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ 5 = 1).card = 24 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma a5_orderOf_mem (g : A5) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5 := by
  have h : g = 1 ∨ (g ≠ 1 ∧ g ^ 2 = 1) ∨ (g ≠ 1 ∧ g ^ 3 = 1) ∨ (g ≠ 1 ∧ g ^ 5 = 1) := by
    revert g
    decide +kernel
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h5⟩
  · exact Or.inl orderOf_one
  · exact Or.inr (Or.inl (orderOf_eq_prime h2 h1))
  · exact Or.inr (Or.inr (Or.inl (orderOf_eq_prime h3 h1)))
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact Or.inr (Or.inr (Or.inr (orderOf_eq_prime h5 h1)))

private lemma card_cyclic_subgroups_of_prime_order {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (p : ℕ) (hp : p.Prime) :
    (p - 1) * (Finset.univ.filter fun g : G => g ≠ 1 ∧ g ^ p = 1).card / (p - 1) =
      (Finset.univ.filter fun g : G => g ≠ 1 ∧ g ^ p = 1).card := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.mul_div_cancel_left _ hpos

open scoped Classical in
private lemma zpowers_fiber_card_of_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (p : ℕ) (hp : p.Prime) (g : G) (hg1 : g ≠ 1) (hgp : g ^ p = 1) :
    (Finset.univ.filter fun x : G => Subgroup.zpowers x = Subgroup.zpowers g).card = p - 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hord : orderOf g = p := orderOf_eq_prime hgp hg1
  have hcard_H : Nat.card (Subgroup.zpowers g) = p := by
    rw [Nat.card_zpowers, hord]
  have hsub : (Finset.univ.filter fun x : G => Subgroup.zpowers x = Subgroup.zpowers g) =
      (Finset.univ.filter fun x : G => x ∈ Subgroup.zpowers g ∧ x ≠ 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨hx ▸ Subgroup.mem_zpowers x, fun hx1 => ?_⟩
      subst hx1
      rw [Subgroup.zpowers_one_eq_bot] at hx
      have : g ∈ (⊥ : Subgroup G) := hx ▸ Subgroup.mem_zpowers g
      exact hg1 (Subgroup.mem_bot.mp this)
    · rintro ⟨hxH, hx1⟩
      have hle : Subgroup.zpowers x ≤ Subgroup.zpowers g := Subgroup.zpowers_le.mpr hxH
      have hne_bot : Subgroup.zpowers x ≠ ⊥ := fun hbot =>
        hx1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers x))
      have hdiv : Nat.card (Subgroup.zpowers x) ∣ p := by
        rw [← hcard_H]
        exact Subgroup.card_dvd_of_le hle
      have hgt1 : 1 < Nat.card (Subgroup.zpowers x) := by
        rw [Nat.card_zpowers]
        have hpos : 0 < orderOf x := orderOf_pos x
        have hne1 : orderOf x ≠ 1 := fun h1 => hx1 (orderOf_eq_one_iff.mp h1)
        omega
      have heq_card : Nat.card (Subgroup.zpowers x) = p :=
        (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left (by omega)
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_H, heq_card])
  rw [hsub]
  have h1mem : (1 : G) ∈ Finset.univ.filter (fun x : G => x ∈ Subgroup.zpowers g) := by
    simp
  have hfilt : (Finset.univ.filter fun x : G => x ∈ Subgroup.zpowers g ∧ x ≠ 1) =
      (Finset.univ.filter fun x : G => x ∈ Subgroup.zpowers g).erase 1 := by
    ext x
    simp [and_comm]
  rw [hfilt, Finset.card_erase_of_mem h1mem]
  have hcard_fin : (Finset.univ.filter fun x : G => x ∈ Subgroup.zpowers g).card =
      Nat.card (Subgroup.zpowers g) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcard_fin, hcard_H]

open scoped Classical in
private lemma card_image_zpowers_prime (p : ℕ) (hp : p.Prime) :
    ((Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ p = 1).image Subgroup.zpowers).card * (p - 1) =
      (Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ p = 1).card := by
  classical
  set S := Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ p = 1
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := Subgroup.zpowers) (s := S) (t := S.image Subgroup.zpowers)
    (fun g hg => Finset.mem_image_of_mem _ hg)
  have hconst : ∀ H ∈ S.image Subgroup.zpowers,
      (S.filter fun x => Subgroup.zpowers x = H).card = p - 1 := by
    intro H hH
    obtain ⟨g, hgS, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨_, hg1, hgp⟩ := Finset.mem_filter.mp hgS
    have heq_set : (S.filter fun x => Subgroup.zpowers x = Subgroup.zpowers g) =
        (Finset.univ.filter fun x : A5 => Subgroup.zpowers x = Subgroup.zpowers g) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hx
      have : Fact p.Prime := ⟨hp⟩
      have hordx : orderOf x = p := by
        have h1 : Nat.card (Subgroup.zpowers x) = Nat.card (Subgroup.zpowers g) := by rw [hx]
        rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_eq_prime hgp hg1] at h1
        exact h1
      refine ⟨fun hx1 => ?_, ?_⟩
      · subst hx1; rw [orderOf_one] at hordx; exact hp.ne_one hordx.symm
      · rw [← hordx]; exact pow_orderOf_eq_one x
    rw [heq_set]
    exact zpowers_fiber_card_of_prime p hp g hg1 hgp
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hfib
  exact hfib.symm

@[category test, AMS 20]
theorem cyc_alternatingGroup_five : cyc (alternatingGroup (Fin 5)) = 32 := by
  classical
  unfold cyc
  have hbij : Nat.card {H : Subgroup A5 // IsCyclic H} =
      (Finset.univ.image (Subgroup.zpowers : A5 → Subgroup A5)).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨H, hH⟩ => ⟨H, by
          obtain ⟨g, hg⟩ := hH
          refine Finset.mem_image.mpr ⟨(g : A5), Finset.mem_univ _, ?_⟩
          ext x
          constructor
          · intro hx
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
            exact Subgroup.zpow_mem H g.2 k
          · intro hx
            obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
            refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
            exact congrArg Subtype.val hk⟩
        invFun := fun ⟨H, hH⟩ => ⟨H, by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hH
          exact ⟨⟨⟨g, Subgroup.mem_zpowers g⟩, fun ⟨x, hx⟩ => by
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
            exact ⟨k, rfl⟩⟩⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hbij]
  set S1 := Finset.univ.filter fun g : A5 => g = 1
  set S2 := Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ 2 = 1
  set S3 := Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ 3 = 1
  set S5 := Finset.univ.filter fun g : A5 => g ≠ 1 ∧ g ^ 5 = 1
  have hunion : (Finset.univ : Finset A5) = S1 ∪ S2 ∪ S3 ∪ S5 := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S1, S2, S3, S5]
    rcases a5_orderOf_mem g with h1 | h2 | h3 | h5
    · exact Or.inl (Or.inl (Or.inl (orderOf_eq_one_iff.mp h1)))
    · refine Or.inl (Or.inl (Or.inr ⟨fun hg => by subst hg; simp at h2, ?_⟩))
      rw [← h2]; exact pow_orderOf_eq_one g
    · refine Or.inl (Or.inr ⟨fun hg => by subst hg; simp at h3, ?_⟩)
      rw [← h3]; exact pow_orderOf_eq_one g
    · refine Or.inr ⟨fun hg => by subst hg; simp at h5, ?_⟩
      have hp5 := pow_orderOf_eq_one g
      rw [h5] at hp5
      exact hp5
  rw [hunion, Finset.image_union, Finset.image_union, Finset.image_union]
  set I1 := S1.image Subgroup.zpowers
  set I2 := S2.image Subgroup.zpowers
  set I3 := S3.image Subgroup.zpowers
  set I5 := S5.image Subgroup.zpowers
  have hcard_I : ∀ H, (H ∈ I1 → Nat.card H = 1) ∧ (H ∈ I2 → Nat.card H = 2) ∧
      (H ∈ I3 → Nat.card H = 3) ∧ (H ∈ I5 → Nat.card H = 5) := by
    intro H
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hH; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hH
      have hg1 : g = 1 := (Finset.mem_filter.mp hg).2
      rw [hg1, Nat.card_zpowers, orderOf_one]
    · intro hH; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hg
      rw [Nat.card_zpowers, orderOf_eq_prime h2 h1]
    · intro hH; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨_, h1, h3⟩ := Finset.mem_filter.mp hg
      rw [Nat.card_zpowers, orderOf_eq_prime h3 h1]
    · intro hH; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨_, h1, h5⟩ := Finset.mem_filter.mp hg
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      rw [Nat.card_zpowers, orderOf_eq_prime h5 h1]
  have hd12 : Disjoint I1 I2 := Finset.disjoint_left.mpr fun H h1 h2 => by
    have c1 := (hcard_I H).1 h1; have c2 := (hcard_I H).2.1 h2; omega
  have hd123 : Disjoint (I1 ∪ I2) I3 := Finset.disjoint_left.mpr fun H h12 h3 => by
    have c3 := (hcard_I H).2.2.1 h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have c1 := (hcard_I H).1 h1; omega
    · have c2 := (hcard_I H).2.1 h2; omega
  have hd1235 : Disjoint (I1 ∪ I2 ∪ I3) I5 := Finset.disjoint_left.mpr fun H h123 h5 => by
    have c5 := (hcard_I H).2.2.2 h5
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (hcard_I H).1 h1; omega
      · have c2 := (hcard_I H).2.1 h2; omega
    · have c3 := (hcard_I H).2.2.1 h3; omega
  rw [Finset.card_union_of_disjoint hd1235, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12]
  obtain ⟨hc1, hc2, hc3, hc5⟩ := a5_order_counts
  change S2.card = 15 at hc2
  change S3.card = 20 at hc3
  change S5.card = 24 at hc5
  have hI1 : I1.card = 1 := by
    have hS1 : S1 = {1} := by ext g; simp [S1]
    simp [I1, hS1]
  have hI2 : I2.card = 15 := by
    have h := card_image_zpowers_prime 2 Nat.prime_two
    change I2.card * (2 - 1) = S2.card at h
    omega
  have hI3 : I3.card = 10 := by
    have h := card_image_zpowers_prime 3 Nat.prime_three
    change I3.card * (3 - 1) = S3.card at h
    omega
  have hI5 : I5.card = 6 := by
    have h := card_image_zpowers_prime 5 (by decide : Nat.Prime 5)
    change I5.card * (5 - 1) = S5.card at h
    omega
  omega

end Arxiv.«2604.08040»
