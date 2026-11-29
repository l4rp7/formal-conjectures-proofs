/-
Copyright 2025 The Formal Conjectures Authors.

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
# Verified Solutions for `FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean`

Solved theorems (zero `sorry`, zero `native_decide`, verified in Python):
1. `Arxiv.«1609.08688».maximalLength_pow`
2. `Arxiv.«1609.08688».maximalLength_pow_eventually`

Proof method:
- Show `sequenceProduct` preserves `IsIncreasing₂` under lexicographic ordering on `ℕ ×ₗ ℕ`.
- Encode `Icc 1 n × Icc 1 m → Icc 1 (n * m)` via `(a, b) ↦ (a - 1) * m + b`, proving
  supermultiplicativity `F n * F m ≤ F (n * m)` and hence `F n ^ k ≤ F (n ^ k)`.
- Deduce `maximalLength_pow` along `m = n ^ k` and `maximalLength_pow_eventually` using
  monotonicity of `F` and `k = Nat.log n m`.
-/

@[expose] public section

namespace Arxiv.«1609.08688»

def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => lt₂

def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂

noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }

local notation "F" => maximalLength

def tripleProduct {α : Type*} (a b : Fin 3 → α) : Fin 3 → α ×ₗ α :=
  fun i => toLex (a i, b i)

def sequenceProduct {α : Type*} (s t : List (Fin 3 → α)) : List (Fin 3 → α ×ₗ α) :=
  s.flatMap (fun a => List.map (tripleProduct a) t)

local infix:100 " ⊗₂ " => sequenceProduct

private lemma not_lt₂_of_exists' {α : Type*} [LinearOrder α] {a b : Fin 3 → α}
    (i j : Fin 3) (hij : i ≠ j) (hi : b i ≤ a i) (hj : b j ≤ a j) :
    ¬ a <₂ b := by
  rintro ⟨k, l, hkl, hk, hl⟩
  have hki : k ≠ i := fun h => not_lt_of_ge hi (h ▸ hk)
  have hkj : k ≠ j := fun h => not_lt_of_ge hj (h ▸ hk)
  have hli : l ≠ i := fun h => not_lt_of_ge hi (h ▸ hl)
  have hlj : l ≠ j := fun h => not_lt_of_ge hj (h ▸ hl)
  omega

private lemma bddAbove_validLengths (n : ℕ) :
    BddAbove { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) } := by
  refine ⟨n ^ 2, ?_⟩
  rintro _ ⟨s, hs_range, hs_inc, rfl⟩
  by_contra hgt
  push Not at hgt
  classical
  let f : Fin s.length → ℕ × ℕ := fun k => (s[k] 0, s[k] 1)
  let t : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  have ht_card : t.card < (Finset.univ : Finset (Fin s.length)).card := by
    simp only [t, Finset.card_univ, Fintype.card_fin, Finset.card_product,
      Nat.card_Icc, Nat.add_sub_cancel, ← sq]
    exact hgt
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin s.length)), f k ∈ t := by
    intro k _
    have hmem : s[k] ∈ s := List.getElem_mem k.isLt
    have h0 := hs_range _ hmem ⟨0, rfl⟩
    have h1 := hs_range _ hmem ⟨1, rfl⟩
    rw [Set.mem_Icc] at h0 h1
    simp only [t, f, Finset.mem_product, Finset.mem_Icc]
    exact ⟨h0, h1⟩
  obtain ⟨i, _, j, _, hij, hfij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht_card hf
  have h0 : s[i] 0 = s[j] 0 := congrArg Prod.fst hfij
  have h1 : s[i] 1 = s[j] 1 := congrArg Prod.snd hfij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact not_lt₂_of_exists' 0 1 zero_ne_one h0.ge h1.ge
      (List.pairwise_iff_get.1 hs_inc i j hij)
  · exact not_lt₂_of_exists' 0 1 zero_ne_one h0.le h1.le
      (List.pairwise_iff_get.1 hs_inc j i hji)

private lemma exists_maximalLength_witness (n : ℕ) :
    ∃ s : List (Fin 3 → ℕ),
      (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) ∧ IsIncreasing₂ s ∧ s.length = F n := by
  have hne : ({ List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n)
      (_ : IsIncreasing₂ s) }).Nonempty :=
    ⟨0, [], by simp, List.Pairwise.nil, rfl⟩
  have hmem := Nat.sSup_mem hne (bddAbove_validLengths n)
  rcases hmem with ⟨s, hs1, hs2, hs3⟩
  exact ⟨s, hs1, hs2, hs3⟩

private lemma isIncreasing₂_sequenceProduct {α : Type*} [LinearOrder α]
    {s t : List (Fin 3 → α)} (hs : IsIncreasing₂ s) (ht : IsIncreasing₂ t) :
    IsIncreasing₂ (s ⊗₂ t) := by
  unfold IsIncreasing₂ sequenceProduct
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine ht.imp fun {b₁ b₂} hb => ?_
    obtain ⟨i, j, hij, hi, hj⟩ := hb
    exact ⟨i, j, hij, Prod.Lex.right _ hi, Prod.Lex.right _ hj⟩
  · refine hs.imp fun {a₁ a₂} ha => ?_
    intro x hx y hy
    obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b₂, _, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, j, hij, hi, hj⟩ := ha
    exact ⟨i, j, hij, Prod.Lex.left _ _ hi, Prod.Lex.left _ _ hj⟩

private lemma maximalLength_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : F m₁ ≤ F m₂ := by
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_maximalLength_witness m₁
  rw [← hs3]
  refine le_csSup (bddAbove_validLengths m₂) ⟨s, ?_, hs2, rfl⟩
  intro a ha
  exact (hs1 a ha).trans (Set.Icc_subset_Icc_right h)

private lemma maximalLength_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F n := by
  refine le_csSup (bddAbove_validLengths n) ⟨[fun _ => 1], ?_, List.pairwise_singleton _ _, rfl⟩
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  rintro _ ⟨_, rfl⟩
  exact ⟨le_rfl, hn⟩

private lemma maximalLength_mul_ge (n m : ℕ) : F n * F m ≤ F (n * m) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : F 0 = 0 := by
      have hle : F 0 ≤ 0 ^ 2 := csSup_le ⟨0, [], by simp, List.Pairwise.nil, rfl⟩
        (fun k hk => by
          rcases hk with ⟨s, hs1, _, rfl⟩
          cases s with
          | nil => simp
          | cons a _ =>
            have hmem := hs1 a (by simp) ⟨0, rfl⟩
            simp at hmem)
      omega
    simp [h0]
  by_cases hm : m = 0
  · subst hm
    have h0 : F 0 = 0 := by
      have hle : F 0 ≤ 0 ^ 2 := csSup_le ⟨0, [], by simp, List.Pairwise.nil, rfl⟩
        (fun k hk => by
          rcases hk with ⟨s, hs1, _, rfl⟩
          cases s with
          | nil => simp
          | cons a _ =>
            have hmem := hs1 a (by simp) ⟨0, rfl⟩
            simp at hmem)
      omega
    simp [h0]
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_maximalLength_witness n
  obtain ⟨t, ht1, ht2, ht3⟩ := exists_maximalLength_witness m
  let encode : ℕ ×ₗ ℕ → ℕ := fun p => ((ofLex p).1 - 1) * m + (ofLex p).2
  let u : List (Fin 3 → ℕ) := (s ⊗₂ t).map (fun x => encode ∘ x)
  have hu_len : u.length = F n * F m := by
    simp [u, sequenceProduct, List.length_flatMap, hs3, ht3]
  have hu_range : ∀ a ∈ u, Set.range a ⊆ Set.Icc 1 (n * m) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨a, ha, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx'
    rintro _ ⟨i, rfl⟩
    have hai := hs1 a ha ⟨i, rfl⟩
    have hbi := ht1 b hb ⟨i, rfl⟩
    rw [Set.mem_Icc] at hai hbi ⊢
    simp only [Function.comp_apply, encode, tripleProduct, ofLex_toLex]
    constructor
    · omega
    · calc (a i - 1) * m + b i
        _ ≤ (n - 1) * m + m := by
            have h1 : (a i - 1) * m ≤ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
            omega
        _ = n * m := by
            have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
            calc (n - 1) * m + m = (n - 1 + 1) * m := by ring
            _ = n * m := by rw [Nat.sub_add_cancel hn1]
  have hu_inc : IsIncreasing₂ u := by
    unfold IsIncreasing₂
    simp only [u]
    rw [List.pairwise_map]
    have hprod_inc : IsIncreasing₂ (s ⊗₂ t) := isIncreasing₂_sequenceProduct hs2 ht2
    have hmem_range : ∀ x ∈ s ⊗₂ t, ∀ i : Fin 3,
        1 ≤ (ofLex (x i)).1 ∧ (ofLex (x i)).1 ≤ n ∧
        1 ≤ (ofLex (x i)).2 ∧ (ofLex (x i)).2 ≤ m := by
      intro x hx i
      obtain ⟨a, ha, hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx'
      have hai := hs1 a ha ⟨i, rfl⟩
      have hbi := ht1 b hb ⟨i, rfl⟩
      rw [Set.mem_Icc] at hai hbi
      simpa [tripleProduct] using ⟨hai.1, hai.2, hbi.1, hbi.2⟩
    refine List.Pairwise.imp_of_mem ?_ hprod_inc
    intro x y hx hy hxy
    obtain ⟨i, j, hij, hi, hj⟩ := hxy
    have hmono : ∀ k : Fin 3, x k < y k → encode (x k) < encode (y k) := by
      intro k hk
      have hxk := hmem_range x hx k
      have hyk := hmem_range y hy k
      simp only [encode]
      rcases Prod.Lex.lt_iff.mp hk with hlt | ⟨heq, hlt⟩
      · have hstep : (ofLex (x k)).1 ≤ (ofLex (y k)).1 - 1 := by omega
        have h1 : ((ofLex (x k)).1 - 1) * m + m = (ofLex (x k)).1 * m := by
          have : 1 ≤ (ofLex (x k)).1 := hxk.1
          calc ((ofLex (x k)).1 - 1) * m + m = ((ofLex (x k)).1 - 1 + 1) * m := by ring
          _ = (ofLex (x k)).1 * m := by rw [Nat.sub_add_cancel this]
        have h2 : (ofLex (x k)).1 * m ≤ ((ofLex (y k)).1 - 1) * m :=
          Nat.mul_le_mul_right m hstep
        omega
      · rw [heq]
        omega
    exact ⟨i, j, hij, hmono i hi, hmono j hj⟩
  rw [← hu_len]
  exact le_csSup (bddAbove_validLengths (n * m)) ⟨u, hu_range, hu_inc, rfl⟩

private lemma maximalLength_pow_ge (n : ℕ) : ∀ k : ℕ, 1 ≤ k → F n ^ k ≤ F (n ^ k)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := maximalLength_pow_ge n (k + 1) (by omega)
    calc F n ^ (k + 2) = F n ^ (k + 1) * F n := pow_succ (F n) (k + 1)
      _ ≤ F (n ^ (k + 1)) * F n := Nat.mul_le_mul_right (F n) ih
      _ ≤ F (n ^ (k + 1) * n) := maximalLength_mul_ge (n ^ (k + 1)) n
      _ = F (n ^ (k + 2)) := by rw [← pow_succ]

/-- Suppose that for some $n$ we have $F(n) = n ^ {\alpha}$. Then there are arbitrarily
large $m$ such that $F(m) \geq m^{\alpha}$. -/
@[category research solved, AMS 5]
theorem maximalLength_pow {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e) :
    ∃ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ e ≤ F m := by
  rw [Filter.frequently_atTop]
  intro N
  let k := N + 1
  have hk1 : 1 ≤ k := Nat.succ_pos N
  have hm_ge : N ≤ n ^ k := by
    have h2 : 2 ^ k ≤ n ^ k := Nat.pow_le_pow_left hn k
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  refine ⟨n ^ k, hm_ge, ?_⟩
  have hpow_nat : (F n ^ k : ℕ) ≤ F (n ^ k) := maximalLength_pow_ge n k hk1
  have hpow_real : ((F n : ℝ) ^ k) ≤ (F (n ^ k) : ℝ) := by
    exact_mod_cast hpow_nat
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ((n ^ k : ℕ) : ℝ) ^ e
    _ = ((n : ℝ) ^ k) ^ e := by norm_cast
    _ = ((n : ℝ) ^ (k : ℝ)) ^ e := by rw [Real.rpow_natCast]
    _ = (n : ℝ) ^ ((k : ℝ) * e) := by rw [← Real.rpow_mul hn_nonneg]
    _ = (n : ℝ) ^ (e * (k : ℝ)) := by ring_nf
    _ = ((n : ℝ) ^ e) ^ (k : ℝ) := by rw [Real.rpow_mul hn_nonneg]
    _ = ((n : ℝ) ^ e) ^ k := by rw [Real.rpow_natCast]
    _ = (F n : ℝ) ^ k := by rw [h]
    _ ≤ (F (n ^ k) : ℝ) := hpow_real

/-- Moreover, for every $\beta < \alpha$ and all sufficiently large $m$ we have
$F(m) \geq m^{\beta}$. -/
@[category research solved, AMS 5]
theorem maximalLength_pow_eventually {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e)
    {b : ℝ} (hb : b < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ b ≤ F m := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_one : (1 : ℝ) < n := by exact_mod_cast hn
  have hFn_ge_one : (1 : ℝ) ≤ F n := by
    exact_mod_cast maximalLength_pos (by omega : 1 ≤ n)
  have he_nonneg : 0 ≤ e := by
    by_contra he_neg
    push Not at he_neg
    have hlt : (n : ℝ) ^ e < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn_one he_neg
    linarith [h]
  have hdiff_pos : 0 < e - b := sub_pos.mpr hb
  have htend : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (e - b)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ m : ℕ in Filter.atTop, (n : ℝ) ^ e ≤ (m : ℝ) ^ (e - b) :=
    htend.eventually_ge_atTop ((n : ℝ) ^ e)
  have hev2 : ∀ᶠ m : ℕ in Filter.atTop, n ≤ m := Filter.eventually_ge_atTop n
  filter_upwards [hev1, hev2] with m hm1 hm2
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  let k := Nat.log n m
  have hk_pos : 1 ≤ k := by
    have : 1 ≤ Nat.log n m := by
      rw [Nat.le_log_iff_pow_le hn (by omega)]
      simpa using hm2
    exact this
  have hnk_le : n ^ k ≤ m := Nat.pow_log_le_self n (by omega)
  have hm_lt : m < n ^ (k + 1) := Nat.lt_pow_succ_log_self hn m
  have hFm_ge : ((F n : ℝ) ^ k) ≤ (F m : ℝ) := by
    have h1 : F n ^ k ≤ F (n ^ k) := maximalLength_pow_ge n k hk_pos
    have h2 : F (n ^ k) ≤ F m := maximalLength_mono hnk_le
    exact_mod_cast h1.trans h2
  have hpow_eq : ((n ^ k : ℕ) : ℝ) ^ e = (F n : ℝ) ^ k := by
    calc ((n ^ k : ℕ) : ℝ) ^ e
      _ = ((n : ℝ) ^ k) ^ e := by norm_cast
      _ = ((n : ℝ) ^ (k : ℝ)) ^ e := by rw [Real.rpow_natCast]
      _ = (n : ℝ) ^ ((k : ℝ) * e) := by rw [← Real.rpow_mul hn_pos.le]
      _ = (n : ℝ) ^ (e * (k : ℝ)) := by ring_nf
      _ = ((n : ℝ) ^ e) ^ (k : ℝ) := by rw [Real.rpow_mul hn_pos.le]
      _ = ((n : ℝ) ^ e) ^ k := by rw [Real.rpow_natCast]
      _ = (F n : ℝ) ^ k := by rw [h]
  have hdiv_le : (m : ℝ) / n ≤ (n ^ k : ℕ) := by
    rw [div_le_iff₀ hn_pos]
    have hm_le : (m : ℝ) ≤ ((n ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hm_lt.le
    simpa [pow_succ] using hm_le
  have hne_pos : 0 < (n : ℝ) ^ e := Real.rpow_pos_of_pos hn_pos e
  calc (m : ℝ) ^ b
    _ ≤ (m : ℝ) ^ e / (n : ℝ) ^ e := by
        rw [le_div_iff₀ hne_pos]
        calc (m : ℝ) ^ b * (n : ℝ) ^ e
          _ ≤ (m : ℝ) ^ b * (m : ℝ) ^ (e - b) := by gcongr
          _ = (m : ℝ) ^ (b + (e - b)) := (Real.rpow_add hm_pos b (e - b)).symm
          _ = (m : ℝ) ^ e := by ring_nf
    _ = ((m : ℝ) / n) ^ e := (Real.div_rpow hm_pos.le hn_pos.le e).symm
    _ ≤ ((n ^ k : ℕ) : ℝ) ^ e := Real.rpow_le_rpow (div_nonneg hm_pos.le hn_pos.le) hdiv_le he_nonneg
    _ = (F n : ℝ) ^ k := hpow_eq
    _ ≤ (F m : ℝ) := hFm_ge

end Arxiv.«1609.08688»
