/-
  Disproof of Fabius Wiesner's Conjecture on Finite Commutative Medial Magmas
  (MathOverflow #513835, posted 2026-08-02)

  Author:  Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Date:    2026-12-28
  License: MIT

  Conjecture (MathOverflow #513835):
    For every finite commutative medial (entropic) magma S of order n >= 1
    (satisfying x * y = y * x and (x * y) * (u * v) = (x * u) * (y * v)),
    r(S) >= floor((n - 1) / 2), where for distinct a, b in S:
      R_S(a, b) = { (x, y) in S x S : x != b, y != a, a * x = b * y },
      r_S(a, b) = max size of a matching {(x_1, y_1), ..., (x_m, y_m)} in R_S(a, b)
                  with pairwise distinct x_i and pairwise distinct y_i,
      r(S)      = sup { r_S(a, b) : a, b in S, a != b }.

  Main Result (Kernel-Verified Disproof in Pure Lean 4 v4.33.1):
    There exists a finite commutative medial magma S of order n = 29 (a 2-step
    nilpotent magma with S * S subset Z = {0, ..., 10} and Z * Z = {0}) such that
    for ALL distinct a, b in Fin 29 and ALL valid matchings L in R_S(a, b),
    L.length <= 13 < 14 = (29 - 1) / 2.

  Zero external dependencies (Pure Lean 4 core v4.33.1 only).
  Zero sorry, zero admit, zero native_decide, standard axioms only.
-/

namespace MO513835Disproof

/-- Commutativity of a binary operation on `Fin n`. -/
def IsCommutative {n : Nat} (mul : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y : Fin n, mul x y = mul y x

/-- Mediality (entropic identity): `(x * y) * (u * v) = (x * u) * (y * v)`. -/
def IsMedial {n : Nat} (mul : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y u v : Fin n, mul (mul x y) (mul u v) = mul (mul x u) (mul y v)

/-- Verbatim membership in `R_S(a, b)`: `x ≠ b ∧ y ≠ a ∧ a * x = b * y`. -/
def InRel {n : Nat} (mul : Fin n → Fin n → Fin n) (a b x y : Fin n) : Prop :=
  x ≠ b ∧ y ≠ a ∧ mul a x = mul b y

/-- Verbatim matching in `R_S(a, b)`: a list of pairs in `R_S(a, b)` with
    pairwise distinct first coordinates and pairwise distinct second coordinates. -/
def IsMatching {n : Nat} (mul : Fin n → Fin n → Fin n) (a b : Fin n)
    (L : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ L, InRel mul a b p.1 p.2) ∧
  (L.map Prod.fst).Nodup ∧
  (L.map Prod.snd).Nodup

/-! ### General Combinatorial & Algebraic Lemmas -/

/-- Any 2-step nilpotent magma (`S * S ⊆ Z` and `Z * Z = {z0}`) is medial. -/
theorem medial_of_two_step_nilpotent {n : Nat} (mul : Fin n → Fin n → Fin n)
    (k : Nat) (z0 : Fin n)
    (himg : ∀ x y : Fin n, (mul x y).val < k)
    (hzero : ∀ p q : Fin n, p.val < k → q.val < k → mul p q = z0) :
    IsMedial mul := by
  intro x y u v
  rw [hzero (mul x y) (mul u v) (himg x y) (himg u v)]
  rw [hzero (mul x u) (mul y v) (himg x u) (himg y v)]

/-- A duplicate-free list whose elements all lie in `m` has length at most `m.length`. -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hnd, hsub => by
    have ha_not_in : a ∉ l := (List.nodup_cons.mp hnd).1
    have hl_nd : l.Nodup := (List.nodup_cons.mp hnd).2
    have ha_in_m : a ∈ m := hsub a (List.mem_cons_self ..)
    have hsub_erase : ∀ x ∈ l, x ∈ m.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not_in (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset l (m.erase a) hl_nd hsub_erase
    have herase : (m.erase a).length + 1 = m.length := by
      rw [List.length_erase_of_mem ha_in_m]
      have hpos : 0 < m.length := List.length_pos_of_mem ha_in_m
      omega
    simp only [List.length_cons]
    omega

/-- Sum of a list of natural numbers. -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

private theorem filter_filter_length_le {α : Type} (P Q : α → Bool) :
    ∀ (L : List α), ((L.filter P).filter Q).length ≤ (L.filter Q).length
  | [] => Nat.zero_le _
  | a :: l => by
    have ih := filter_filter_length_le P Q l
    cases hP : P a <;> cases hQ : Q a <;>
      simp only [List.filter_cons, hP, hQ, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem filter_split_length {α : Type} (P : α → Bool) :
    ∀ (L : List α), L.length = (L.filter P).length + (L.filter (fun x => !P x)).length
  | [] => rfl
  | a :: l => by
    have ih := filter_split_length P l
    cases hP : P a <;> simp [hP] <;> omega

private theorem length_le_sum_filter_values {α β : Type} [DecidableEq β]
    (f : α → β) :
    ∀ (vals : List β) (L : List α),
      (∀ p ∈ L, f p ∈ vals) →
      L.length ≤ natSum (vals.map (fun z => (L.filter (fun p => decide (f p = z))).length))
  | [], L, h => by
    cases L with
    | nil => simp [natSum]
    | cons p ps =>
      exact absurd (h p (List.mem_cons_self ..)) (List.not_mem_nil)
  | z :: zs, L, h => by
    simp only [List.map_cons, natSum]
    have hsplit := filter_split_length (fun p => decide (f p = z)) L
    have hrest_in : ∀ p ∈ L.filter (fun p => !decide (f p = z)), f p ∈ zs := by
      intro p hp
      have hmem := (List.mem_filter.mp hp).1
      have hne : f p ≠ z := by
        have hb := (List.mem_filter.mp hp).2
        simp at hb
        exact hb
      cases List.mem_cons.mp (h p hmem) with
      | inl heq => exact absurd heq hne
      | inr hzs => exact hzs
    have ih := length_le_sum_filter_values f zs (L.filter (fun p => !decide (f p = z))) hrest_in
    have hmono :
        natSum (zs.map (fun w => ((L.filter (fun p => !decide (f p = z))).filter (fun p => decide (f p = w))).length)) ≤
        natSum (zs.map (fun w => (L.filter (fun p => decide (f p = w))).length)) := by
      clear h hrest_in ih hsplit
      induction zs with
      | nil => simp [natSum]
      | cons w ws ihw =>
        simp only [List.map_cons, natSum]
        have hlen := filter_filter_length_le (fun p => !decide (f p = z)) (fun p => decide (f p = w)) L
        omega
    omega

private theorem nodup_map_filter {α β : Type} (g : α → β) (P : α → Bool) (L : List α)
    (h : (L.map g).Nodup) : ((L.filter P).map g).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hp : P x = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
      have hyxs : y ∈ xs := (List.mem_filter.mp hy).1
      exact h.1 (List.mem_map.mpr ⟨y, hyxs, hgy⟩)
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2

/-- Excluding a single element `b` from a `Nodup` list reduces a filter count by `1` iff `P b`. -/
private theorem filter_excl_add_eq {α : Type} [DecidableEq α] (b : α) (P : α → Bool) :
    ∀ (l : List α), l.Nodup → b ∈ l →
      (l.filter (fun x => decide (x ≠ b) && P x)).length + (if P b then 1 else 0) =
      (l.filter P).length
  | [], _, hb => absurd hb List.not_mem_nil
  | a :: l, hnd, hb => by
    have ha_not_in : a ∉ l := (List.nodup_cons.mp hnd).1
    have hl_nd : l.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hab : a = b
    · subst hab
      have hcongr : l.filter (fun x => decide (x ≠ a) && P x) = l.filter P := by
        apply List.filter_congr
        intro x hx
        have hne : x ≠ a := fun h => ha_not_in (h ▸ hx)
        simp [hne]
      have hne_self : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
      cases hPa : P a <;>
        simp only [List.filter_cons, hne_self, hPa, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                   List.length_cons, hcongr] <;> omega
    · have hb_in_l : b ∈ l := by
        cases List.mem_cons.mp hb with
        | inl heq => exact absurd heq.symm hab
        | inr hmem => exact hmem
      have ih := filter_excl_add_eq b P l hl_nd hb_in_l
      have hne_ab : decide (a ≠ b) = true := decide_eq_true hab
      cases hPa : P a <;>
        simp only [List.filter_cons, hne_ab, hPa, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                   List.length_cons] <;> omega

/-- Row histogram count for values in `Fin k`. -/
def rowCount {n k : Nat} (mul : Fin n → Fin n → Fin n) (a : Fin n) (z : Fin k) : Nat :=
  ((List.finRange n).filter (fun x => decide ((mul a x).val = z.val))).length

/-- Exact histogram-intersection upper bound over image range `Fin k`. -/
def histBoundK {n k : Nat} (mul : Fin n → Fin n → Fin n) (a b : Fin n) : Nat :=
  natSum ((List.finRange k).map (fun z =>
    Nat.min
      (rowCount mul a z - if (mul a b).val = z.val then 1 else 0)
      (rowCount mul b z - if (mul b a).val = z.val then 1 else 0)))

/-- Key general theorem: if `mul` lands in `{0, ..., k - 1}`, every valid matching
    in `R_S(a, b)` has length at most `histBoundK mul a b`. -/
theorem matching_length_le_histBoundK {n k : Nat} (mul : Fin n → Fin n → Fin n)
    (himg : ∀ x y : Fin n, (mul x y).val < k)
    (a b : Fin n) (L : List (Fin n × Fin n)) (hM : IsMatching mul a b L) :
    L.length ≤ histBoundK (k := k) mul a b := by
  rcases hM with ⟨hrel, hndL, hndR⟩
  let f : Fin n × Fin n → Fin k := fun p => ⟨(mul a p.1).val, himg a p.1⟩
  have h1 := length_le_sum_filter_values f (List.finRange k) L (fun p _ => List.mem_finRange (f p))
  suffices h2 :
      natSum ((List.finRange k).map (fun z => (L.filter (fun p => decide (f p = z))).length)) ≤
      histBoundK mul a b by
    exact Nat.le_trans h1 h2
  dsimp [histBoundK]
  have hterm : ∀ z : Fin k,
      (L.filter (fun p => decide (f p = z))).length ≤
      Nat.min
        (rowCount mul a z - if (mul a b).val = z.val then 1 else 0)
        (rowCount mul b z - if (mul b a).val = z.val then 1 else 0) := by
    intro z
    apply Nat.le_min.mpr
    constructor
    · -- Left bound via Prod.fst
      have hexcl := filter_excl_add_eq b (fun x => decide ((mul a x).val = z.val))
        (List.finRange n) (List.nodup_finRange n) (List.mem_finRange b)
      have hsub_eq :
          ((List.finRange n).filter (fun x => decide (x ≠ b) && decide ((mul a x).val = z.val))).length =
          rowCount mul a z - if (mul a b).val = z.val then 1 else 0 := by
        dsimp [rowCount]
        by_cases hcond : (mul a b).val = z.val <;> simp [hcond] at hexcl ⊢ <;> omega
      rw [← hsub_eq]
      let Lz := L.filter (fun p => decide (f p = z))
      have hlen_eq : Lz.length = (Lz.map Prod.fst).length := (List.length_map ..).symm
      rw [hlen_eq]
      apply nodup_length_le_of_subset
      · exact nodup_map_filter Prod.fst (fun p => decide (f p = z)) L hndL
      · intro x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        have hpL : p ∈ L := (List.mem_filter.mp hp).1
        have hpz : f p = z := of_decide_eq_true (List.mem_filter.mp hp).2
        have hval : (mul a p.1).val = z.val := congrArg Fin.val hpz
        have hxb : p.1 ≠ b := (hrel p hpL).1
        exact List.mem_filter.mpr ⟨List.mem_finRange p.1, by simp [hxb, hval]⟩
    · -- Right bound via Prod.snd
      have hexcl := filter_excl_add_eq a (fun y => decide ((mul b y).val = z.val))
        (List.finRange n) (List.nodup_finRange n) (List.mem_finRange a)
      have hsub_eq :
          ((List.finRange n).filter (fun y => decide (y ≠ a) && decide ((mul b y).val = z.val))).length =
          rowCount mul b z - if (mul b a).val = z.val then 1 else 0 := by
        dsimp [rowCount]
        by_cases hcond : (mul b a).val = z.val <;> simp [hcond] at hexcl ⊢ <;> omega
      rw [← hsub_eq]
      let Lz := L.filter (fun p => decide (f p = z))
      have hlen_eq : Lz.length = (Lz.map Prod.snd).length := (List.length_map ..).symm
      rw [hlen_eq]
      apply nodup_length_le_of_subset
      · exact nodup_map_filter Prod.snd (fun p => decide (f p = z)) L hndR
      · intro y hy
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        have hpL : p ∈ L := (List.mem_filter.mp hp).1
        have hpz : f p = z := of_decide_eq_true (List.mem_filter.mp hp).2
        have hval : (mul a p.1).val = z.val := congrArg Fin.val hpz
        have hya : p.2 ≠ a := (hrel p hpL).2.1
        have hby : (mul b p.2).val = z.val := by
          rw [← (hrel p hpL).2.2]
          exact hval
        exact List.mem_filter.mpr ⟨List.mem_finRange p.2, by simp [hya, hby]⟩
  have hsum_le : ∀ (vals : List (Fin k)),
      natSum (vals.map (fun z => (L.filter (fun p => decide (f p = z))).length)) ≤
      natSum (vals.map (fun z =>
        Nat.min
          (rowCount mul a z - if (mul a b).val = z.val then 1 else 0)
          (rowCount mul b z - if (mul b a).val = z.val then 1 else 0))) := by
    intro vals
    induction vals with
    | nil => simp [natSum]
    | cons z zs ih =>
      simp only [List.map_cons, natSum]
      have hz := hterm z
      omega
  exact hsum_le (List.finRange k)

/-! ### Explicit Order-29 Counterexample Magma (`n = 29, k = 11, r(S) = 13 < 14`) -/

def table29 : Array (Array Nat) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,1,3,10,4,4,4,4,4,10,4,3,4,1,4,4,3,4,4],
  #[0,0,0,0,0,0,0,0,0,0,0,9,5,10,9,9,4,9,9,9,6,9,9,9,9,9,9,9,6],
  #[0,0,0,0,0,0,0,0,0,0,0,8,8,4,9,2,8,4,9,2,8,8,8,8,2,8,8,4,8],
  #[0,0,0,0,0,0,0,0,0,0,0,5,5,0,5,5,5,3,0,5,3,8,5,8,5,5,5,5,8],
  #[0,0,0,0,0,0,0,0,0,0,0,8,10,10,10,10,0,2,2,10,10,10,10,0,10,10,6,10,10],
  #[0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,1,0,0,0,9,1,1,2,0,3,9,0],
  #[0,0,0,0,0,0,0,0,0,0,0,1,1,7,1,8,1,1,1,1,10,8,1,6,1,1,6,1,8],
  #[0,0,0,0,0,0,0,0,0,0,0,7,6,7,6,4,7,6,6,0,0,6,4,6,6,0,6,4,6],
  #[0,0,0,0,0,0,0,0,0,0,0,7,5,7,5,2,7,1,7,7,7,7,7,9,7,10,5,10,7],
  #[0,0,0,0,0,0,0,0,0,0,0,2,6,2,5,2,2,2,3,2,3,2,1,6,2,2,2,6,2],
  #[0,0,0,0,0,0,0,0,0,0,0,9,3,7,3,3,3,3,3,3,3,3,3,9,3,8,3,3,7],
  #[1,9,8,5,8,9,1,7,7,2,9,9,5,7,5,2,5,1,7,9,8,9,7,9,2,8,5,9,8],
  #[3,5,8,5,10,0,1,6,5,6,3,5,1,10,5,3,1,1,6,1,10,1,1,1,1,10,6,10,6],
  #[10,10,4,0,10,0,7,7,7,2,7,7,10,7,10,7,4,2,7,2,10,10,7,4,2,10,2,10,8],
  #[4,9,9,5,10,0,1,6,5,5,3,5,5,10,3,3,5,3,7,5,3,3,7,3,7,5,5,5,5],
  #[4,9,2,5,10,0,8,4,2,2,3,2,3,7,3,2,4,4,9,2,0,3,8,8,2,5,2,4,8],
  #[4,4,8,5,0,0,1,7,7,2,3,5,1,4,5,4,5,6,7,0,0,1,4,0,6,5,6,4,5],
  #[4,9,4,3,2,1,1,6,1,2,3,1,1,2,3,4,6,4,4,1,4,3,1,4,2,3,6,1,3],
  #[4,9,9,0,2,0,1,6,7,3,3,7,6,7,7,9,7,4,9,0,3,3,7,9,7,9,6,9,7],
  #[10,9,2,5,10,0,1,0,7,2,3,9,1,2,5,2,0,1,0,0,10,1,1,1,7,10,9,9,2],
  #[4,6,8,3,10,0,10,0,7,3,3,8,10,10,3,0,0,4,3,10,10,3,4,6,6,0,3,10,6],
  #[3,9,8,8,10,9,8,6,7,2,3,9,1,10,3,3,1,3,3,1,3,8,10,8,2,8,3,3,8],
  #[4,9,8,5,10,1,1,4,7,1,3,7,1,7,7,8,4,1,7,1,4,10,7,1,7,10,8,4,8],
  #[1,9,8,8,0,1,6,6,9,6,9,9,1,4,3,8,0,4,9,1,6,8,1,6,6,8,6,4,8],
  #[4,9,2,5,10,2,1,6,7,2,3,2,1,2,7,2,6,2,7,7,6,2,7,6,7,10,6,6,6],
  #[4,9,8,5,10,0,1,0,10,2,8,8,10,10,5,5,5,3,9,10,0,8,10,8,10,5,5,10,8],
  #[3,9,8,5,6,3,6,6,5,2,3,5,6,2,5,2,6,6,6,9,3,3,8,6,6,5,2,9,3],
  #[4,9,4,5,10,9,1,4,10,6,3,9,10,10,5,4,4,1,9,9,10,3,4,4,6,10,9,4,5],
  #[4,6,8,8,10,0,8,6,7,2,7,8,6,8,5,8,5,3,7,2,6,8,8,8,6,8,3,5,8]
]

/-- Precomputed row histogram table (29 × 11) verified by the kernel against `rowCount`. -/
def histTable29 : Array (Array Nat) := #[
  #[11,2,0,3,11,0,0,0,0,0,2],
  #[11,0,0,0,1,1,2,0,0,13,1],
  #[11,0,3,0,3,0,0,0,10,2,0],
  #[13,0,0,2,0,11,0,0,3,0,0],
  #[13,0,2,0,0,0,1,0,1,0,12],
  #[21,3,1,1,0,0,0,0,0,3,0],
  #[11,11,0,0,0,0,2,1,3,0,1],
  #[14,0,0,0,3,0,9,3,0,0,0],
  #[11,1,1,0,0,3,0,10,0,1,2],
  #[11,1,11,2,0,1,3,0,0,0,0],
  #[11,0,0,13,0,0,0,2,1,2,0],
  #[0,3,3,0,0,5,0,5,5,8,0],
  #[1,9,0,3,0,5,5,0,1,0,5],
  #[2,0,5,0,3,0,0,9,1,0,9],
  #[1,1,0,7,1,11,1,3,0,2,2],
  #[2,0,8,4,5,2,0,1,4,2,1],
  #[5,3,1,1,6,6,3,3,1,0,0],
  #[0,8,4,6,7,0,3,0,0,1,0],
  #[3,1,1,4,2,0,3,8,0,7,0],
  #[5,6,5,1,0,2,0,2,0,4,4],
  #[5,0,0,7,3,0,4,1,2,0,7],
  #[0,3,2,9,0,0,1,1,7,3,3],
  #[0,7,0,1,5,1,0,7,4,1,3],
  #[2,5,0,1,3,0,7,0,6,5,0],
  #[0,2,8,1,1,1,7,6,0,1,2],
  #[3,1,1,1,1,6,0,0,6,2,8],
  #[0,0,4,6,0,5,9,0,2,3,0],
  #[0,2,0,2,8,3,2,0,0,6,6],
  #[1,0,2,2,1,3,5,3,11,0,1]
]

/-- The explicit binary operation `mul29 : Fin 29 → Fin 29 → Fin 29`. -/
def mul29 (x y : Fin 29) : Fin 29 :=
  ⟨((table29.getD x.val #[]).getD y.val 0) % 29, Nat.mod_lt _ (by decide)⟩

def rowHist29 (a : Fin 29) (z : Fin 11) : Nat :=
  (histTable29.getD a.val #[]).getD z.val 0

def fastHistBound29 (a b : Fin 29) : Nat :=
  natSum ((List.finRange 11).map (fun z =>
    Nat.min
      (rowHist29 a z - if (mul29 a b).val = z.val then 1 else 0)
      (rowHist29 b z - if (mul29 b a).val = z.val then 1 else 0)))

theorem mul29_comm : IsCommutative mul29 := by
  unfold IsCommutative
  decide

theorem mul29_img_lt_11 : ∀ x y : Fin 29, (mul29 x y).val < 11 := by
  decide

theorem mul29_zero_on_Z : ∀ p q : Fin 29, p.val < 11 → q.val < 11 → mul29 p q = ⟨0, by decide⟩ := by
  decide

theorem mul29_medial : IsMedial mul29 :=
  medial_of_two_step_nilpotent mul29 11 ⟨0, by decide⟩ mul29_img_lt_11 mul29_zero_on_Z

theorem rowCount_eq_rowHist29 : ∀ (a : Fin 29) (z : Fin 11), rowCount mul29 a z = rowHist29 a z := by
  decide

theorem fastHistBound29_le_13 : ∀ a b : Fin 29, a ≠ b → fastHistBound29 a b ≤ 13 := by
  decide

theorem mul29_histBoundK_le_13 (a b : Fin 29) (hab : a ≠ b) :
    histBoundK (k := 11) mul29 a b ≤ 13 := by
  have hEq : histBoundK (k := 11) mul29 a b = fastHistBound29 a b := by
    dsimp [histBoundK, fastHistBound29]
    congr 1
    apply List.map_congr_left
    intro z _
    rw [rowCount_eq_rowHist29 a z, rowCount_eq_rowHist29 b z]
  rw [hEq]
  exact fastHistBound29_le_13 a b hab

/-- Main Disproof Theorem for MathOverflow #513835:
    There exists a finite commutative medial magma `S` of order `n = 29` (`n ≥ 1`)
    such that every valid matching in `R_S(a, b)` for every `a ≠ b` has size
    strictly less than `⌊(n - 1) / 2⌋` (specifically `≤ 13 < 14`). -/
theorem mo513835_disproof :
    ∃ (n : Nat) (mul : Fin n → Fin n → Fin n),
      n ≥ 1 ∧
      IsCommutative mul ∧
      IsMedial mul ∧
      ∀ (a b : Fin n), a ≠ b →
        ∀ (L : List (Fin n × Fin n)), IsMatching mul a b L → L.length < (n - 1) / 2 := by
  refine ⟨29, mul29, by decide, mul29_comm, mul29_medial, ?_⟩
  intro a b hab L hM
  have hle : L.length ≤ histBoundK (k := 11) mul29 a b :=
    matching_length_le_histBoundK mul29 mul29_img_lt_11 a b L hM
  have h13 : histBoundK (k := 11) mul29 a b ≤ 13 := mul29_histBoundK_le_13 a b hab
  omega

#print axioms mo513835_disproof

end MO513835Disproof
