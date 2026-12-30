/-
  Second Adjacency Eigenvalue of Deterministic Apollonian Networks
  (Resolution of MathOverflow #516405: lim_{m → ∞} θ₂(G_m) / 2^{m/2} = √2)

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Lean Version: Pure Lean 4 v4.33.1 (zero Mathlib dependencies, zero custom axioms)
-/

namespace ApollonianEigenvalue

/-! ## Section 1: Elementary Rational Inequalities -/

theorem rat_natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have h1 : (a : Int) ≤ (b : Int) := Int.ofNat_le.mpr h
  exact Rat.intCast_le_intCast.mpr h1

theorem rat_natCast_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  have h1 : (a : Int) < (b : Int) := Int.ofNat_lt.mpr h
  exact Rat.intCast_lt_intCast.mpr h1

theorem rat_natCast_add (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  grind

theorem rat_natCast_mul (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  grind

theorem rat_sq_nonneg (z : Rat) : 0 ≤ z * z := by
  rcases @Rat.le_total 0 z with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -z := by grind
    have hmul := Rat.mul_nonneg hneg hneg
    have heq : (-z) * (-z) = z * z := by grind
    rw [← heq]
    exact hmul

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_zero_div (b : Rat) : (0 : Rat) / b = 0 := by
  rw [Rat.div_def]; grind

theorem rat_div_le_div_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt (Rat.inv_pos.mpr hc))

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    have h2 : b / c * c = b := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
    rw [h2] at h1
    exact h1
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    have h2 : a * c * c⁻¹ = a := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    rw [h2, ← Rat.div_def] at h1
    exact h1

theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    have h2 : a / c * c = a := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
    rw [h2] at h1
    exact h1
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    have h2 : b * c * c⁻¹ = b := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    rw [h2, ← Rat.div_def] at h1
    exact h1

theorem rat_div_le_div_of_le_denom {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  rw [rat_div_le_iff hc]
  have h1 : a / b * b = a := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
  have h2 := Rat.mul_le_mul_of_nonneg_left hbc (rat_div_nonneg ha hb)
  rw [h1] at h2
  exact h2

theorem am_gm_weighted (wu wv xu xv : Rat) (hwu : 0 < wu) (hwv : 0 < wv) :
    2 * xu * xv ≤ (wv / wu) * (xu * xu) + (wu / wv) * (xv * xv) := by
  have hsq : 0 ≤ (wv * xu - wu * xv) * (wv * xu - wu * xv) := rat_sq_nonneg _
  have hden : 0 < wu * wv := Rat.mul_pos hwu hwv
  have hdiv : 0 ≤ ((wv * xu - wu * xv) * (wv * xu - wu * xv)) / (wu * wv) :=
    rat_div_nonneg hsq hden
  have hwu0 : wu ≠ 0 := by grind
  have hwv0 : wv ≠ 0 := by grind
  have hid : ((wv * xu - wu * xv) * (wv * xu - wu * xv)) / (wu * wv) =
      (wv / wu) * (xu * xu) + (wu / wv) * (xv * xv) - 2 * xu * xv := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have hmul : (wu * wv)⁻¹ = wv⁻¹ * wu⁻¹ := by
      have : (wu * wv) * (wv⁻¹ * wu⁻¹) = 1 := by
        calc (wu * wv) * (wv⁻¹ * wu⁻¹)
            = wu * (wv * wv⁻¹) * wu⁻¹ := by grind
          _ = wu * 1 * wu⁻¹ := by rw [Rat.mul_inv_cancel _ hwv0]
          _ = wu * wu⁻¹ := by grind
          _ = 1 := Rat.mul_inv_cancel _ hwu0
      have hne : wu * wv ≠ 0 := by grind
      calc (wu * wv)⁻¹ = (wu * wv)⁻¹ * 1 := by grind
        _ = (wu * wv)⁻¹ * ((wu * wv) * (wv⁻¹ * wu⁻¹)) := by rw [this]
        _ = ((wu * wv)⁻¹ * (wu * wv)) * (wv⁻¹ * wu⁻¹) := by grind
        _ = 1 * (wv⁻¹ * wu⁻¹) := by rw [Rat.inv_mul_cancel _ hne]
        _ = wv⁻¹ * wu⁻¹ := by grind
    rw [hmul]
    have h1 : wv * wv⁻¹ = 1 := Rat.mul_inv_cancel _ hwv0
    have h2 : wu * wu⁻¹ = 1 := Rat.mul_inv_cancel _ hwu0
    have hexp : (wv * xu - wu * xv) * (wv * xu - wu * xv) * (wv⁻¹ * wu⁻¹) =
        (wv * wv⁻¹) * (wv * wu⁻¹ * (xu * xu)) +
        (wu * wu⁻¹) * (wu * wv⁻¹ * (xv * xv)) -
        2 * (wu * wu⁻¹) * (wv * wv⁻¹) * xu * xv := by grind
    rw [hexp, h1, h2]
    grind
  rw [hid] at hdiv
  grind

theorem pow_one_add_le_inv (x : Rat) (hx : 0 ≤ x) :
    ∀ k : Nat, (k : Rat) * x < 1 → (1 + x) ^ k ≤ 1 / (1 - (k : Rat) * x)
  | 0, _ => by
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0, Rat.pow_zero]
    have h1 : (1 : Rat) / (1 - 0 * x) = 1 := by rw [Rat.div_def]; grind
    rw [h1]
    exact Rat.le_refl
  | k + 1, hk => by
    have hk' : (k : Rat) * x < 1 := by
      have : (k : Rat) * x ≤ ((k + 1 : Nat) : Rat) * x := by
        have hnat : (k : Rat) ≤ ((k + 1 : Nat) : Rat) := rat_natCast_le (by omega)
        exact Rat.mul_le_mul_of_nonneg_right hnat hx
      grind
    have ih := pow_one_add_le_inv x hx k hk'
    have h1 : 0 < 1 - (k : Rat) * x := by grind
    have h2 : 0 < 1 - ((k + 1 : Nat) : Rat) * x := by grind
    have hstep : (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := by grind
    rw [hstep]
    have hmul : (1 + x) ^ k * (1 + x) ≤ (1 / (1 - (k : Rat) * x)) * (1 + x) :=
      Rat.mul_le_mul_of_nonneg_right ih (by grind)
    refine Rat.le_trans hmul ?_
    rw [rat_le_div_iff h2]
    have hre : (1 / (1 - (k : Rat) * x)) * (1 + x) * (1 - ((k + 1 : Nat) : Rat) * x) =
        ((1 + x) * (1 - ((k + 1 : Nat) : Rat) * x)) / (1 - (k : Rat) * x) := by
      rw [Rat.div_def, Rat.div_def]
      grind
    rw [hre, rat_div_le_iff h1, Rat.one_mul]
    have hx2 : 0 ≤ x * x := rat_sq_nonneg x
    have hk1 : (0 : Rat) ≤ ((k + 1 : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
    have hprod : 0 ≤ ((k + 1 : Nat) : Rat) * (x * x) := Rat.mul_nonneg hk1 hx2
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    rw [hcast] at hprod ⊢
    grind

theorem pow_one_add_le_two (x : Rat) (hx : 0 ≤ x) (k : Nat) (hk : 2 * (k : Rat) * x ≤ 1) :
    (1 + x) ^ k ≤ 2 := by
  have hlt : (k : Rat) * x < 1 := by
    have : 0 ≤ (k : Rat) * x := Rat.mul_nonneg (rat_natCast_le (Nat.zero_le k)) hx
    grind
  refine Rat.le_trans (pow_one_add_le_inv x hx k hlt) ?_
  have hpos : 0 < 1 - (k : Rat) * x := by grind
  rw [rat_div_le_iff hpos]
  grind

theorem one_le_pow_one_add (x : Rat) (hx : 0 ≤ x) : ∀ k : Nat, 1 ≤ (1 + x) ^ k
  | 0 => by rw [Rat.pow_zero]; exact Rat.le_refl
  | k + 1 => by
    have ih := one_le_pow_one_add x hx k
    have hstep : (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := by grind
    rw [hstep]
    have h1 : 1 * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      Rat.mul_le_mul_of_nonneg_right ih (by grind)
    grind

theorem rat_pow_two_pos (k : Nat) : (0 : Rat) < ((2 ^ k : Nat) : Rat) :=
  rat_natCast_lt (Nat.two_pow_pos k)

/-! ## Section 2: Apollonian Network Construction -/

structure ApollonianGraph where
  numVerts : Nat
  faces : List (Nat × Nat × Nat)
  edges : List (Nat × Nat)

def G0 : ApollonianGraph :=
  { numVerts := 4
    faces := [(0, 1, 3), (1, 2, 3), (2, 0, 3)]
    edges := [(0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (2, 3)] }

def subdivideFaces (vid : Nat) :
    List (Nat × Nat × Nat) → Nat × List (Nat × Nat × Nat) × List (Nat × Nat)
  | [] => (vid, [], [])
  | (u, v, x) :: rest =>
    let (vid', fs', es') := subdivideFaces (vid + 1) rest
    (vid', (u, v, vid) :: (v, x, vid) :: (x, u, vid) :: fs',
           (u, vid) :: (v, vid) :: (x, vid) :: es')

def stepGraph (G : ApollonianGraph) : ApollonianGraph :=
  let (n', fs', newEs) := subdivideFaces G.numVerts G.faces
  { numVerts := n'
    faces := fs'
    edges := G.edges ++ newEs }

def apollonian : Nat → ApollonianGraph
  | 0 => G0
  | m + 1 => stepGraph (apollonian m)

theorem subdivideFaces_fst (vid : Nat) (fs : List (Nat × Nat × Nat)) :
    (subdivideFaces vid fs).1 = vid + fs.length := by
  induction fs generalizing vid with
  | nil => simp [subdivideFaces]
  | cons f rest ih =>
    rcases f with ⟨u, v, x⟩
    simp only [subdivideFaces, List.length_cons]
    have h := ih (vid + 1)
    omega

theorem subdivideFaces_faces_len (vid : Nat) (fs : List (Nat × Nat × Nat)) :
    (subdivideFaces vid fs).2.1.length = 3 * fs.length := by
  induction fs generalizing vid with
  | nil => simp [subdivideFaces]
  | cons f rest ih =>
    rcases f with ⟨u, v, x⟩
    simp only [subdivideFaces, List.length_cons]
    have h := ih (vid + 1)
    rw [h]
    omega

theorem apollonian_faces_len (m : Nat) :
    (apollonian m).faces.length = 3 ^ (m + 1) := by
  induction m with
  | zero => simp [apollonian, G0]
  | succ m ih =>
    simp only [apollonian, stepGraph, subdivideFaces_faces_len, ih]
    rw [Nat.pow_succ (n := 3) (m := m + 1), Nat.mul_comm]

theorem apollonian_numVerts (m : Nat) :
    2 * (apollonian m).numVerts = 3 ^ (m + 1) + 5 := by
  induction m with
  | zero => simp [apollonian, G0]
  | succ m ih =>
    simp only [apollonian, stepGraph, subdivideFaces_fst, apollonian_faces_len]
    have hpow : 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

def validFace (n : Nat) (f : Nat × Nat × Nat) : Prop :=
  f.1 < n ∧ f.2.1 < n ∧ f.2.2 < n ∧ f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1

theorem subdivideFaces_valid (vid : Nat) (fs : List (Nat × Nat × Nat))
    (hfs : ∀ f ∈ fs, validFace vid f) :
    (∀ f ∈ (subdivideFaces vid fs).2.1, validFace (vid + fs.length) f) ∧
    (∀ e ∈ (subdivideFaces vid fs).2.2, e.1 < vid + fs.length ∧ e.2 < vid + fs.length ∧ e.1 < e.2) := by
  induction fs generalizing vid with
  | nil => simp [subdivideFaces]
  | cons f rest ih =>
    rcases f with ⟨u, v, x⟩
    have hf := hfs (u, v, x) (List.Mem.head rest)
    simp only [validFace] at hf
    rcases hf with ⟨hu, hv, hx, huv, hvx, hxu⟩
    have hrest : ∀ g ∈ rest, validFace (vid + 1) g := by
      intro g hg
      have hg' := hfs g (List.Mem.tail _ hg)
      simp only [validFace] at hg' ⊢
      omega
    rcases ih (vid + 1) hrest with ⟨ihf, ihe⟩
    have hlen : vid + ((u, v, x) :: rest).length = vid + 1 + rest.length := by simp; omega
    rw [hlen]
    constructor
    · intro g hg
      simp only [subdivideFaces, List.mem_cons] at hg
      rcases hg with rfl | rfl | rfl | hg
      · simp only [validFace]; omega
      · simp only [validFace]; omega
      · simp only [validFace]; omega
      · exact ihf g hg
    · intro e he
      simp only [subdivideFaces, List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · simp only; omega
      · simp only; omega
      · simp only; omega
      · exact ihe e he

theorem apollonian_valid (m : Nat) :
    (∀ f ∈ (apollonian m).faces, validFace (apollonian m).numVerts f) ∧
    (∀ e ∈ (apollonian m).edges, e.1 < (apollonian m).numVerts ∧ e.2 < (apollonian m).numVerts) := by
  induction m with
  | zero =>
    constructor
    · intro f hf
      simp only [apollonian, G0, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> (simp only [apollonian, G0, validFace]; omega)
    · intro e he
      simp only [apollonian, G0, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [apollonian, G0]; omega)
  | succ m ih =>
    rcases ih with ⟨ihf, ihe⟩
    simp only [apollonian, stepGraph, subdivideFaces_fst]
    rcases subdivideFaces_valid (apollonian m).numVerts (apollonian m).faces ihf with ⟨hf', he'⟩
    constructor
    · exact hf'
    · intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · rcases ihe e he with ⟨h1, h2⟩
        exact ⟨by omega, by omega⟩
      · rcases he' e he with ⟨h1, h2, _⟩
        exact ⟨h1, h2⟩

/-! ## Section 3: Quadratic Form & Collatz–Wielandt Bound -/

def quadForm (es : List (Nat × Nat)) (x : Nat → Rat) : Rat :=
  (es.map (fun e => 2 * x e.1 * x e.2)).sum

def normSq (n : Nat) (x : Nat → Rat) : Rat :=
  ((List.range n).map (fun v => x v * x v)).sum

def innerProd (n : Nat) (x y : Nat → Rat) : Rat :=
  ((List.range n).map (fun v => x v * y v)).sum

def adjWeightSum (es : List (Nat × Nat)) (w : Nat → Rat) (v : Nat) : Rat :=
  (es.map (fun e => (if e.1 == v then w e.2 else 0) + (if e.2 == v then w e.1 else 0))).sum

theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Rat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp; grind
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.Mem.head t)
    have ht := ih (fun b hb => h b (List.Mem.tail a hb))
    grind

theorem list_sum_map_mul_left {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem list_sum_map_const_zero {α : Type} (l : List α) :
    (l.map (fun _ : α => (0 : Rat))).sum = 0 := by
  induction l with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem adjWeightSum_append (es1 es2 : List (Nat × Nat)) (w : Nat → Rat) (v : Nat) :
    adjWeightSum (es1 ++ es2) w v = adjWeightSum es1 w v + adjWeightSum es2 w v := by
  simp only [adjWeightSum, List.map_append, List.sum_append]

theorem adjWeightSum_congr (es : List (Nat × Nat)) (w1 w2 : Nat → Rat) (v : Nat)
    (h : ∀ e ∈ es, w1 e.1 = w2 e.1 ∧ w1 e.2 = w2 e.2) :
    adjWeightSum es w1 v = adjWeightSum es w2 v := by
  unfold adjWeightSum
  congr 1
  apply List.map_congr_left
  intro e he
  rcases h e he with ⟨h1, h2⟩
  rw [h1, h2]

theorem list_sum_range_indicator (n k : Nat) (hk : k < n) (val : Rat) :
    ((List.range n).map (fun v => if k == v then val else 0)).sum = val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hkn : k = n
    · subst hkn
      have hzero : ((List.range k).map (fun v => if k == v then val else 0)).sum = 0 := by
        have h1 : (List.range k).map (fun v => if k == v then val else 0) =
                  (List.range k).map (fun _ => (0 : Rat)) := by
          apply List.map_congr_left
          intro v hv
          rw [List.mem_range] at hv
          have : (k == v) = false := beq_false_of_ne (by omega)
          simp [this]
        rw [h1, list_sum_map_const_zero]
      rw [hzero]
      simp only [beq_self_eq_true, ↓reduceIte]
      grind
    · have hlt : k < n := by omega
      have hne : (k == n) = false := beq_false_of_ne hkn
      rw [ih hlt, hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      grind

theorem edge_sum_eq_vertex_sum (n : Nat) (es : List (Nat × Nat))
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (w x : Nat → Rat) :
    (es.map (fun e =>
      (if e.1 == 3 then 0 else (w e.2 / w e.1) * (x e.1 * x e.1)) +
      (if e.2 == 3 then 0 else (w e.1 / w e.2) * (x e.2 * x e.2)))).sum =
    ((List.range n).map (fun v =>
      if v == 3 then 0 else (adjWeightSum es w v / w v) * (x v * x v))).sum := by
  induction es with
  | nil =>
    simp only [List.map_nil, List.sum_nil, adjWeightSum]
    symm
    have : (List.range n).map (fun v => if v == 3 then (0 : Rat) else (0 / w v) * (x v * x v)) =
           (List.range n).map (fun _ => (0 : Rat)) := by
      apply List.map_congr_left
      intro v _
      by_cases hv : v = 3
      · simp [hv]
      · have hvf : (v == 3) = false := beq_false_of_ne hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, rat_zero_div]
        grind
    rw [this, list_sum_map_const_zero]
  | cons e rest ih =>
    rcases hvalid e (List.Mem.head rest) with ⟨he1, he2⟩
    have hrec := ih (fun e' he' => hvalid e' (List.Mem.tail e he'))
    simp only [List.map_cons, List.sum_cons, hrec]
    have hsplit : ((List.range n).map (fun v =>
        if v == 3 then 0 else (adjWeightSum (e :: rest) w v / w v) * (x v * x v))).sum =
      ((List.range n).map (fun v =>
        (if v == 3 then 0 else (((if e.1 == v then w e.2 else 0) + (if e.2 == v then w e.1 else 0)) / w v) * (x v * x v)) +
        (if v == 3 then 0 else (adjWeightSum rest w v / w v) * (x v * x v)))).sum := by
      congr 1
      apply List.map_congr_left
      intro v _
      by_cases hv : v = 3
      · simp only [hv, beq_self_eq_true, ↓reduceIte]; grind
      · have hvne : (v == 3) = false := beq_false_of_ne hv
        simp only [hvne, Bool.false_eq_true, ↓reduceIte, adjWeightSum, List.map_cons, List.sum_cons]
        rw [Rat.div_def, Rat.div_def, Rat.div_def]
        grind
    rw [hsplit, list_sum_map_add]
    congr 1
    have hsplit2 : ((List.range n).map (fun v =>
        if v == 3 then 0 else (((if e.1 == v then w e.2 else 0) + (if e.2 == v then w e.1 else 0)) / w v) * (x v * x v))).sum =
      ((List.range n).map (fun v =>
        (if e.1 == v then (if e.1 == 3 then 0 else (w e.2 / w e.1) * (x e.1 * x e.1)) else 0) +
        (if e.2 == v then (if e.2 == 3 then 0 else (w e.1 / w e.2) * (x e.2 * x e.2)) else 0))).sum := by
      congr 1
      apply List.map_congr_left
      intro v _
      by_cases hv1 : e.1 = v <;> by_cases hv2 : e.2 = v <;> by_cases h3 : v = 3
      · rw [hv1, hv2, h3]; simp; grind
      · have h3f : (v == 3) = false := beq_false_of_ne h3
        rw [hv1, hv2]; simp only [beq_self_eq_true, ↓reduceIte, h3f, Bool.false_eq_true]
        rw [Rat.div_def, Rat.div_def]; grind
      · have h2f : (e.2 == v) = false := beq_false_of_ne hv2
        rw [hv1, h3]; simp only [beq_self_eq_true, ↓reduceIte]; simp only [h3] at h2f; simp [h2f]; grind
      · have h2f : (e.2 == v) = false := beq_false_of_ne hv2
        have h3f : (v == 3) = false := beq_false_of_ne h3
        rw [hv1]; simp only [beq_self_eq_true, ↓reduceIte, h2f, h3f, Bool.false_eq_true]
        rw [Rat.div_def, Rat.div_def]; grind
      · have h1f : (e.1 == v) = false := beq_false_of_ne hv1
        rw [hv2, h3]; simp only [beq_self_eq_true, ↓reduceIte]; simp only [h3] at h1f; simp [h1f]; grind
      · have h1f : (e.1 == v) = false := beq_false_of_ne hv1
        have h3f : (v == 3) = false := beq_false_of_ne h3
        rw [hv2]; simp only [beq_self_eq_true, ↓reduceIte, h1f, h3f, Bool.false_eq_true]
        rw [Rat.div_def, Rat.div_def]; grind
      · have h1f : (e.1 == v) = false := beq_false_of_ne hv1
        have h2f : (e.2 == v) = false := beq_false_of_ne hv2
        rw [h3] at h1f h2f ⊢; simp [h1f, h2f]; grind
      · have h1f : (e.1 == v) = false := beq_false_of_ne hv1
        have h2f : (e.2 == v) = false := beq_false_of_ne hv2
        have h3f : (v == 3) = false := beq_false_of_ne h3
        simp only [h1f, h2f, h3f, Bool.false_eq_true, ↓reduceIte]
        rw [Rat.div_def]; grind
    rw [hsplit2, list_sum_map_add,
        list_sum_range_indicator n e.1 he1 _,
        list_sum_range_indicator n e.2 he2 _]

theorem collatz_wielandt_no_o (n : Nat) (es : List (Nat × Nat))
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (w : Nat → Rat) (hw3 : w 3 = 0)
    (hwpos : ∀ v < n, v ≠ 3 → 0 < w v)
    (U : Rat) (hU : 0 ≤ U)
    (hbound : ∀ v < n, v ≠ 3 → adjWeightSum es w v ≤ U * w v)
    (x : Nat → Rat) (hx3 : x 3 = 0) :
    quadForm es x ≤ U * normSq n x := by
  have hedge : ∀ e ∈ es,
      2 * x e.1 * x e.2 ≤
        (if e.1 == 3 then 0 else (w e.2 / w e.1) * (x e.1 * x e.1)) +
        (if e.2 == 3 then 0 else (w e.1 / w e.2) * (x e.2 * x e.2)) := by
    intro e he
    rcases hvalid e he with ⟨h1, h2⟩
    by_cases he1 : e.1 = 3
    · rw [he1, hx3]
      by_cases he2 : e.2 = 3
      · simp only [he2, beq_self_eq_true, ↓reduceIte]; grind
      · have h2f : (e.2 == 3) = false := beq_false_of_ne he2
        simp only [beq_self_eq_true, ↓reduceIte, h2f, Bool.false_eq_true, hw3, rat_zero_div]
        grind
    · by_cases he2 : e.2 = 3
      · rw [he2, hx3]
        have h1f : (e.1 == 3) = false := beq_false_of_ne he1
        simp only [beq_self_eq_true, ↓reduceIte, h1f, Bool.false_eq_true, hw3, rat_zero_div]
        grind
      · have h1f : (e.1 == 3) = false := beq_false_of_ne he1
        have h2f : (e.2 == 3) = false := beq_false_of_ne he2
        simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
        exact am_gm_weighted (w e.1) (w e.2) (x e.1) (x e.2) (hwpos e.1 h1 he1) (hwpos e.2 h2 he2)
  have hsum1 : quadForm es x ≤
      (es.map (fun e =>
        (if e.1 == 3 then 0 else (w e.2 / w e.1) * (x e.1 * x e.1)) +
        (if e.2 == 3 then 0 else (w e.1 / w e.2) * (x e.2 * x e.2)))).sum :=
    list_sum_map_le es _ _ hedge
  refine Rat.le_trans hsum1 ?_
  rw [edge_sum_eq_vertex_sum n es hvalid w x]
  have hbound_v : ∀ v ∈ List.range n,
      (if v == 3 then 0 else (adjWeightSum es w v / w v) * (x v * x v)) ≤ U * (x v * x v) := by
    intro v hv
    rw [List.mem_range] at hv
    by_cases hv3 : v = 3
    · simp only [hv3, beq_self_eq_true, ↓reduceIte]
      exact Rat.mul_nonneg hU (rat_sq_nonneg (x 3))
    · have hvne : (v == 3) = false := beq_false_of_ne hv3
      simp only [hvne, Bool.false_eq_true, ↓reduceIte]
      have hratio : adjWeightSum es w v / w v ≤ U := by
        rw [rat_div_le_iff (hwpos v hv hv3)]
        exact hbound v hv hv3
      exact Rat.mul_le_mul_of_nonneg_right hratio (rat_sq_nonneg (x v))
  refine Rat.le_trans (list_sum_map_le (List.range n) _ _ hbound_v) ?_
  rw [list_sum_map_mul_left]
  exact Rat.le_refl

/-! ## Section 4: Genealogy-Aware Weights & Exact Upper Bound -/

def alpha (m : Nat) (lam : Rat) (k : Nat) : Rat :=
  lam / (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))

theorem alpha_denom_lower (m k : Nat) (lam : Rat) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam) :
    (1 / 4 : Rat) * (lam * lam) ≤ lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat) := by
  have hpow : 4 * (2 ^ (m - k)) ≤ 2 ^ (m + 1) := by
    have hle : m - k + 2 ≤ m + 1 := by omega
    have h1 : 2 ^ (m - k + 2) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) hle
    have h2 : 2 ^ (m - k + 2) = 4 * 2 ^ (m - k) := by
      rw [Nat.pow_add]; omega
    omega
  have hpow_q : (4 : Rat) * ((2 ^ (m - k) : Nat) : Rat) ≤ ((2 ^ (m + 1) : Nat) : Rat) := by
    have h1 := rat_natCast_le hpow
    rw [rat_natCast_mul] at h1
    exact h1
  grind

theorem alpha_pos (m k : Nat) (lam : Rat) (hlam : 0 < lam) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam) :
    0 < alpha m lam k := by
  have hd := alpha_denom_lower m k lam hk1 hkm hlam2
  have hll : 0 < lam * lam := Rat.mul_pos hlam hlam
  exact rat_div_pos hlam (by grind)

theorem alpha_le_beta (m k : Nat) (lam : Rat) (hlam : 0 < lam) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam) :
    alpha m lam k ≤ 4 / lam := by
  have hd := alpha_denom_lower m k lam hk1 hkm hlam2
  have hll : 0 < lam * lam := Rat.mul_pos hlam hlam
  have hq : 0 < (1 / 4 : Rat) * (lam * lam) := by grind
  have h1 := rat_div_le_div_of_le_denom (Rat.le_of_lt hlam) hq hd
  refine Rat.le_trans h1 ?_
  have hlam0 : lam ≠ 0 := by grind
  rw [rat_div_le_iff hq]
  have hcancel : 4 / lam * ((1 / 4 : Rat) * (lam * lam)) = lam := by
    rw [Rat.div_def]
    have hinv : lam⁻¹ * lam = 1 := Rat.inv_mul_cancel _ hlam0
    calc 4 * lam⁻¹ * ((1 / 4 : Rat) * (lam * lam))
        = (4 * (1 / 4 : Rat)) * (lam⁻¹ * lam) * lam := by grind
      _ = 1 * 1 * lam := by rw [hinv]; grind
      _ = lam := by grind
  rw [hcancel]
  exact Rat.le_refl

theorem alpha_upper_decomp (m k : Nat) (lam : Rat) (hlam : 0 < lam) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam) :
    alpha m lam k ≤ 1 / lam + 12 * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam) := by
  have hd := alpha_denom_lower m k lam hk1 hkm hlam2
  have hll : 0 < lam * lam := Rat.mul_pos hlam hlam
  have hden : 0 < lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat) := by grind
  have hlam3 : 0 < lam * lam * lam := Rat.mul_pos hll hlam
  have hlam0 : lam ≠ 0 := by grind
  have hden0 : lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat) ≠ 0 := by grind
  have hdiff : alpha m lam k - 1 / lam =
      (3 * ((2 ^ (m - k) : Nat) : Rat)) / (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))) := by
    have hlhs : (lam / (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) - 1 / lam) *
        (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))) =
        3 * ((2 ^ (m - k) : Nat) : Rat) := by
      have hc1 : (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))⁻¹ *
          (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) = 1 := Rat.inv_mul_cancel _ hden0
      have hc2 : lam⁻¹ * lam = 1 := Rat.inv_mul_cancel _ hlam0
      rw [Rat.div_def, Rat.div_def]
      calc (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))⁻¹ - 1 * lam⁻¹) *
            (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)))
          = lam * lam * ((lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))⁻¹ *
              (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))) -
            (lam⁻¹ * lam) * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) := by grind
        _ = lam * lam * 1 - 1 * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) := by rw [hc1, hc2]
        _ = 3 * ((2 ^ (m - k) : Nat) : Rat) := by grind
    have hprod0 : lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) ≠ 0 := by grind
    calc alpha m lam k - 1 / lam
        = (lam / (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) - 1 / lam) * 1 := by unfold alpha; grind
      _ = (lam / (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) - 1 / lam) *
            ((lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))) *
             (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)))⁻¹) := by
          rw [Rat.mul_inv_cancel _ hprod0]
      _ = ((lam / (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) - 1 / lam) *
            (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)))) *
            (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)))⁻¹ := by grind
      _ = (3 * ((2 ^ (m - k) : Nat) : Rat)) / (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))) := by
          rw [hlhs, Rat.div_def]
  have hle : (3 * ((2 ^ (m - k) : Nat) : Rat)) / (lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))) ≤
      12 * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam) := by
    have hnum : 0 ≤ 3 * ((2 ^ (m - k) : Nat) : Rat) := by
      have := rat_pow_two_pos (m - k); grind
    have hden_lb : (1 / 4 : Rat) * (lam * lam * lam) ≤ lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) := by
      have := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt hlam)
      grind
    have h1 := rat_div_le_div_of_le_denom hnum (by grind) hden_lb
    refine Rat.le_trans h1 ?_
    rw [rat_div_le_iff (by grind)]
    rw [Rat.div_def]
    have hc : (lam * lam * lam)⁻¹ * (lam * lam * lam) = 1 := Rat.inv_mul_cancel _ (by grind)
    have hrew : 12 * ((2 ^ (m - k) : Nat) : Rat) * (lam * lam * lam)⁻¹ * ((1 / 4 : Rat) * (lam * lam * lam)) =
        3 * ((2 ^ (m - k) : Nat) : Rat) * ((lam * lam * lam)⁻¹ * (lam * lam * lam)) := by grind
    rw [hrew, hc]
    grind
  grind

theorem inv_alpha_eq (m k : Nat) (lam : Rat) (hlam : 0 < lam) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam) :
    1 / alpha m lam k = lam - 3 * ((2 ^ (m - k) : Nat) : Rat) / lam := by
  have hd := alpha_denom_lower m k lam hk1 hkm hlam2
  have hll : 0 < lam * lam := Rat.mul_pos hlam hlam
  have ha := alpha_pos m k lam hlam hk1 hkm hlam2
  have ha0 : alpha m lam k ≠ 0 := by grind
  have hlam0 : lam ≠ 0 := by grind
  have hden0 : lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat) ≠ 0 := by grind
  have hmul : alpha m lam k * (lam - 3 * ((2 ^ (m - k) : Nat) : Rat) / lam) = 1 := by
    unfold alpha
    rw [Rat.div_def, Rat.div_def]
    have h1 : lam * lam⁻¹ = 1 := Rat.mul_inv_cancel _ hlam0
    have h2 : (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))⁻¹ *
        (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) = 1 := Rat.inv_mul_cancel _ hden0
    calc lam * (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))⁻¹ *
          (lam - 3 * ((2 ^ (m - k) : Nat) : Rat) * lam⁻¹)
        = (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))⁻¹ *
          (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat) * (lam * lam⁻¹)) := by grind
      _ = (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat))⁻¹ *
          (lam * lam - 3 * ((2 ^ (m - k) : Nat) : Rat)) := by rw [h1]; grind
      _ = 1 := h2
  calc 1 / alpha m lam k = (alpha m lam k)⁻¹ := by rw [Rat.div_def]; grind
    _ = (alpha m lam k)⁻¹ * (alpha m lam k * (lam - 3 * ((2 ^ (m - k) : Nat) : Rat) / lam)) := by
        rw [hmul]; grind
    _ = ((alpha m lam k)⁻¹ * alpha m lam k) * (lam - 3 * ((2 ^ (m - k) : Nat) : Rat) / lam) := by grind
    _ = lam - 3 * ((2 ^ (m - k) : Nat) : Rat) / lam := by rw [Rat.inv_mul_cancel _ ha0]; grind

/-! ### Decoupled Recurrence Bound for Any Vertex -/

theorem recurrence_S_nonneg_and_bound (m k : Nat) (lam wv c0 : Rat)
    (hlam : 0 < lam) (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam)
    (hwv : 0 ≤ wv) (hc0 : 0 ≤ c0)
    (S : Nat → Rat) (hS0 : 0 ≤ S 0)
    (hS : ∀ r, k + r < m →
      S (r + 1) = (1 + 2 * alpha m lam (k + r + 1)) * S r +
                  2 * alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv) :
    ∀ r, k + r ≤ m →
      0 ≤ S r ∧
      S r ≤ (1 + 2 * (4 / lam)) ^ r * (S 0 + 2 * (4 / lam) * wv * c0 * (((2 ^ r : Nat) : Rat) - 1)) := by
  intro r
  induction r with
  | zero =>
    intro _
    have h0 : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
    rw [Rat.pow_zero, h0]
    exact ⟨hS0, by grind⟩
  | succ r ih =>
    intro hkr
    have hlt : k + r < m := by omega
    rcases ih (by omega) with ⟨hSr_nn, hSr_ub⟩
    rw [hS r hlt]
    have ha_pos : 0 < alpha m lam (k + r + 1) :=
      alpha_pos m (k + r + 1) lam hlam (by omega) (by omega) hlam2
    have ha_le : alpha m lam (k + r + 1) ≤ 4 / lam :=
      alpha_le_beta m (k + r + 1) lam hlam (by omega) (by omega) hlam2
    have hbeta_pos : 0 < 4 / lam := rat_div_pos (by decide) hlam
    have hpow_pos : (0 : Rat) < ((2 ^ r : Nat) : Rat) := rat_pow_two_pos r
    have hterm_nn : 0 ≤ c0 * ((2 ^ r : Nat) : Rat) * wv :=
      Rat.mul_nonneg (Rat.mul_nonneg hc0 (Rat.le_of_lt hpow_pos)) hwv
    constructor
    · have h1 : 0 ≤ (1 + 2 * alpha m lam (k + r + 1)) * S r :=
        Rat.mul_nonneg (by grind) hSr_nn
      have h2 : 0 ≤ 2 * alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv := by
        have : 2 * alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv =
            (2 * alpha m lam (k + r + 1)) * (c0 * ((2 ^ r : Nat) : Rat) * wv) := by grind
        rw [this]
        exact Rat.mul_nonneg (by grind) hterm_nn
      grind
    · have h1 : (1 + 2 * alpha m lam (k + r + 1)) * S r ≤ (1 + 2 * (4 / lam)) * S r :=
        Rat.mul_le_mul_of_nonneg_right (by grind) hSr_nn
      have h2 : (1 + 2 * (4 / lam)) * S r ≤
          (1 + 2 * (4 / lam)) * ((1 + 2 * (4 / lam)) ^ r *
            (S 0 + 2 * (4 / lam) * wv * c0 * (((2 ^ r : Nat) : Rat) - 1))) :=
        Rat.mul_le_mul_of_nonneg_left hSr_ub (by grind)
      have h3 : 2 * alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv ≤
          2 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) := by
        have hl : 2 * alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv =
            (2 * alpha m lam (k + r + 1)) * (c0 * ((2 ^ r : Nat) : Rat) * wv) := by grind
        have hr : 2 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) =
            (2 * (4 / lam)) * (c0 * ((2 ^ r : Nat) : Rat) * wv) := by grind
        rw [hl, hr]
        exact Rat.mul_le_mul_of_nonneg_right (by grind) hterm_nn
      have hpow1 : 1 ≤ (1 + 2 * (4 / lam)) ^ (r + 1) :=
        one_le_pow_one_add (2 * (4 / lam)) (by grind) (r + 1)
      have h4 : 2 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) ≤
          (1 + 2 * (4 / lam)) ^ (r + 1) * (2 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat)) := by
        have hnn : 0 ≤ 2 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) := by
          have : 2 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) =
              (2 * (4 / lam)) * (c0 * ((2 ^ r : Nat) : Rat) * wv) := by grind
          rw [this]
          exact Rat.mul_nonneg (by grind) hterm_nn
        have := Rat.mul_le_mul_of_nonneg_right hpow1 hnn
        grind
      have hpow_step : (1 + 2 * (4 / lam)) ^ (r + 1) = (1 + 2 * (4 / lam)) * (1 + 2 * (4 / lam)) ^ r := by
        rw [Rat.pow_succ]; grind
      have h2r : ((2 ^ (r + 1) : Nat) : Rat) = 2 * ((2 ^ r : Nat) : Rat) := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
        rw [this, rat_natCast_mul]; grind
      rw [h2r]
      have hsum : (1 + 2 * (4 / lam)) * ((1 + 2 * (4 / lam)) ^ r *
            (S 0 + 2 * (4 / lam) * wv * c0 * (((2 ^ r : Nat) : Rat) - 1))) +
          (1 + 2 * (4 / lam)) ^ (r + 1) * (2 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat)) =
          (1 + 2 * (4 / lam)) ^ (r + 1) * (S 0 + 2 * (4 / lam) * wv * c0 * (2 * ((2 ^ r : Nat) : Rat) - 1)) := by
        rw [hpow_step]; grind
      grind

theorem recurrence_Aw_bound (m k : Nat) (lam wv c0 : Rat)
    (hlam : 0 < lam) (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam)
    (h16m : 16 * (m : Rat) ≤ lam)
    (hwv : 0 ≤ wv) (hc0 : 0 ≤ c0)
    (S Aw : Nat → Rat) (hS0 : 0 ≤ S 0)
    (hS : ∀ r, k + r < m →
      S (r + 1) = (1 + 2 * alpha m lam (k + r + 1)) * S r +
                  2 * alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv)
    (hAw : ∀ r, k + r < m →
      Aw (r + 1) = Aw r + alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv +
                   alpha m lam (k + r + 1) * S r) :
    ∀ r, k + r ≤ m →
      Aw r ≤ Aw 0 +
        (c0 * (((2 ^ r : Nat) : Rat) - 1) / lam) * wv +
        (6 * c0 * (r : Rat) * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam)) * wv +
        2 * (r : Rat) * (4 / lam) * S 0 +
        4 * (4 / lam) * (4 / lam) * wv * c0 * (((2 ^ r : Nat) : Rat) - 1) := by
  have hSbound := recurrence_S_nonneg_and_bound m k lam wv c0 hlam hlam2 hwv hc0 S hS0 hS
  have hbeta_pos : 0 < 4 / lam := rat_div_pos (by decide) hlam
  intro r
  induction r with
  | zero =>
    intro _
    have h0 : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
    have hz : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0, hz]
    simp only [Rat.sub_self, Rat.mul_zero, Rat.zero_mul, rat_zero_div]
    grind
  | succ r ih =>
    intro hkr
    have hlt : k + r < m := by omega
    have ih' := ih (by omega)
    rw [hAw r hlt]
    -- Bound 1: alpha * c0 * 2^r * wv
    have ha_decomp := alpha_upper_decomp m (k + r + 1) lam hlam (by omega) (by omega) hlam2
    have hpow_pos : (0 : Rat) < ((2 ^ r : Nat) : Rat) := rat_pow_two_pos r
    have hterm_nn : 0 ≤ c0 * ((2 ^ r : Nat) : Rat) * wv :=
      Rat.mul_nonneg (Rat.mul_nonneg hc0 (Rat.le_of_lt hpow_pos)) hwv
    have hB1 : alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv ≤
        (c0 * ((2 ^ r : Nat) : Rat) / lam) * wv +
        (6 * c0 * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam)) * wv := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right ha_decomp hterm_nn
      have hnat_pow : 2 * (2 ^ (m - (k + r + 1)) * 2 ^ r) = 2 ^ (m - k) := by
        rw [← Nat.pow_add]
        have heq : m - (k + r + 1) + r + 1 = m - k := by omega
        rw [← heq, Nat.pow_succ]; omega
      have hrat_pow : 12 * ((2 ^ (m - (k + r + 1)) : Nat) : Rat) * ((2 ^ r : Nat) : Rat) =
          6 * ((2 ^ (m - k) : Nat) : Rat) := by
        have h1 : ((2 * (2 ^ (m - (k + r + 1)) * 2 ^ r) : Nat) : Rat) = ((2 ^ (m - k) : Nat) : Rat) := by
          rw [hnat_pow]
        rw [rat_natCast_mul, rat_natCast_mul] at h1
        grind
      have hrew : (1 / lam + 12 * ((2 ^ (m - (k + r + 1)) : Nat) : Rat) / (lam * lam * lam)) *
            (c0 * ((2 ^ r : Nat) : Rat) * wv) =
          (c0 * ((2 ^ r : Nat) : Rat) / lam) * wv +
          (6 * c0 * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam)) * wv := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
        have hmul_eq : 12 * ((2 ^ (m - (k + r + 1)) : Nat) : Rat) * (lam * lam * lam)⁻¹ *
            (c0 * ((2 ^ r : Nat) : Rat) * wv) =
            (12 * ((2 ^ (m - (k + r + 1)) : Nat) : Rat) * ((2 ^ r : Nat) : Rat)) *
            (c0 * (lam * lam * lam)⁻¹ * wv) := by grind
        rw [Rat.add_mul, hmul_eq, hrat_pow]
        grind
      rw [hrew] at hm1
      have hl : alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat)) * wv =
          alpha m lam (k + r + 1) * (c0 * ((2 ^ r : Nat) : Rat) * wv) := by grind
      rw [hl]
      exact hm1
    -- Bound 2: alpha * S r
    rcases hSbound r (by omega) with ⟨hSr_nn, hSr_ub⟩
    have ha_le := alpha_le_beta m (k + r + 1) lam hlam (by omega) (by omega) hlam2
    have hpow2_le : (1 + 2 * (4 / lam)) ^ r ≤ 2 := by
      apply pow_one_add_le_two (2 * (4 / lam)) (by grind) r
      have hr_le : (r : Rat) ≤ (m : Rat) := rat_natCast_le (by omega)
      have h1 : 2 * (r : Rat) * (2 * (4 / lam)) ≤ 2 * (m : Rat) * (2 * (4 / lam)) :=
        Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
      refine Rat.le_trans h1 ?_
      have hrew : 2 * (m : Rat) * (2 * (4 / lam)) = (16 * (m : Rat)) / lam := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [hrew, rat_div_le_iff hlam]
      grind
    have hSr_simple : S r ≤ 2 * S 0 + 4 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) := by
      have h1_le : (1 : Rat) ≤ ((2 ^ r : Nat) : Rat) := rat_natCast_le (Nat.two_pow_pos r)
      have hinner_nn : 0 ≤ S 0 + 2 * (4 / lam) * wv * c0 * (((2 ^ r : Nat) : Rat) - 1) := by
        have h1 : 0 ≤ 2 * (4 / lam) * wv * c0 := by
          have : 2 * (4 / lam) * wv * c0 = (2 * (4 / lam)) * (wv * c0) := by grind
          rw [this]; exact Rat.mul_nonneg (by grind) (Rat.mul_nonneg hwv hc0)
        have h2 : 0 ≤ 2 * (4 / lam) * wv * c0 * (((2 ^ r : Nat) : Rat) - 1) :=
          Rat.mul_nonneg h1 (by grind)
        grind
      have hm1 := Rat.mul_le_mul_of_nonneg_right hpow2_le hinner_nn
      have hsub : 2 * (4 / lam) * wv * c0 * (((2 ^ r : Nat) : Rat) - 1) ≤
          2 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) := by
        have h1 : 0 ≤ 2 * (4 / lam) * wv * c0 := by
          have : 2 * (4 / lam) * wv * c0 = (2 * (4 / lam)) * (wv * c0) := by grind
          rw [this]; exact Rat.mul_nonneg (by grind) (Rat.mul_nonneg hwv hc0)
        exact Rat.mul_le_mul_of_nonneg_left (by grind) h1
      grind
    have hB2 : alpha m lam (k + r + 1) * S r ≤
        2 * (4 / lam) * S 0 + 4 * (4 / lam) * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right ha_le hSr_nn
      have hm2 := Rat.mul_le_mul_of_nonneg_left hSr_simple (Rat.le_of_lt hbeta_pos)
      have hrew : 4 / lam * (2 * S 0 + 4 * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat)) =
          2 * (4 / lam) * S 0 + 4 * (4 / lam) * (4 / lam) * wv * c0 * ((2 ^ r : Nat) : Rat) := by grind
      rw [hrew] at hm2
      exact Rat.le_trans hm1 hm2
    -- Combine ih', hB1, hB2
    have h2r : ((2 ^ (r + 1) : Nat) : Rat) = 2 * ((2 ^ r : Nat) : Rat) := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
      rw [this, rat_natCast_mul]; grind
    have hr1 : ((r + 1 : Nat) : Rat) = (r : Rat) + 1 := by grind
    rw [h2r, hr1]
    have hcomb1 : (c0 * (((2 ^ r : Nat) : Rat) - 1) / lam) * wv + (c0 * ((2 ^ r : Nat) : Rat) / lam) * wv =
        (c0 * (2 * ((2 ^ r : Nat) : Rat) - 1) / lam) * wv := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have hcomb2 : (6 * c0 * (r : Rat) * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam)) * wv +
        (6 * c0 * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam)) * wv =
        (6 * c0 * ((r : Rat) + 1) * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam)) * wv := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    grind

theorem recurrence_final_k0 (m : Nat) (lam : Rat)
    (hlam : 0 < lam) (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam)
    (h16m : 16 * (m : Rat) ≤ lam)
    (S Aw : Nat → Rat) (hS0 : S 0 = 2) (hAw0 : Aw 0 = 2)
    (hS : ∀ r, r < m →
      S (r + 1) = (1 + 2 * alpha m lam (r + 1)) * S r +
                  2 * alpha m lam (r + 1) * (2 * ((2 ^ r : Nat) : Rat)) * 1)
    (hAw : ∀ r, r < m →
      Aw (r + 1) = Aw r + alpha m lam (r + 1) * (2 * ((2 ^ r : Nat) : Rat)) * 1 +
                   alpha m lam (r + 1) * S r) :
    Aw m ≤ (lam + 16 * (m : Rat) + 68) * 1 := by
  have hmain := recurrence_Aw_bound m 0 lam 1 2 hlam hlam2 h16m (by decide) (by decide) S Aw
    (by rw [hS0]; decide) (by intro r hr; simp only [Nat.zero_add]; exact hS r (by omega)) (by intro r hr; simp only [Nat.zero_add]; exact hAw r (by omega))
    m (by omega)
  rw [hAw0, hS0, Nat.sub_zero] at hmain
  have hll : 0 < lam * lam := Rat.mul_pos hlam hlam
  have hlam3 : 0 < lam * lam * lam := Rat.mul_pos hll hlam
  have h2m1 : 2 * ((2 ^ m : Nat) : Rat) = ((2 ^ (m + 1) : Nat) : Rat) := by
    have : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    rw [← this, rat_natCast_mul]; grind
  have hT1 : (2 * (((2 ^ m : Nat) : Rat) - 1) / lam) * 1 ≤ lam := by
    rw [Rat.mul_one, rat_div_le_iff hlam]; grind
  have hT2 : (6 * 2 * (m : Rat) * ((2 ^ m : Nat) : Rat) / (lam * lam * lam)) * 1 ≤ 1 := by
    rw [Rat.mul_one, rat_div_le_iff hlam3, Rat.one_mul]
    have h1 : 6 * (m : Rat) * (2 * ((2 ^ m : Nat) : Rat)) ≤ 6 * (m : Rat) * (lam * lam) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by have := rat_natCast_le (Nat.zero_le m); grind)
    have h2 : 6 * (m : Rat) * (lam * lam) ≤ lam * (lam * lam) :=
      Rat.mul_le_mul_of_nonneg_right (by have := rat_natCast_le (Nat.zero_le m); grind) (Rat.le_of_lt hll)
    grind
  have hT3 : 2 * (m : Rat) * (4 / lam) * 2 ≤ 1 := by
    have hrew : 2 * (m : Rat) * (4 / lam) * 2 = (16 * (m : Rat)) / lam := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [hrew, rat_div_le_iff hlam]; grind
  have hT4 : 4 * (4 / lam) * (4 / lam) * 1 * 2 * (((2 ^ m : Nat) : Rat) - 1) ≤ 64 := by
    have hrew : 4 * (4 / lam) * (4 / lam) * 1 * 2 * (((2 ^ m : Nat) : Rat) - 1) =
        (64 * (2 * (((2 ^ m : Nat) : Rat) - 1))) / (lam * lam) := by
      rw [Rat.div_def, Rat.div_def]
      have hmul : (lam * lam)⁻¹ = lam⁻¹ * lam⁻¹ := by
        have hlam0 : lam ≠ 0 := by grind
        have hne : lam * lam ≠ 0 := by grind
        have h1 : (lam * lam) * (lam⁻¹ * lam⁻¹) = 1 := by
          calc (lam * lam) * (lam⁻¹ * lam⁻¹) = (lam * lam⁻¹) * (lam * lam⁻¹) := by grind
            _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hlam0]
            _ = 1 := by grind
        calc (lam * lam)⁻¹ = (lam * lam)⁻¹ * ((lam * lam) * (lam⁻¹ * lam⁻¹)) := by rw [h1]; grind
          _ = ((lam * lam)⁻¹ * (lam * lam)) * (lam⁻¹ * lam⁻¹) := by grind
          _ = lam⁻¹ * lam⁻¹ := by rw [Rat.inv_mul_cancel _ hne]; grind
      rw [hmul]; grind
    rw [hrew, rat_div_le_iff hll]; grind
  have hm_nn : (0 : Rat) ≤ (m : Rat) := rat_natCast_le (Nat.zero_le m)
  grind

theorem recurrence_final_kpos (m k : Nat) (lam wv : Rat)
    (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hlam : 0 < lam) (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam)
    (h16m : 16 * (m : Rat) ≤ lam) (hwv : 0 ≤ wv)
    (S Aw : Nat → Rat)
    (hAw0 : Aw 0 = (1 / alpha m lam k) * wv)
    (hS0 : S 0 = (2 / alpha m lam k) * wv)
    (hS : ∀ r, k + r < m →
      S (r + 1) = (1 + 2 * alpha m lam (k + r + 1)) * S r +
                  2 * alpha m lam (k + r + 1) * (3 * ((2 ^ r : Nat) : Rat)) * wv)
    (hAw : ∀ r, k + r < m →
      Aw (r + 1) = Aw r + alpha m lam (k + r + 1) * (3 * ((2 ^ r : Nat) : Rat)) * wv +
                   alpha m lam (k + r + 1) * S r) :
    Aw (m - k) ≤ (lam + 16 * (m : Rat) + 68) * wv := by
  have ha_pos := alpha_pos m k lam hlam hk1 hkm hlam2
  have hS0_nn : 0 ≤ S 0 := by
    rw [hS0]
    exact Rat.mul_nonneg (rat_div_nonneg (by decide) ha_pos) hwv
  have hmain := recurrence_Aw_bound m k lam wv 3 hlam hlam2 h16m hwv (by decide) S Aw
    hS0_nn hS hAw (m - k) (by omega)
  have hinv := inv_alpha_eq m k lam hlam hk1 hkm hlam2
  have hll : 0 < lam * lam := Rat.mul_pos hlam hlam
  have hlam3 : 0 < lam * lam * lam := Rat.mul_pos hll hlam
  have hpow4 : (4 : Rat) * ((2 ^ (m - k) : Nat) : Rat) ≤ lam * lam := by
    have hpow : 4 * (2 ^ (m - k)) ≤ 2 ^ (m + 1) := by
      have hle : m - k + 2 ≤ m + 1 := by omega
      have h1 : 2 ^ (m - k + 2) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) hle
      have h2 : 2 ^ (m - k + 2) = 4 * 2 ^ (m - k) := by rw [Nat.pow_add]; omega
      omega
    have h1 := rat_natCast_le hpow
    rw [rat_natCast_mul] at h1
    grind
  -- Term 0 + Term 1: exact cancellation
  have hT01 : Aw 0 + (3 * (((2 ^ (m - k) : Nat) : Rat) - 1) / lam) * wv ≤ lam * wv := by
    rw [hAw0, hinv]
    have hrew : (lam - 3 * ((2 ^ (m - k) : Nat) : Rat) / lam) * wv +
        (3 * (((2 ^ (m - k) : Nat) : Rat) - 1) / lam) * wv =
        (lam - 3 / lam) * wv := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hrew]
    have h3 : 0 < 3 / lam := rat_div_pos (by decide) hlam
    exact Rat.mul_le_mul_of_nonneg_right (by grind) hwv
  -- Term 2: ≤ 5 * wv
  have hT2 : (6 * 3 * ((m - k : Nat) : Rat) * ((2 ^ (m - k) : Nat) : Rat) / (lam * lam * lam)) * wv ≤ 5 * wv := by
    apply Rat.mul_le_mul_of_nonneg_right _ hwv
    rw [rat_div_le_iff hlam3]
    have hmk : ((m - k : Nat) : Rat) ≤ (m : Rat) := rat_natCast_le (by omega)
    have hmk_nn : (0 : Rat) ≤ ((m - k : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
    have h1 : 18 * ((m - k : Nat) : Rat) * ((2 ^ (m - k) : Nat) : Rat) ≤
        (18 / 4 : Rat) * ((m - k : Nat) : Rat) * (lam * lam) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hpow4 hmk_nn
      grind
    have h2 : (18 / 4 : Rat) * ((m - k : Nat) : Rat) * (lam * lam) ≤ 5 * lam * (lam * lam) := by
      apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt hll)
      grind
    grind
  -- Term 3: ≤ 16 * m * wv
  have hT3 : 2 * ((m - k : Nat) : Rat) * (4 / lam) * S 0 ≤ 16 * (m : Rat) * wv := by
    have hS0_ub : S 0 ≤ 2 * lam * wv := by
      rw [hS0]
      have h2inv : 2 / alpha m lam k = 2 * (1 / alpha m lam k) := by rw [Rat.div_def, Rat.div_def]; grind
      rw [h2inv, hinv]
      have hsub : 0 < 3 * ((2 ^ (m - k) : Nat) : Rat) / lam :=
        rat_div_pos (by have := rat_pow_two_pos (m - k); grind) hlam
      exact Rat.mul_le_mul_of_nonneg_right (by grind) hwv
    have hmk : ((m - k : Nat) : Rat) ≤ (m : Rat) := rat_natCast_le (by omega)
    have hmk_nn : (0 : Rat) ≤ ((m - k : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
    have hbeta_pos : 0 < 4 / lam := rat_div_pos (by decide) hlam
    have h1 : 2 * ((m - k : Nat) : Rat) * (4 / lam) * S 0 ≤
        2 * ((m - k : Nat) : Rat) * (4 / lam) * (2 * lam * wv) :=
      Rat.mul_le_mul_of_nonneg_left hS0_ub (Rat.mul_nonneg (by grind) (Rat.le_of_lt hbeta_pos))
    have hcancel : 2 * ((m - k : Nat) : Rat) * (4 / lam) * (2 * lam * wv) =
        16 * ((m - k : Nat) : Rat) * wv := by
      rw [Rat.div_def]
      have hc : lam⁻¹ * lam = 1 := Rat.inv_mul_cancel _ (by grind)
      calc 2 * ((m - k : Nat) : Rat) * (4 * lam⁻¹) * (2 * lam * wv)
          = 16 * ((m - k : Nat) : Rat) * (lam⁻¹ * lam) * wv := by grind
        _ = 16 * ((m - k : Nat) : Rat) * 1 * wv := by rw [hc]
        _ = 16 * ((m - k : Nat) : Rat) * wv := by grind
    rw [hcancel] at h1
    refine Rat.le_trans h1 ?_
    exact Rat.mul_le_mul_of_nonneg_right (by grind) hwv
  -- Term 4: ≤ 48 * wv
  have hT4 : 4 * (4 / lam) * (4 / lam) * wv * 3 * (((2 ^ (m - k) : Nat) : Rat) - 1) ≤ 48 * wv := by
    have hrew : 4 * (4 / lam) * (4 / lam) * wv * 3 * (((2 ^ (m - k) : Nat) : Rat) - 1) =
        (48 * (4 * (((2 ^ (m - k) : Nat) : Rat) - 1)) / (lam * lam)) * wv := by
      rw [Rat.div_def, Rat.div_def]
      have hmul : (lam * lam)⁻¹ = lam⁻¹ * lam⁻¹ := by
        have hlam0 : lam ≠ 0 := by grind
        have hne : lam * lam ≠ 0 := by grind
        have h1 : (lam * lam) * (lam⁻¹ * lam⁻¹) = 1 := by
          calc (lam * lam) * (lam⁻¹ * lam⁻¹) = (lam * lam⁻¹) * (lam * lam⁻¹) := by grind
            _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hlam0]
            _ = 1 := by grind
        calc (lam * lam)⁻¹ = (lam * lam)⁻¹ * ((lam * lam) * (lam⁻¹ * lam⁻¹)) := by rw [h1]; grind
          _ = ((lam * lam)⁻¹ * (lam * lam)) * (lam⁻¹ * lam⁻¹) := by grind
          _ = lam⁻¹ * lam⁻¹ := by rw [Rat.inv_mul_cancel _ hne]; grind
      rw [hmul]; grind
    rw [hrew]
    apply Rat.mul_le_mul_of_nonneg_right _ hwv
    rw [rat_div_le_iff hll]
    grind
  grind

/-! ### Section 4B: Connecting Apollonian Graph Construction to the Recurrence -/

def w0 : Nat → Rat :=
  fun v => if v == 0 || v == 1 || v == 2 then 1 else 0

def updateWeights (a : Rat) (vid : Nat) (w : Nat → Rat) :
    List (Nat × Nat × Nat) → Nat → Rat
  | [] => w
  | (u, v, x) :: rest =>
    let w' := fun z => if z == vid then a * (w u + w v + w x) else w z
    updateWeights a (vid + 1) w' rest

def weightsAt (m : Nat) (lam : Rat) : Nat → Nat → Rat
  | 0 => w0
  | j + 1 => updateWeights (alpha m lam (j + 1)) (apollonian j).numVerts (weightsAt m lam j) (apollonian j).faces

def faceCount (v : Nat) (fs : List (Nat × Nat × Nat)) : Nat :=
  (fs.filter (fun f => f.1 == v || f.2.1 == v || f.2.2 == v)).length

def otherSum (v : Nat) (w : Nat → Rat) (fs : List (Nat × Nat × Nat)) : Rat :=
  (fs.map (fun f =>
    if f.1 == v then w f.2.1 + w f.2.2
    else if f.2.1 == v then w f.1 + w f.2.2
    else if f.2.2 == v then w f.1 + w f.2.1
    else 0)).sum

theorem faceCount_cons (v : Nat) (f : Nat × Nat × Nat) (fs : List (Nat × Nat × Nat)) :
    faceCount v (f :: fs) = (if (f.1 == v || f.2.1 == v || f.2.2 == v) then 1 else 0) + faceCount v fs := by
  simp only [faceCount, List.filter_cons]
  split <;> simp [List.length_cons, Nat.add_comm]

theorem otherSum_cons (v : Nat) (w : Nat → Rat) (f : Nat × Nat × Nat) (fs : List (Nat × Nat × Nat)) :
    otherSum v w (f :: fs) =
      (if f.1 == v then w f.2.1 + w f.2.2
       else if f.2.1 == v then w f.1 + w f.2.2
       else if f.2.2 == v then w f.1 + w f.2.1
       else 0) + otherSum v w fs := rfl

theorem adjWeightSum_cons (e : Nat × Nat) (es : List (Nat × Nat)) (w : Nat → Rat) (v : Nat) :
    adjWeightSum (e :: es) w v =
      ((if e.1 == v then w e.2 else 0) + (if e.2 == v then w e.1 else 0)) + adjWeightSum es w v := rfl

theorem updateWeights_lt (a : Rat) (vid : Nat) (w : Nat → Rat) (fs : List (Nat × Nat × Nat))
    (z : Nat) (hz : z < vid) :
    updateWeights a vid w fs z = w z := by
  induction fs generalizing vid w with
  | nil => rfl
  | cons f rest ih =>
    rcases f with ⟨u, v, x⟩
    simp only [updateWeights]
    rw [ih (vid + 1) _ (by omega)]
    have hne : (z == vid) = false := beq_false_of_ne (by omega)
    simp [hne]

theorem weightsAt_frozen (m : Nat) (lam : Rat) (j : Nat) (z : Nat) (hz : z < (apollonian j).numVerts) :
    weightsAt m lam (j + 1) z = weightsAt m lam j z :=
  updateWeights_lt _ _ _ _ z hz

theorem apollonian_numVerts_mono (k j : Nat) (hkj : k ≤ j) :
    (apollonian k).numVerts ≤ (apollonian j).numVerts := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases hkj' : k = j + 1
    · subst hkj'; exact Nat.le_refl _
    · have h1 := ih (by omega)
      simp only [apollonian, stepGraph, subdivideFaces_fst]
      omega

theorem weightsAt_frozen_le (m : Nat) (lam : Rat) (k j : Nat) (hkj : k ≤ j)
    (z : Nat) (hz : z < (apollonian k).numVerts) :
    weightsAt m lam j z = weightsAt m lam k z := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ j ih =>
    by_cases hkj' : k = j + 1
    · subst hkj'; rfl
    · have hle : k ≤ j := by omega
      have hnv := apollonian_numVerts_mono k j hle
      rw [weightsAt_frozen m lam j z (by omega), ih hle]

theorem otherSum_congr (v : Nat) (w1 w2 : Nat → Rat) (fs : List (Nat × Nat × Nat))
    (h : ∀ f ∈ fs, w1 f.1 = w2 f.1 ∧ w1 f.2.1 = w2 f.2.1 ∧ w1 f.2.2 = w2 f.2.2) :
    otherSum v w1 fs = otherSum v w2 fs := by
  unfold otherSum
  congr 1
  apply List.map_congr_left
  intro f hf
  rcases h f hf with ⟨h1, h2, h3⟩
  rw [h1, h2, h3]

theorem subdivide_old_vertex (a : Rat) (vid : Nat) (w : Nat → Rat) (fs : List (Nat × Nat × Nat))
    (hfs : ∀ f ∈ fs, validFace vid f) (v : Nat) (hv : v < vid) :
    faceCount v (subdivideFaces vid fs).2.1 = 2 * faceCount v fs ∧
    otherSum v (updateWeights a vid w fs) (subdivideFaces vid fs).2.1 =
      (1 + 2 * a) * otherSum v w fs + 2 * a * ((faceCount v fs : Nat) : Rat) * w v ∧
    adjWeightSum (subdivideFaces vid fs).2.2 (updateWeights a vid w fs) v =
      a * ((faceCount v fs : Nat) : Rat) * w v + a * otherSum v w fs := by
  induction fs generalizing vid w with
  | nil =>
    simp only [subdivideFaces, faceCount, otherSum, adjWeightSum, List.filter_nil, List.length_nil,
               List.map_nil, List.sum_nil]
    refine ⟨by decide, by grind, by grind⟩
  | cons f rest ih =>
    rcases f with ⟨u, x, y⟩
    have hf := hfs (u, x, y) (List.Mem.head rest)
    simp only [validFace] at hf
    rcases hf with ⟨hu, hx, hy, hux, hxy, hyu⟩
    let w1 : Nat → Rat := fun z => if z == vid then a * (w u + w x + w y) else w z
    have hrest : ∀ g ∈ rest, validFace (vid + 1) g := by
      intro g hg
      have hg' := hfs g (List.Mem.tail _ hg)
      simp only [validFace] at hg' ⊢
      omega
    rcases ih (vid + 1) w1 hrest (by omega) with ⟨ih_fc, ih_os, ih_aw⟩
    have hw1_old : ∀ z < vid, w1 z = w z := by
      intro z hz
      simp only [w1]
      have : (z == vid) = false := beq_false_of_ne (by omega)
      simp [this]
    have hwf_vid : updateWeights a (vid + 1) w1 rest vid = a * (w u + w x + w y) := by
      rw [updateWeights_lt _ _ _ _ vid (by omega)]
      simp [w1]
    have hwf_u : updateWeights a (vid + 1) w1 rest u = w u := by
      rw [updateWeights_lt _ _ _ _ u (by omega)]; exact hw1_old u hu
    have hwf_x : updateWeights a (vid + 1) w1 rest x = w x := by
      rw [updateWeights_lt _ _ _ _ x (by omega)]; exact hw1_old x hx
    have hwf_y : updateWeights a (vid + 1) w1 rest y = w y := by
      rw [updateWeights_lt _ _ _ _ y (by omega)]; exact hw1_old y hy
    have hos_rest : otherSum v w1 rest = otherSum v w rest := by
      apply otherSum_congr
      intro g hg
      have hg' := hfs g (List.Mem.tail _ hg)
      simp only [validFace] at hg'
      exact ⟨hw1_old g.1 hg'.1, hw1_old g.2.1 hg'.2.1, hw1_old g.2.2 hg'.2.2.1⟩
    rw [hos_rest, hw1_old v hv] at ih_os ih_aw
    have hv_ne_vid : (vid == v) = false := beq_false_of_ne (by omega)
    simp only [subdivideFaces, updateWeights]
    change faceCount v ((u, x, vid) :: (x, y, vid) :: (y, u, vid) :: (subdivideFaces (vid + 1) rest).2.1) =
        2 * faceCount v ((u, x, y) :: rest) ∧
      otherSum v (updateWeights a (vid + 1) w1 rest)
        ((u, x, vid) :: (x, y, vid) :: (y, u, vid) :: (subdivideFaces (vid + 1) rest).2.1) =
        (1 + 2 * a) * otherSum v w ((u, x, y) :: rest) + 2 * a * ((faceCount v ((u, x, y) :: rest) : Nat) : Rat) * w v ∧
      adjWeightSum ((u, vid) :: (x, vid) :: (y, vid) :: (subdivideFaces (vid + 1) rest).2.2)
        (updateWeights a (vid + 1) w1 rest) v =
        a * ((faceCount v ((u, x, y) :: rest) : Nat) : Rat) * w v + a * otherSum v w ((u, x, y) :: rest)
    by_cases hvu : u = v
    · subst hvu
      have hxu : (x == u) = false := beq_false_of_ne (by omega)
      have hyu' : (y == u) = false := beq_false_of_ne (by omega)
      have hfc_rhs : faceCount u ((u, x, y) :: rest) = 1 + faceCount u rest := by
        rw [faceCount_cons]; simp
      have hos_rhs : otherSum u w ((u, x, y) :: rest) = (w x + w y) + otherSum u w rest := by
        rw [otherSum_cons]; simp
      refine ⟨?_, ?_, ?_⟩
      · rw [faceCount_cons, faceCount_cons, faceCount_cons, ih_fc, hfc_rhs]
        simp only [beq_self_eq_true, hxu, hyu', hv_ne_vid, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [otherSum_cons, otherSum_cons, otherSum_cons, ih_os, hfc_rhs, hos_rhs, rat_natCast_add]
        simp only [beq_self_eq_true, hxu, hyu', hv_ne_vid, Bool.false_eq_true, ↓reduceIte, hwf_x, hwf_y, hwf_vid]
        grind
      · rw [adjWeightSum_cons, adjWeightSum_cons, adjWeightSum_cons, ih_aw, hfc_rhs, hos_rhs, rat_natCast_add]
        simp only [beq_self_eq_true, hxu, hyu', hv_ne_vid, Bool.false_eq_true, ↓reduceIte, hwf_vid]
        grind
    · by_cases hvx : x = v
      · subst hvx
        have hux' : (u == x) = false := beq_false_of_ne (by omega)
        have hyx : (y == x) = false := beq_false_of_ne (by omega)
        have hfc_rhs : faceCount x ((u, x, y) :: rest) = 1 + faceCount x rest := by
          rw [faceCount_cons]; simp [hux']
        have hos_rhs : otherSum x w ((u, x, y) :: rest) = (w u + w y) + otherSum x w rest := by
          rw [otherSum_cons]; simp [hux']
        refine ⟨?_, ?_, ?_⟩
        · rw [faceCount_cons, faceCount_cons, faceCount_cons, ih_fc, hfc_rhs]
          simp only [beq_self_eq_true, hux', hyx, hv_ne_vid, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
          omega
        · rw [otherSum_cons, otherSum_cons, otherSum_cons, ih_os, hfc_rhs, hos_rhs, rat_natCast_add]
          simp only [beq_self_eq_true, hux', hyx, hv_ne_vid, Bool.false_eq_true, ↓reduceIte, hwf_u, hwf_y, hwf_vid]
          grind
        · rw [adjWeightSum_cons, adjWeightSum_cons, adjWeightSum_cons, ih_aw, hfc_rhs, hos_rhs, rat_natCast_add]
          simp only [beq_self_eq_true, hux', hyx, hv_ne_vid, Bool.false_eq_true, ↓reduceIte, hwf_vid]
          grind
      · by_cases hvy : y = v
        · subst hvy
          have huy : (u == y) = false := beq_false_of_ne (by omega)
          have hxy' : (x == y) = false := beq_false_of_ne (by omega)
          have hfc_rhs : faceCount y ((u, x, y) :: rest) = 1 + faceCount y rest := by
            rw [faceCount_cons]; simp [huy, hxy']
          have hos_rhs : otherSum y w ((u, x, y) :: rest) = (w u + w x) + otherSum y w rest := by
            rw [otherSum_cons]; simp [huy, hxy']
          refine ⟨?_, ?_, ?_⟩
          · rw [faceCount_cons, faceCount_cons, faceCount_cons, ih_fc, hfc_rhs]
            simp only [beq_self_eq_true, huy, hxy', hv_ne_vid, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
            omega
          · rw [otherSum_cons, otherSum_cons, otherSum_cons, ih_os, hfc_rhs, hos_rhs, rat_natCast_add]
            simp only [beq_self_eq_true, huy, hxy', hv_ne_vid, Bool.false_eq_true, ↓reduceIte, hwf_u, hwf_x, hwf_vid]
            grind
          · rw [adjWeightSum_cons, adjWeightSum_cons, adjWeightSum_cons, ih_aw, hfc_rhs, hos_rhs, rat_natCast_add]
            simp only [beq_self_eq_true, huy, hxy', hv_ne_vid, Bool.false_eq_true, ↓reduceIte, hwf_vid]
            grind
        · have huv' : (u == v) = false := beq_false_of_ne hvu
          have hxv' : (x == v) = false := beq_false_of_ne hvx
          have hyv' : (y == v) = false := beq_false_of_ne hvy
          have hfc_rhs : faceCount v ((u, x, y) :: rest) = faceCount v rest := by
            rw [faceCount_cons]; simp [huv', hxv', hyv']
          have hos_rhs : otherSum v w ((u, x, y) :: rest) = otherSum v w rest := by
            rw [otherSum_cons]; simp [huv', hxv', hyv']; grind
          refine ⟨?_, ?_, ?_⟩
          · rw [faceCount_cons, faceCount_cons, faceCount_cons, ih_fc, hfc_rhs]
            simp only [huv', hxv', hyv', hv_ne_vid, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            omega
          · rw [otherSum_cons, otherSum_cons, otherSum_cons, ih_os, hfc_rhs, hos_rhs]
            simp only [huv', hxv', hyv', hv_ne_vid, Bool.false_eq_true, ↓reduceIte]
            grind
          · rw [adjWeightSum_cons, adjWeightSum_cons, adjWeightSum_cons, ih_aw, hfc_rhs, hos_rhs]
            simp only [huv', hxv', hyv', hv_ne_vid, Bool.false_eq_true, ↓reduceIte]
            grind

theorem subdivide_absent_vertex (vid : Nat) (fs : List (Nat × Nat × Nat))
    (hfs : ∀ f ∈ fs, validFace vid f) (w : Nat → Rat) (z : Nat) (hz : z < vid)
    (hnot : ∀ f ∈ fs, f.1 ≠ z ∧ f.2.1 ≠ z ∧ f.2.2 ≠ z) :
    faceCount z (subdivideFaces vid fs).2.1 = 0 ∧
    otherSum z w (subdivideFaces vid fs).2.1 = 0 ∧
    adjWeightSum (subdivideFaces vid fs).2.2 w z = 0 := by
  induction fs generalizing vid with
  | nil => simp [subdivideFaces, faceCount, otherSum, adjWeightSum]
  | cons f rest ih =>
    rcases f with ⟨u, x, y⟩
    have hnot0 := hnot (u, x, y) (List.Mem.head rest)
    have hrest : ∀ g ∈ rest, validFace (vid + 1) g := by
      intro g hg
      have hg' := hfs g (List.Mem.tail _ hg)
      simp only [validFace] at hg' ⊢
      omega
    rcases ih (vid + 1) hrest (by omega) (fun g hg => hnot g (List.Mem.tail _ hg)) with ⟨h1, h2, h3⟩
    have hu : (u == z) = false := beq_false_of_ne hnot0.1
    have hx : (x == z) = false := beq_false_of_ne hnot0.2.1
    have hy : (y == z) = false := beq_false_of_ne hnot0.2.2
    have hvid : (vid == z) = false := beq_false_of_ne (by omega)
    simp only [subdivideFaces]
    refine ⟨?_, ?_, ?_⟩
    · rw [faceCount_cons, faceCount_cons, faceCount_cons, h1]
      simp only [hu, hx, hy, hvid, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    · rw [otherSum_cons, otherSum_cons, otherSum_cons, h2]
      simp only [hu, hx, hy, hvid, Bool.false_eq_true, ↓reduceIte]; grind
    · rw [adjWeightSum_cons, adjWeightSum_cons, adjWeightSum_cons, h3]
      simp only [hu, hx, hy, hvid, Bool.false_eq_true, ↓reduceIte]; grind

theorem subdivide_new_vertex (a : Rat) (ha : 0 < a) (vid : Nat) (hvid4 : 4 ≤ vid) (w : Nat → Rat)
    (hw3 : w 3 = 0) (hwpos : ∀ y < vid, y ≠ 3 → 0 < w y)
    (fs : List (Nat × Nat × Nat)) (hfs : ∀ f ∈ fs, validFace vid f)
    (z : Nat) (hz1 : vid ≤ z) (hz2 : z < vid + fs.length) :
    let w' := updateWeights a vid w fs
    0 < w' z ∧
    faceCount z (subdivideFaces vid fs).2.1 = 3 ∧
    otherSum z w' (subdivideFaces vid fs).2.1 = (2 / a) * w' z ∧
    adjWeightSum (subdivideFaces vid fs).2.2 w' z = (1 / a) * w' z := by
  induction fs generalizing vid w with
  | nil => simp at hz2; omega
  | cons f rest ih =>
    rcases f with ⟨u, x, y⟩
    have hf := hfs (u, x, y) (List.Mem.head rest)
    simp only [validFace] at hf
    rcases hf with ⟨hu, hx, hy, hux, hxy, hyu⟩
    let w1 : Nat → Rat := fun t => if t == vid then a * (w u + w x + w y) else w t
    have hsum_pos : 0 < w u + w x + w y := by
      by_cases hu3 : u = 3
      · have hx3 : x ≠ 3 := by omega
        have hy3 : y ≠ 3 := by omega
        have hpx := hwpos x hx hx3
        have hpy := hwpos y hy hy3
        rw [hu3, hw3]; grind
      · have hpu := hwpos u hu hu3
        have hpx : 0 ≤ w x := by
          by_cases hx3 : x = 3
          · rw [hx3, hw3]; exact Rat.le_refl
          · exact Rat.le_of_lt (hwpos x hx hx3)
        have hpy : 0 ≤ w y := by
          by_cases hy3 : y = 3
          · rw [hy3, hw3]; exact Rat.le_refl
          · exact Rat.le_of_lt (hwpos y hy hy3)
        grind
    have hrest : ∀ g ∈ rest, validFace (vid + 1) g := by
      intro g hg
      have hg' := hfs g (List.Mem.tail _ hg)
      simp only [validFace] at hg' ⊢
      omega
    by_cases hzv : z = vid
    · subst hzv
      have hw'_z : updateWeights a (z + 1) w1 rest z = a * (w u + w x + w y) := by
        rw [updateWeights_lt _ _ _ _ z (by omega)]; simp [w1]
      have hw'_u : updateWeights a (z + 1) w1 rest u = w u := by
        rw [updateWeights_lt _ _ _ _ u (by omega)]
        have hne : (u == z) = false := beq_false_of_ne (by omega)
        simp only [w1, hne, Bool.false_eq_true, ↓reduceIte]
      have hw'_x : updateWeights a (z + 1) w1 rest x = w x := by
        rw [updateWeights_lt _ _ _ _ x (by omega)]
        have hne : (x == z) = false := beq_false_of_ne (by omega)
        simp only [w1, hne, Bool.false_eq_true, ↓reduceIte]
      have hw'_y : updateWeights a (z + 1) w1 rest y = w y := by
        rw [updateWeights_lt _ _ _ _ y (by omega)]
        have hne : (y == z) = false := beq_false_of_ne (by omega)
        simp only [w1, hne, Bool.false_eq_true, ↓reduceIte]
      have habs := subdivide_absent_vertex (z + 1) rest hrest (updateWeights a (z + 1) w1 rest) z (by omega)
        (fun g hg => by
          have hg' := hfs g (List.Mem.tail _ hg)
          simp only [validFace] at hg'
          exact ⟨by omega, by omega, by omega⟩)
      have huz : (u == z) = false := beq_false_of_ne (by omega)
      have hxz : (x == z) = false := beq_false_of_ne (by omega)
      have hyz : (y == z) = false := beq_false_of_ne (by omega)
      have ha0 : a ≠ 0 := by grind
      have hc : a⁻¹ * a = 1 := Rat.inv_mul_cancel _ ha0
      simp only [subdivideFaces, updateWeights]
      change 0 < updateWeights a (z + 1) w1 rest z ∧
        faceCount z ((u, x, z) :: (x, y, z) :: (y, u, z) :: (subdivideFaces (z + 1) rest).2.1) = 3 ∧
        otherSum z (updateWeights a (z + 1) w1 rest)
          ((u, x, z) :: (x, y, z) :: (y, u, z) :: (subdivideFaces (z + 1) rest).2.1) =
          (2 / a) * updateWeights a (z + 1) w1 rest z ∧
        adjWeightSum ((u, z) :: (x, z) :: (y, z) :: (subdivideFaces (z + 1) rest).2.2)
          (updateWeights a (z + 1) w1 rest) z =
          (1 / a) * updateWeights a (z + 1) w1 rest z
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hw'_z]; exact Rat.mul_pos ha hsum_pos
      · rw [faceCount_cons, faceCount_cons, faceCount_cons, habs.1]
        simp only [beq_self_eq_true, huz, hxz, hyz, Bool.or_true, ↓reduceIte]
      · rw [otherSum_cons, otherSum_cons, otherSum_cons, habs.2.1, hw'_u, hw'_x, hw'_y, hw'_z, Rat.div_def]
        simp only [beq_self_eq_true, huz, hxz, hyz, Bool.false_eq_true, ↓reduceIte]
        calc (w u + w x) + ((w x + w y) + ((w y + w u) + 0))
            = 2 * (a⁻¹ * a) * (w u + w x + w y) := by rw [hc]; grind
          _ = 2 * a⁻¹ * (a * (w u + w x + w y)) := by grind
      · rw [adjWeightSum_cons, adjWeightSum_cons, adjWeightSum_cons, habs.2.2, hw'_u, hw'_x, hw'_y, hw'_z, Rat.div_def]
        simp only [beq_self_eq_true, huz, hxz, hyz, Bool.false_eq_true, ↓reduceIte]
        calc (0 + w u) + ((0 + w x) + ((0 + w y) + 0))
            = 1 * (a⁻¹ * a) * (w u + w x + w y) := by rw [hc]; grind
          _ = 1 * a⁻¹ * (a * (w u + w x + w y)) := by grind
    · have hw1_3 : w1 3 = 0 := by
        simp only [w1]
        have hne : (3 == vid) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hw3]
      have hw1_pos : ∀ y < vid + 1, y ≠ 3 → 0 < w1 y := by
        intro t ht ht3
        simp only [w1]
        by_cases htv : t = vid
        · subst htv; simp only [beq_self_eq_true, ↓reduceIte]; exact Rat.mul_pos ha hsum_pos
        · simp only [beq_false_of_ne htv, Bool.false_eq_true, ↓reduceIte]
          exact hwpos t (by omega) ht3
      simp only [List.length_cons] at hz2
      have hrec := ih (vid + 1) (by omega) w1 hw1_3 hw1_pos hrest (by omega) (by omega)
      have huz : (u == z) = false := beq_false_of_ne (by omega)
      have hxz : (x == z) = false := beq_false_of_ne (by omega)
      have hyz : (y == z) = false := beq_false_of_ne (by omega)
      have hvidz : (vid == z) = false := beq_false_of_ne (by omega)
      simp only [subdivideFaces, updateWeights]
      change 0 < updateWeights a (vid + 1) w1 rest z ∧
        faceCount z ((u, x, vid) :: (x, y, vid) :: (y, u, vid) :: (subdivideFaces (vid + 1) rest).2.1) = 3 ∧
        otherSum z (updateWeights a (vid + 1) w1 rest)
          ((u, x, vid) :: (x, y, vid) :: (y, u, vid) :: (subdivideFaces (vid + 1) rest).2.1) =
          (2 / a) * updateWeights a (vid + 1) w1 rest z ∧
        adjWeightSum ((u, vid) :: (x, vid) :: (y, vid) :: (subdivideFaces (vid + 1) rest).2.2)
          (updateWeights a (vid + 1) w1 rest) z =
          (1 / a) * updateWeights a (vid + 1) w1 rest z
      refine ⟨hrec.1, ?_, ?_, ?_⟩
      · rw [faceCount_cons, faceCount_cons, faceCount_cons, hrec.2.1]
        simp only [huz, hxz, hyz, hvidz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      · rw [otherSum_cons, otherSum_cons, otherSum_cons, hrec.2.2.1]
        simp only [huz, hxz, hyz, hvidz, Bool.false_eq_true, ↓reduceIte]; grind
      · rw [adjWeightSum_cons, adjWeightSum_cons, adjWeightSum_cons, hrec.2.2.2]
        simp only [huz, hxz, hyz, hvidz, Bool.false_eq_true, ↓reduceIte]; grind

theorem weightsAt_pos (m : Nat) (lam : Rat) (hlam : 0 < lam)
    (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam) :
    ∀ j, j ≤ m →
      weightsAt m lam j 3 = 0 ∧
      ∀ v < (apollonian j).numVerts, v ≠ 3 → 0 < weightsAt m lam j v := by
  intro j
  induction j with
  | zero =>
    intro _
    constructor
    · rfl
    · intro v hv hv3
      simp only [apollonian, G0] at hv
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> (simp only [weightsAt, w0]; decide)
  | succ j ih =>
    intro hjm
    rcases ih (by omega) with ⟨ih3, ihpos⟩
    have ha := alpha_pos m (j + 1) lam hlam (by omega) (by omega) hlam2
    have hvalid := (apollonian_valid j).1
    have h4le : 4 ≤ (apollonian j).numVerts := apollonian_numVerts_mono 0 j (Nat.zero_le j)
    constructor
    · rw [weightsAt_frozen m lam j 3 (by omega), ih3]
    · intro v hv hv3
      simp only [apollonian, stepGraph, subdivideFaces_fst] at hv
      by_cases hvold : v < (apollonian j).numVerts
      · rw [weightsAt_frozen m lam j v hvold]
        exact ihpos v hvold hv3
      · have hnew := subdivide_new_vertex (alpha m lam (j + 1)) ha (apollonian j).numVerts h4le
          (weightsAt m lam j) ih3 ihpos (apollonian j).faces hvalid v (by omega) hv
        exact hnew.1

theorem adjWeightSum_old_edges_zero (n : Nat) (es : List (Nat × Nat))
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (w : Nat → Rat) (v : Nat) (hv : n ≤ v) :
    adjWeightSum es w v = 0 := by
  induction es with
  | nil => simp [adjWeightSum]
  | cons e rest ih =>
    rcases hvalid e (List.Mem.head rest) with ⟨h1, h2⟩
    have hrec := ih (fun e' he' => hvalid e' (List.Mem.tail e he'))
    have he1 : (e.1 == v) = false := beq_false_of_ne (by omega)
    have he2 : (e.2 == v) = false := beq_false_of_ne (by omega)
    rw [adjWeightSum_cons, hrec]
    simp only [he1, he2, Bool.false_eq_true, ↓reduceIte]; grind

theorem exists_birth_level (m v : Nat) (hv4 : 4 ≤ v) (hv : v < (apollonian m).numVerts) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ (apollonian (k - 1)).numVerts ≤ v ∧ v < (apollonian k).numVerts := by
  induction m with
  | zero => simp [apollonian, G0] at hv; omega
  | succ m' ihm =>
    by_cases hvm' : v < (apollonian m').numVerts
    · rcases ihm hvm' with ⟨k, hk1, hkm', hlo, hhi⟩
      exact ⟨k, hk1, by omega, hlo, hhi⟩
    · exact ⟨m' + 1, by omega, by omega, by simp; omega, hv⟩

theorem apollonian_vertex_cw_bound (m : Nat) (lam : Rat)
    (hlam : 0 < lam) (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam)
    (h16m : 16 * (m : Rat) ≤ lam)
    (v : Nat) (hv : v < (apollonian m).numVerts) (hv3 : v ≠ 3) :
    adjWeightSum (apollonian m).edges (weightsAt m lam m) v ≤
      (lam + 16 * (m : Rat) + 68) * weightsAt m lam m v := by
  have hevol : ∀ k, k ≤ m → v < (apollonian k).numVerts →
      ∀ r, k + r ≤ m →
        faceCount v (apollonian (k + r)).faces = faceCount v (apollonian k).faces * 2 ^ r ∧
        (k + r < m →
          otherSum v (weightsAt m lam (k + r + 1)) (apollonian (k + r + 1)).faces =
            (1 + 2 * alpha m lam (k + r + 1)) * otherSum v (weightsAt m lam (k + r)) (apollonian (k + r)).faces +
            2 * alpha m lam (k + r + 1) * (((faceCount v (apollonian k).faces : Nat) : Rat) * ((2 ^ r : Nat) : Rat)) *
              weightsAt m lam k v ∧
          adjWeightSum (apollonian (k + r + 1)).edges (weightsAt m lam (k + r + 1)) v =
            adjWeightSum (apollonian (k + r)).edges (weightsAt m lam (k + r)) v +
            alpha m lam (k + r + 1) * (((faceCount v (apollonian k).faces : Nat) : Rat) * ((2 ^ r : Nat) : Rat)) *
              weightsAt m lam k v +
            alpha m lam (k + r + 1) * otherSum v (weightsAt m lam (k + r)) (apollonian (k + r)).faces) := by
    intro k hkm hvk r
    induction r with
    | zero =>
      intro _
      have hfc0 : faceCount v (apollonian (k + 0)).faces = faceCount v (apollonian k).faces * 2 ^ 0 := by simp
      refine ⟨hfc0, fun _ => ?_⟩
      have hsub := subdivide_old_vertex (alpha m lam (k + 1)) (apollonian k).numVerts
        (weightsAt m lam k) (apollonian k).faces (apollonian_valid k).1 v hvk
      have hcongr : adjWeightSum (apollonian k).edges (weightsAt m lam (k + 1)) v =
          adjWeightSum (apollonian k).edges (weightsAt m lam k) v := by
        apply adjWeightSum_congr
        intro e he
        rcases (apollonian_valid k).2 e he with ⟨e1, e2⟩
        exact ⟨weightsAt_frozen m lam k e.1 e1, weightsAt_frozen m lam k e.2 e2⟩
      simp only [Nat.add_zero]
      have h20 : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
      rw [h20]
      constructor
      · have h1 := hsub.2.1
        simp only [apollonian, stepGraph, weightsAt] at h1 ⊢; grind
      · simp only [apollonian, stepGraph, adjWeightSum_append]
        rw [hcongr]
        have h2 := hsub.2.2
        simp only [weightsAt] at h2 ⊢; grind
    | succ r ih =>
      intro hkr
      have hvk_r : v < (apollonian (k + r)).numVerts :=
        Nat.lt_of_lt_of_le hvk (apollonian_numVerts_mono k (k + r) (by omega))
      have hsub_r := subdivide_old_vertex (alpha m lam (k + r + 1)) (apollonian (k + r)).numVerts
        (weightsAt m lam (k + r)) (apollonian (k + r)).faces (apollonian_valid (k + r)).1 v hvk_r
      have hadd : k + (r + 1) = (k + r) + 1 := by omega
      have hfc_succ : faceCount v (apollonian (k + (r + 1))).faces = faceCount v (apollonian k).faces * 2 ^ (r + 1) := by
        have h1 := (ih (by omega)).1
        have h2 := hsub_r.1
        rw [hadd]
        simp only [apollonian, stepGraph]
        rw [h2, h1, Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc]
      refine ⟨hfc_succ, fun _ => ?_⟩
      have hvk_r1 : v < (apollonian (k + (r + 1))).numVerts :=
        Nat.lt_of_lt_of_le hvk (apollonian_numVerts_mono k (k + (r + 1)) (by omega))
      have hsub := subdivide_old_vertex (alpha m lam (k + (r + 1) + 1)) (apollonian (k + (r + 1))).numVerts
        (weightsAt m lam (k + (r + 1))) (apollonian (k + (r + 1))).faces (apollonian_valid (k + (r + 1))).1 v hvk_r1
      have hcongr : adjWeightSum (apollonian (k + (r + 1))).edges (weightsAt m lam (k + (r + 1) + 1)) v =
          adjWeightSum (apollonian (k + (r + 1))).edges (weightsAt m lam (k + (r + 1))) v := by
        apply adjWeightSum_congr
        intro e he
        rcases (apollonian_valid (k + (r + 1))).2 e he with ⟨e1, e2⟩
        exact ⟨weightsAt_frozen m lam (k + (r + 1)) e.1 e1, weightsAt_frozen m lam (k + (r + 1)) e.2 e2⟩
      have hwf : weightsAt m lam (k + (r + 1)) v = weightsAt m lam k v :=
        weightsAt_frozen_le m lam k (k + (r + 1)) (by omega) v hvk
      have hfc_cast : ((faceCount v (apollonian (k + (r + 1))).faces : Nat) : Rat) =
          ((faceCount v (apollonian k).faces : Nat) : Rat) * ((2 ^ (r + 1) : Nat) : Rat) := by
        rw [hfc_succ, rat_natCast_mul]
      constructor
      · have h1 := hsub.2.1
        rw [hfc_cast, hwf] at h1
        exact h1
      · have hstep_e : (apollonian (k + (r + 1) + 1)).edges =
            (apollonian (k + (r + 1))).edges ++
              (subdivideFaces (apollonian (k + (r + 1))).numVerts (apollonian (k + (r + 1))).faces).2.2 := rfl
        rw [hstep_e, adjWeightSum_append, hcongr]
        have h2 := hsub.2.2
        rw [hfc_cast, hwf] at h2
        change adjWeightSum (apollonian (k + (r + 1))).edges (weightsAt m lam (k + (r + 1))) v +
            adjWeightSum (subdivideFaces (apollonian (k + (r + 1))).numVerts (apollonian (k + (r + 1))).faces).2.2
              (updateWeights (alpha m lam (k + (r + 1) + 1)) (apollonian (k + (r + 1))).numVerts
                (weightsAt m lam (k + (r + 1))) (apollonian (k + (r + 1))).faces) v = _
        rw [h2]; grind
  by_cases hv4 : v < 4
  · have hcases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    have hvk0 : v < (apollonian 0).numVerts := hv4
    have hw0_v : weightsAt m lam 0 v = 1 := by
      rcases hcases with rfl | rfl | rfl <;> rfl
    have hfc0 : faceCount v (apollonian 0).faces = 2 := by
      rcases hcases with rfl | rfl | rfl <;> rfl
    have hos0 : otherSum v (weightsAt m lam 0) (apollonian 0).faces = 2 := by
      rcases hcases with rfl | rfl | rfl <;> (simp only [weightsAt, w0, apollonian, G0, otherSum, List.map, List.sum_cons, List.sum_nil]; grind)
    have haw0 : adjWeightSum (apollonian 0).edges (weightsAt m lam 0) v = 2 := by
      rcases hcases with rfl | rfl | rfl <;> (simp only [weightsAt, w0, apollonian, G0, adjWeightSum, List.map, List.sum_cons, List.sum_nil]; grind)
    have hwm_v : weightsAt m lam m v = 1 := by
      rw [weightsAt_frozen_le m lam 0 m (Nat.zero_le m) v hvk0, hw0_v]
    have hrec := recurrence_final_k0 m lam hlam hlam2 h16m
      (fun r => otherSum v (weightsAt m lam r) (apollonian r).faces)
      (fun r => adjWeightSum (apollonian r).edges (weightsAt m lam r) v)
      hos0 haw0
      (fun r hr => by
        have h := (hevol 0 (Nat.zero_le m) hvk0 r (by omega)).2 (by omega)
        simp only [Nat.zero_add, hfc0, hw0_v] at h
        exact h.1)
      (fun r hr => by
        have h := (hevol 0 (Nat.zero_le m) hvk0 r (by omega)).2 (by omega)
        simp only [Nat.zero_add, hfc0, hw0_v] at h
        exact h.2)
    rw [hwm_v]
    exact hrec
  · rcases exists_birth_level m v (by omega) hv with ⟨k, hk1, hkm, hlo, hhi⟩
    have hkm1 : k - 1 + 1 = k := by omega
    have hpos_prev := weightsAt_pos m lam hlam hlam2 (k - 1) (by omega)
    have ha_k := alpha_pos m k lam hlam hk1 hkm hlam2
    have h4le : 4 ≤ (apollonian (k - 1)).numVerts := apollonian_numVerts_mono 0 (k - 1) (Nat.zero_le _)
    have hstep_nv : (apollonian k).numVerts = (apollonian (k - 1)).numVerts + (apollonian (k - 1)).faces.length := by
      have h : (apollonian (k - 1 + 1)).numVerts = (apollonian (k - 1)).numVerts + (apollonian (k - 1)).faces.length := by
        simp only [apollonian, stepGraph, subdivideFaces_fst]
      rw [hkm1] at h; exact h
    have hnew := subdivide_new_vertex (alpha m lam k) ha_k (apollonian (k - 1)).numVerts h4le
      (weightsAt m lam (k - 1)) hpos_prev.1 hpos_prev.2 (apollonian (k - 1)).faces
      (apollonian_valid (k - 1)).1 v hlo (by omega)
    have hwk_eq : weightsAt m lam k =
        updateWeights (alpha m lam k) (apollonian (k - 1)).numVerts (weightsAt m lam (k - 1)) (apollonian (k - 1)).faces := by
      have h : weightsAt m lam (k - 1 + 1) =
          updateWeights (alpha m lam (k - 1 + 1)) (apollonian (k - 1)).numVerts (weightsAt m lam (k - 1)) (apollonian (k - 1)).faces := rfl
      rw [hkm1] at h; exact h
    have hfk_eq : (apollonian k).faces = (subdivideFaces (apollonian (k - 1)).numVerts (apollonian (k - 1)).faces).2.1 := by
      have h : (apollonian (k - 1 + 1)).faces = (subdivideFaces (apollonian (k - 1)).numVerts (apollonian (k - 1)).faces).2.1 := rfl
      rw [hkm1] at h; exact h
    have hek_eq : (apollonian k).edges =
        (apollonian (k - 1)).edges ++ (subdivideFaces (apollonian (k - 1)).numVerts (apollonian (k - 1)).faces).2.2 := by
      have h : (apollonian (k - 1 + 1)).edges =
          (apollonian (k - 1)).edges ++ (subdivideFaces (apollonian (k - 1)).numVerts (apollonian (k - 1)).faces).2.2 := rfl
      rw [hkm1] at h; exact h
    have hfc_k : faceCount v (apollonian k).faces = 3 := by rw [hfk_eq]; exact hnew.2.1
    have hos_k : otherSum v (weightsAt m lam k) (apollonian k).faces = (2 / alpha m lam k) * weightsAt m lam k v := by
      rw [hwk_eq, hfk_eq]; exact hnew.2.2.1
    have haw_k : adjWeightSum (apollonian k).edges (weightsAt m lam k) v = (1 / alpha m lam k) * weightsAt m lam k v := by
      rw [hek_eq, adjWeightSum_append,
          adjWeightSum_old_edges_zero _ _ (apollonian_valid (k - 1)).2 _ v hlo, hwk_eq]
      rw [hnew.2.2.2]; grind
    have hwm_v : weightsAt m lam m v = weightsAt m lam k v :=
      weightsAt_frozen_le m lam k m hkm v hhi
    have hwv_nn : 0 ≤ weightsAt m lam k v := Rat.le_of_lt (by rw [hwk_eq]; exact hnew.1)
    have hrec := recurrence_final_kpos m k lam (weightsAt m lam k v) hk1 hkm hlam hlam2 h16m hwv_nn
      (fun r => otherSum v (weightsAt m lam (k + r)) (apollonian (k + r)).faces)
      (fun r => adjWeightSum (apollonian (k + r)).edges (weightsAt m lam (k + r)) v)
      (by simp only [Nat.add_zero]; exact haw_k)
      (by simp only [Nat.add_zero]; exact hos_k)
      (fun r hr => by
        have h := (hevol k hkm hhi r (by omega)).2 hr
        rw [hfc_k] at h
        exact h.1)
      (fun r hr => by
        have h := (hevol k hkm hhi r (by omega)).2 hr
        rw [hfc_k] at h
        exact h.2)
    have hkm_eq : k + (m - k) = m := by omega
    rw [hkm_eq] at hrec
    rw [hwm_v]
    exact hrec

theorem apollonian_upper_bound (m : Nat) (lam : Rat)
    (hlam : 0 < lam) (hlam2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam)
    (h16m : 16 * (m : Rat) ≤ lam)
    (x : Nat → Rat) (hx3 : x 3 = 0) :
    quadForm (apollonian m).edges x ≤ (lam + 16 * (m : Rat) + 68) * normSq (apollonian m).numVerts x := by
  have hpos := weightsAt_pos m lam hlam hlam2 m (Nat.le_refl m)
  have hU : 0 ≤ lam + 16 * (m : Rat) + 68 := by
    have := rat_natCast_le (Nat.zero_le m); grind
  exact collatz_wielandt_no_o (apollonian m).numVerts (apollonian m).edges (apollonian_valid m).2
    (weightsAt m lam m) hpos.1 hpos.2 (lam + 16 * (m : Rat) + 68) hU
    (fun v hv hv3 => apollonian_vertex_cw_bound m lam hlam hlam2 h16m v hv hv3) x hx3


/-! ## Section 5: Lower Bound via Private-Neighbor 2D Orthogonal Subspace -/

inductive VSide where
  | A : VSide
  | B : VSide
  | Other : VSide
deriving BEq, DecidableEq

@[simp] theorem vside_beq_AA : (VSide.A == VSide.A) = true := rfl
@[simp] theorem vside_beq_AB : (VSide.A == VSide.B) = false := rfl
@[simp] theorem vside_beq_AO : (VSide.A == VSide.Other) = false := rfl
@[simp] theorem vside_beq_BA : (VSide.B == VSide.A) = false := rfl
@[simp] theorem vside_beq_BB : (VSide.B == VSide.B) = true := rfl
@[simp] theorem vside_beq_BO : (VSide.B == VSide.Other) = false := rfl
@[simp] theorem vside_beq_OA : (VSide.Other == VSide.A) = false := rfl
@[simp] theorem vside_beq_OB : (VSide.Other == VSide.B) = false := rfl
@[simp] theorem vside_beq_OO : (VSide.Other == VSide.Other) = true := rfl

instance : LawfulBEq VSide where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

theorem face_step_counts_bool (u0 x0 y0 u1 x1 y1 : Bool)
    (hux0 : !(u0 && x0)) (hxy0 : !(x0 && y0)) (hyu0 : !(y0 && u0))
    (hux1 : !(u1 && x1)) (hxy1 : !(x1 && y1)) (hyu1 : !(y1 && u1))
    (hu01 : !(u0 && u1)) (hx01 : !(x0 && x1)) (hy01 : !(y0 && y1)) :
    ((if ((u0 || x0) && (u1 || x1)) then 1 else 0) +
     (if ((x0 || y0) && (x1 || y1)) then 1 else 0) +
     (if ((y0 || u0) && (y1 || u1)) then 1 else 0) =
     (if ((u0 || x0 || y0) && (u1 || x1 || y1)) then 1 else 0)) ∧
    ((if ((u0 || x0) && !(u1 || x1)) then 1 else 0) +
     (if ((x0 || y0) && !(x1 || y1)) then 1 else 0) +
     (if ((y0 || u0) && !(y1 || u1)) then 1 else 0) =
     2 * (if ((u0 || x0 || y0) && !(u1 || x1 || y1)) then 1 else 0) +
     (if ((u0 || x0 || y0) && (u1 || x1 || y1)) then 1 else 0)) ∧
    ((if ((u1 || x1) && !(u0 || x0)) then 1 else 0) +
     (if ((x1 || y1) && !(x0 || y0)) then 1 else 0) +
     (if ((y1 || u1) && !(y0 || u0)) then 1 else 0) =
     2 * (if ((u1 || x1 || y1) && !(u0 || x0 || y0)) then 1 else 0) +
     (if ((u0 || x0 || y0) && (u1 || x1 || y1)) then 1 else 0)) := by
  cases u0 <;> cases x0 <;> cases y0 <;> cases u1 <;> cases x1 <;> cases y1 <;> simp_all

def faceHas (v : Nat) (f : Nat × Nat × Nat) : Bool :=
  f.1 == v || f.2.1 == v || f.2.2 == v

def sideOfFace (f : Nat × Nat × Nat) : VSide :=
  if faceHas 0 f && !faceHas 1 f then VSide.A
  else if faceHas 1 f && !faceHas 0 f then VSide.B
  else VSide.Other

def updateSide (vid : Nat) (sd : Nat → VSide) : List (Nat × Nat × Nat) → Nat → VSide
  | [] => sd
  | f :: rest =>
    let sd' := fun z => if z == vid then sideOfFace f else sd z
    updateSide (vid + 1) sd' rest

def sideAt : Nat → Nat → VSide
  | 0 => fun _ => VSide.Other
  | j + 1 => updateSide (apollonian j).numVerts (sideAt j) (apollonian j).faces

def count01 (fs : List (Nat × Nat × Nat)) : Nat :=
  (fs.filter (fun f => faceHas 0 f && faceHas 1 f)).length

def count0Only (fs : List (Nat × Nat × Nat)) : Nat :=
  (fs.filter (fun f => faceHas 0 f && !faceHas 1 f)).length

def count1Only (fs : List (Nat × Nat × Nat)) : Nat :=
  (fs.filter (fun f => faceHas 1 f && !faceHas 0 f)).length

def countSide (n : Nat) (sd : Nat → VSide) (target : VSide) : Nat :=
  ((List.range n).filter (fun v => sd v == target)).length

def cleanFace (sd : Nat → VSide) (f : Nat × Nat × Nat) : Prop :=
  ((sd f.1 = VSide.A ∨ sd f.2.1 = VSide.A ∨ sd f.2.2 = VSide.A) →
    f.1 ≠ 1 ∧ f.2.1 ≠ 1 ∧ f.2.2 ≠ 1 ∧ sd f.1 ≠ VSide.B ∧ sd f.2.1 ≠ VSide.B ∧ sd f.2.2 ≠ VSide.B) ∧
  ((sd f.1 = VSide.B ∨ sd f.2.1 = VSide.B ∨ sd f.2.2 = VSide.B) →
    f.1 ≠ 0 ∧ f.2.1 ≠ 0 ∧ f.2.2 ≠ 0 ∧ sd f.1 ≠ VSide.A ∧ sd f.2.1 ≠ VSide.A ∧ sd f.2.2 ≠ VSide.A)

def isASupp (sd : Nat → VSide) (v : Nat) : Prop := v = 0 ∨ sd v = VSide.A
def isBSupp (sd : Nat → VSide) (v : Nat) : Prop := v = 1 ∨ sd v = VSide.B

def cleanEdge (sd : Nat → VSide) (e : Nat × Nat) : Prop :=
  ¬ (isASupp sd e.1 ∧ isBSupp sd e.2) ∧ ¬ (isBSupp sd e.1 ∧ isASupp sd e.2)

theorem updateSide_lt (vid : Nat) (sd : Nat → VSide) (fs : List (Nat × Nat × Nat))
    (z : Nat) (hz : z < vid) :
    updateSide vid sd fs z = sd z := by
  induction fs generalizing vid sd with
  | nil => rfl
  | cons f rest ih =>
    simp only [updateSide]
    rw [ih (vid + 1) _ (by omega)]
    have hne : (z == vid) = false := beq_false_of_ne (by omega)
    simp [hne]

theorem sideAt_frozen (j z : Nat) (hz : z < (apollonian j).numVerts) :
    sideAt (j + 1) z = sideAt j z :=
  updateSide_lt _ _ _ z hz

theorem sideAt_frozen_le (k j : Nat) (hkj : k ≤ j) (z : Nat) (hz : z < (apollonian k).numVerts) :
    sideAt j z = sideAt k z := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ j ih =>
    by_cases hkj' : k = j + 1
    · subst hkj'; rfl
    · have hle : k ≤ j := by omega
      have hnv := apollonian_numVerts_mono k j hle
      rw [sideAt_frozen j z (by omega), ih hle]

theorem sideAt_small (j : Nat) :
    sideAt j 0 = VSide.Other ∧ sideAt j 1 = VSide.Other ∧
    sideAt j 2 = VSide.Other ∧ sideAt j 3 = VSide.Other := by
  have h0 := sideAt_frozen_le 0 j (Nat.zero_le j)
  exact ⟨h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide)⟩

theorem count01_cons (f : Nat × Nat × Nat) (fs : List (Nat × Nat × Nat)) :
    count01 (f :: fs) = (if (faceHas 0 f && faceHas 1 f) then 1 else 0) + count01 fs := by
  simp only [count01, List.filter_cons]
  split <;> simp [List.length_cons, Nat.add_comm]

theorem count0Only_cons (f : Nat × Nat × Nat) (fs : List (Nat × Nat × Nat)) :
    count0Only (f :: fs) = (if (faceHas 0 f && !faceHas 1 f) then 1 else 0) + count0Only fs := by
  simp only [count0Only, List.filter_cons]
  split <;> simp [List.length_cons, Nat.add_comm]

theorem count1Only_cons (f : Nat × Nat × Nat) (fs : List (Nat × Nat × Nat)) :
    count1Only (f :: fs) = (if (faceHas 1 f && !faceHas 0 f) then 1 else 0) + count1Only fs := by
  simp only [count1Only, List.filter_cons]
  split <;> simp [List.length_cons, Nat.add_comm]

theorem subdivide_face_counts (vid : Nat) (hvid4 : 4 ≤ vid) (fs : List (Nat × Nat × Nat))
    (hfs : ∀ f ∈ fs, validFace vid f) :
    count01 (subdivideFaces vid fs).2.1 = count01 fs ∧
    count0Only (subdivideFaces vid fs).2.1 = 2 * count0Only fs + count01 fs ∧
    count1Only (subdivideFaces vid fs).2.1 = 2 * count1Only fs + count01 fs := by
  induction fs generalizing vid with
  | nil => simp [subdivideFaces, count01, count0Only, count1Only]
  | cons f rest ih =>
    rcases f with ⟨u, x, y⟩
    have hf := hfs (u, x, y) (List.Mem.head rest)
    simp only [validFace] at hf
    rcases hf with ⟨hu, hx, hy, hux, hxy, hyu⟩
    have hrest : ∀ g ∈ rest, validFace (vid + 1) g := by
      intro g hg
      have hg' := hfs g (List.Mem.tail _ hg)
      simp only [validFace] at hg' ⊢
      omega
    rcases ih (vid + 1) (by omega) hrest with ⟨ih01, ih0, ih1⟩
    have hv0 : (vid == 0) = false := beq_false_of_ne (by omega)
    have hv1 : (vid == 1) = false := beq_false_of_ne (by omega)
    simp only [subdivideFaces]
    rw [count01_cons, count01_cons, count01_cons, count01_cons, ih01]
    rw [count0Only_cons, count0Only_cons, count0Only_cons, count0Only_cons, ih0]
    rw [count1Only_cons, count1Only_cons, count1Only_cons, count1Only_cons, ih1]
    simp only [faceHas, hv0, hv1, Bool.or_false]
    have hstep := face_step_counts_bool (u == 0) (x == 0) (y == 0) (u == 1) (x == 1) (y == 1)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    rcases hstep with ⟨h01, h0, h1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.add_assoc, ← Nat.add_assoc, h01]; rfl
    · clear h01 h1; rw [← Nat.add_assoc, ← Nat.add_assoc, h0]; grind
    · clear h01 h0; rw [← Nat.add_assoc, ← Nat.add_assoc, h1]; grind

theorem apollonian_face_counts (j : Nat) :
    count01 (apollonian j).faces = 1 ∧
    count0Only (apollonian j).faces = 2 ^ (j + 1) - 1 ∧
    count1Only (apollonian j).faces = 2 ^ (j + 1) - 1 := by
  induction j with
  | zero =>
    refine ⟨by decide, by decide, by decide⟩
  | succ j ih =>
    rcases ih with ⟨ih01, ih0, ih1⟩
    have h4le : 4 ≤ (apollonian j).numVerts := apollonian_numVerts_mono 0 j (Nat.zero_le j)
    rcases subdivide_face_counts (apollonian j).numVerts h4le (apollonian j).faces (apollonian_valid j).1
      with ⟨h01, h0, h1⟩
    simp only [apollonian, stepGraph]
    rw [h01, h0, h1, ih01, ih0, ih1]
    have hp : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
    have hp2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨rfl, by omega, by omega⟩

theorem list_range_add (n k : Nat) :
    List.range (n + k) = List.range n ++ (List.range k).map (fun i => n + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc]

theorem countSide_updateSide (vid : Nat) (sd : Nat → VSide) (fs : List (Nat × Nat × Nat))
    (target : VSide) :
    countSide (vid + fs.length) (updateSide vid sd fs) target =
      countSide vid sd target + (fs.filter (fun f => sideOfFace f == target)).length := by
  induction fs generalizing vid sd with
  | nil => simp [updateSide, countSide]
  | cons f rest ih =>
    let sd1 : Nat → VSide := fun z => if z == vid then sideOfFace f else sd z
    have hlen : vid + (f :: rest).length = (vid + 1) + rest.length := by simp; omega
    simp only [updateSide]
    rw [hlen, ih (vid + 1) sd1]
    have hcs1 : countSide (vid + 1) sd1 target =
        countSide vid sd target + (if (sideOfFace f == target) then 1 else 0) := by
      simp only [countSide, List.range_succ, List.filter_append, List.length_append]
      have hfilt : (List.range vid).filter (fun v => sd1 v == target) =
          (List.range vid).filter (fun v => sd v == target) := by
        apply List.filter_congr
        intro v hv
        rw [List.mem_range] at hv
        have hne : (v == vid) = false := beq_false_of_ne (by omega)
        simp only [sd1, hne, Bool.false_eq_true, ↓reduceIte]
      rw [hfilt]
      simp only [sd1, List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte]
      split <;> simp
    rw [hcs1, List.filter_cons]
    split <;> simp [List.length_cons] <;> omega

theorem sideOfFace_eq_A (f : Nat × Nat × Nat) :
    (sideOfFace f == VSide.A) = (faceHas 0 f && !faceHas 1 f) := by
  simp only [sideOfFace]
  cases h0 : faceHas 0 f <;> cases h1 : faceHas 1 f <;> rfl

theorem sideOfFace_eq_B (f : Nat × Nat × Nat) :
    (sideOfFace f == VSide.B) = (faceHas 1 f && !faceHas 0 f) := by
  simp only [sideOfFace]
  cases h0 : faceHas 0 f <;> cases h1 : faceHas 1 f <;> rfl

theorem apollonian_side_counts (m : Nat) :
    countSide (apollonian m).numVerts (sideAt m) VSide.A = 2 ^ (m + 1) - m - 2 ∧
    countSide (apollonian m).numVerts (sideAt m) VSide.B = 2 ^ (m + 1) - m - 2 := by
  induction m with
  | zero =>
    refine ⟨by decide, by decide⟩
  | succ m ih =>
    rcases ih with ⟨ihA, ihB⟩
    have hfc := apollonian_face_counts m
    simp only [apollonian, stepGraph, subdivideFaces_fst, sideAt]
    rw [countSide_updateSide _ _ _ VSide.A]
    rw [countSide_updateSide _ _ _ VSide.B]
    have hA : ((apollonian m).faces.filter (fun f => sideOfFace f == VSide.A)).length = count0Only (apollonian m).faces := by
      simp only [count0Only]
      congr 1
      apply List.filter_congr
      intro f _; exact sideOfFace_eq_A f
    have hB : ((apollonian m).faces.filter (fun f => sideOfFace f == VSide.B)).length = count1Only (apollonian m).faces := by
      simp only [count1Only]
      congr 1
      apply List.filter_congr
      intro f _; exact sideOfFace_eq_B f
    rw [hA, hB, ihA, ihB, hfc.2.1, hfc.2.2]
    have hp : m + 2 ≤ 2 ^ (m + 1) := by
      clear ihA ihB hfc hA hB
      induction m with
      | zero => omega
      | succ k ihk =>
        have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
    have hp2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    constructor <;> omega

theorem subdivide_clean_and_quad (vid : Nat) (hvid4 : 4 ≤ vid) (sd : Nat → VSide)
    (hsd0 : sd 0 = VSide.Other) (hsd1 : sd 1 = VSide.Other)
    (fs : List (Nat × Nat × Nat))
    (hfs : ∀ f ∈ fs, validFace vid f)
    (hclean : ∀ f ∈ fs, cleanFace sd f) :
    let sd' := updateSide vid sd fs
    (∀ f ∈ (subdivideFaces vid fs).2.1, cleanFace sd' f) ∧
    (∀ e ∈ (subdivideFaces vid fs).2.2, cleanEdge sd' e) ∧
    (∀ (s α β : Rat), 0 ≤ s →
      let y : Nat → Rat := fun v =>
        α * (if v == 0 then s else if sd' v == VSide.A then 1 else 0) +
        β * (if v == 1 then s else if sd' v == VSide.B then 1 else 0)
      2 * α * α * s * ((count0Only fs : Nat) : Rat) + 2 * β * β * s * ((count1Only fs : Nat) : Rat) ≤
        quadForm (subdivideFaces vid fs).2.2 y) := by
  induction fs generalizing vid sd with
  | nil =>
    refine ⟨by simp [subdivideFaces], by simp [subdivideFaces], ?_⟩
    intro s α β _
    simp only [subdivideFaces, count0Only, count1Only, quadForm, List.filter_nil, List.length_nil,
               List.map_nil, List.sum_nil]
    grind
  | cons f rest ih =>
    rcases f with ⟨u, x, y⟩
    have hf := hfs (u, x, y) (List.Mem.head rest)
    simp only [validFace] at hf
    rcases hf with ⟨hu, hx, hy, hux, hxy, hyu⟩
    have hcf := hclean (u, x, y) (List.Mem.head rest)
    dsimp only [cleanFace] at hcf
    let sd1 : Nat → VSide := fun z => if z == vid then sideOfFace (u, x, y) else sd z
    have hsd1_old : ∀ z < vid, sd1 z = sd z := by
      intro z hz
      simp only [sd1, beq_false_of_ne (by omega : z ≠ vid), Bool.false_eq_true, ↓reduceIte]
    have hrest_v : ∀ g ∈ rest, validFace (vid + 1) g := by
      intro g hg
      have hg' := hfs g (List.Mem.tail _ hg)
      simp only [validFace] at hg' ⊢; omega
    have hrest_c : ∀ g ∈ rest, cleanFace sd1 g := by
      intro g hg
      have hg' := hclean g (List.Mem.tail _ hg)
      have hgv := hfs g (List.Mem.tail _ hg)
      simp only [validFace] at hgv
      simp only [cleanFace] at hg' ⊢
      rw [hsd1_old g.1 hgv.1, hsd1_old g.2.1 hgv.2.1, hsd1_old g.2.2 hgv.2.2.1]
      exact hg'
    have hsd1_0 : sd1 0 = VSide.Other := by rw [hsd1_old 0 (by omega)]; exact hsd0
    have hsd1_1 : sd1 1 = VSide.Other := by rw [hsd1_old 1 (by omega)]; exact hsd1
    rcases ih (vid + 1) (by omega) sd1 hsd1_0 hsd1_1 hrest_v hrest_c with ⟨ih_f, ih_e, ih_q⟩
    let sd' := updateSide (vid + 1) sd1 rest
    have hsd'_old : ∀ z < vid, sd' z = sd z := by
      intro z hz
      simp only [sd']
      rw [updateSide_lt (vid + 1) sd1 rest z (by omega), hsd1_old z hz]
    have hsd'_vid : sd' vid = sideOfFace (u, x, y) := by
      simp only [sd']
      rw [updateSide_lt (vid + 1) sd1 rest vid (by omega)]
      simp [sd1]
    have hsd'_u : sd' u = sd u := hsd'_old u hu
    have hsd'_x : sd' x = sd x := hsd'_old x hx
    have hsd'_y : sd' y = sd y := hsd'_old y hy
    -- Establish clean properties for the new vertex vid and corners u, x, y
    have hnoB_if_A : sd' vid = VSide.A →
        u ≠ 1 ∧ x ≠ 1 ∧ y ≠ 1 ∧ sd' u ≠ VSide.B ∧ sd' x ≠ VSide.B ∧ sd' y ≠ VSide.B ∧
        (u = 0 ∨ x = 0 ∨ y = 0) := by
      intro hA
      rw [hsd'_vid] at hA
      simp only [sideOfFace] at hA
      split at hA
      · rename_i h01
        simp only [Bool.and_eq_true, Bool.not_eq_true', faceHas, Bool.or_eq_true, Bool.or_eq_false_iff,
                   beq_iff_eq, beq_eq_false_iff_ne] at h01
        rcases h01 with ⟨hhas0, ⟨⟨hu1, hx1⟩, hy1⟩⟩
        have hnoB : sd u ≠ VSide.B ∧ sd x ≠ VSide.B ∧ sd y ≠ VSide.B := by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have := hcf.2 (Or.inl h); omega
          · have := hcf.2 (Or.inr (Or.inl h)); omega
          · have := hcf.2 (Or.inr (Or.inr h)); omega
        rw [hsd'_u, hsd'_x, hsd'_y]
        exact ⟨hu1, hx1, hy1, hnoB.1, hnoB.2.1, hnoB.2.2, by omega⟩
      · split at hA <;> cases hA
    have hnoA_if_B : sd' vid = VSide.B →
        u ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ sd' u ≠ VSide.A ∧ sd' x ≠ VSide.A ∧ sd' y ≠ VSide.A ∧
        (u = 1 ∨ x = 1 ∨ y = 1) := by
      intro hB
      rw [hsd'_vid] at hB
      simp only [sideOfFace] at hB
      split at hB
      · cases hB
      · split at hB
        · rename_i h10
          simp only [Bool.and_eq_true, Bool.not_eq_true', faceHas, Bool.or_eq_true, Bool.or_eq_false_iff,
                     beq_iff_eq, beq_eq_false_iff_ne] at h10
          rcases h10 with ⟨hhas1, ⟨⟨hu0, hx0⟩, hy0⟩⟩
          have hnoA : sd u ≠ VSide.A ∧ sd x ≠ VSide.A ∧ sd y ≠ VSide.A := by
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · have := hcf.1 (Or.inl h); omega
            · have := hcf.1 (Or.inr (Or.inl h)); omega
            · have := hcf.1 (Or.inr (Or.inr h)); omega
          rw [hsd'_u, hsd'_x, hsd'_y]
          exact ⟨hu0, hx0, hy0, hnoA.1, hnoA.2.1, hnoA.2.2, by omega⟩
        · cases hB
    have hcf' : cleanFace sd' (u, x, y) := by
      simp only [cleanFace] at hcf ⊢
      rw [hsd'_u, hsd'_x, hsd'_y]; exact hcf
    -- Helper: any 2 corners from {u, x, y} plus vid form a cleanFace
    have hpair_clean : ∀ a b, (a = u ∨ a = x ∨ a = y) → (b = u ∨ b = x ∨ b = y) →
        cleanFace sd' (a, b, vid) := by
      intro a b ha hb
      simp only [cleanFace]
      constructor
      · intro hA
        rcases hA with haA | hbA | hvA
        · have h1 : u ≠ 1 ∧ x ≠ 1 ∧ y ≠ 1 ∧ sd' u ≠ VSide.B ∧ sd' x ≠ VSide.B ∧ sd' y ≠ VSide.B := by
            apply hcf'.1
            rcases ha with rfl | rfl | rfl
            · exact Or.inl haA
            · exact Or.inr (Or.inl haA)
            · exact Or.inr (Or.inr haA)
          have hvid_ne_B : sd' vid ≠ VSide.B := by
            intro hB; have := hnoA_if_B hB
            rcases ha with rfl | rfl | rfl <;> exact absurd haA (by grind)
          refine ⟨?_, ?_, by omega, ?_, ?_, hvid_ne_B⟩
          · rcases ha with rfl | rfl | rfl <;> omega
          · rcases hb with rfl | rfl | rfl <;> omega
          · rcases ha with rfl | rfl | rfl <;> grind
          · rcases hb with rfl | rfl | rfl <;> grind
        · have h1 : u ≠ 1 ∧ x ≠ 1 ∧ y ≠ 1 ∧ sd' u ≠ VSide.B ∧ sd' x ≠ VSide.B ∧ sd' y ≠ VSide.B := by
            apply hcf'.1
            rcases hb with rfl | rfl | rfl
            · exact Or.inl hbA
            · exact Or.inr (Or.inl hbA)
            · exact Or.inr (Or.inr hbA)
          have hvid_ne_B : sd' vid ≠ VSide.B := by
            intro hB; have := hnoA_if_B hB
            rcases hb with rfl | rfl | rfl <;> exact absurd hbA (by grind)
          refine ⟨?_, ?_, by omega, ?_, ?_, hvid_ne_B⟩
          · rcases ha with rfl | rfl | rfl <;> omega
          · rcases hb with rfl | rfl | rfl <;> omega
          · rcases ha with rfl | rfl | rfl <;> grind
          · rcases hb with rfl | rfl | rfl <;> grind
        · have h1 := hnoB_if_A hvA
          have hvid_ne_B : sd' vid ≠ VSide.B := by rw [hvA]; decide
          refine ⟨?_, ?_, by omega, ?_, ?_, hvid_ne_B⟩
          · rcases ha with rfl | rfl | rfl <;> omega
          · rcases hb with rfl | rfl | rfl <;> omega
          · rcases ha with rfl | rfl | rfl <;> grind
          · rcases hb with rfl | rfl | rfl <;> grind
      · intro hB
        rcases hB with haB | hbB | hvB
        · have h1 : u ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ sd' u ≠ VSide.A ∧ sd' x ≠ VSide.A ∧ sd' y ≠ VSide.A := by
            apply hcf'.2
            rcases ha with rfl | rfl | rfl
            · exact Or.inl haB
            · exact Or.inr (Or.inl haB)
            · exact Or.inr (Or.inr haB)
          have hvid_ne_A : sd' vid ≠ VSide.A := by
            intro hA; have := hnoB_if_A hA
            rcases ha with rfl | rfl | rfl <;> exact absurd haB (by grind)
          refine ⟨?_, ?_, by omega, ?_, ?_, hvid_ne_A⟩
          · rcases ha with rfl | rfl | rfl <;> omega
          · rcases hb with rfl | rfl | rfl <;> omega
          · rcases ha with rfl | rfl | rfl <;> grind
          · rcases hb with rfl | rfl | rfl <;> grind
        · have h1 : u ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ sd' u ≠ VSide.A ∧ sd' x ≠ VSide.A ∧ sd' y ≠ VSide.A := by
            apply hcf'.2
            rcases hb with rfl | rfl | rfl
            · exact Or.inl hbB
            · exact Or.inr (Or.inl hbB)
            · exact Or.inr (Or.inr hbB)
          have hvid_ne_A : sd' vid ≠ VSide.A := by
            intro hA; have := hnoB_if_A hA
            rcases hb with rfl | rfl | rfl <;> exact absurd hbB (by grind)
          refine ⟨?_, ?_, by omega, ?_, ?_, hvid_ne_A⟩
          · rcases ha with rfl | rfl | rfl <;> omega
          · rcases hb with rfl | rfl | rfl <;> omega
          · rcases ha with rfl | rfl | rfl <;> grind
          · rcases hb with rfl | rfl | rfl <;> grind
        · have h1 := hnoA_if_B hvB
          have hvid_ne_A : sd' vid ≠ VSide.A := by rw [hvB]; decide
          refine ⟨?_, ?_, by omega, ?_, ?_, hvid_ne_A⟩
          · rcases ha with rfl | rfl | rfl <;> omega
          · rcases hb with rfl | rfl | rfl <;> omega
          · rcases ha with rfl | rfl | rfl <;> grind
          · rcases hb with rfl | rfl | rfl <;> grind
    have hedge_clean : ∀ a, (a = u ∨ a = x ∨ a = y) → cleanEdge sd' (a, vid) := by
      intro a ha
      simp only [cleanEdge, isASupp, isBSupp]
      constructor
      · rintro ⟨haA, hvB⟩
        rcases hvB with hvid1 | hvB
        · omega
        · have h1 := hnoA_if_B hvB
          rcases haA with rfl | haA
          · rcases ha with h | h | h <;> omega
          · rcases ha with rfl | rfl | rfl <;> exact absurd haA (by grind)
      · rintro ⟨haB, hvA⟩
        rcases hvA with hvid0 | hvA
        · omega
        · have h1 := hnoB_if_A hvA
          rcases haB with rfl | haB
          · rcases ha with h | h | h <;> omega
          · rcases ha with rfl | rfl | rfl <;> exact absurd haB (by grind)
    simp only [subdivideFaces, updateSide]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | rfl | rfl | hg
      · exact hpair_clean u x (Or.inl rfl) (Or.inr (Or.inl rfl))
      · exact hpair_clean x y (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      · exact hpair_clean y u (Or.inr (Or.inr rfl)) (Or.inl rfl)
      · exact ih_f g hg
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · exact hedge_clean u (Or.inl rfl)
      · exact hedge_clean x (Or.inr (Or.inl rfl))
      · exact hedge_clean y (Or.inr (Or.inr rfl))
      · exact ih_e e he
    · intro s α β hs
      have hq_rest := ih_q s α β hs
      let yf : Nat → Rat := fun v =>
        α * (if v == 0 then s else if sd' v == VSide.A then 1 else 0) +
        β * (if v == 1 then s else if sd' v == VSide.B then 1 else 0)
      have hq_unfold : quadForm ((u, vid) :: (x, vid) :: (y, vid) :: (subdivideFaces (vid + 1) rest).2.2) yf =
          2 * yf u * yf vid + (2 * yf x * yf vid + (2 * yf y * yf vid + quadForm (subdivideFaces (vid + 1) rest).2.2 yf)) := rfl
      change 2 * α * α * s * ((count0Only ((u, x, y) :: rest) : Nat) : Rat) +
          2 * β * β * s * ((count1Only ((u, x, y) :: rest) : Nat) : Rat) ≤
        quadForm ((u, vid) :: (x, vid) :: (y, vid) :: (subdivideFaces (vid + 1) rest).2.2) yf
      rw [hq_unfold, count0Only_cons, count1Only_cons]
      have hvid0 : (vid == 0) = false := beq_false_of_ne (by omega)
      have hvid1 : (vid == 1) = false := beq_false_of_ne (by omega)
      -- Helper: on any clean corner a ∈ {u, x, y} when sd' vid = A, 2 * yf a * yf vid ≥ if a = 0 then 2*α^2*s else 0
      cases h0 : faceHas 0 (u, x, y) <;> cases h1 : faceHas 1 (u, x, y)
      · -- Neither 0 nor 1: sd' vid = Other, so yf vid = 0
        have hsd_o : sd' vid = VSide.Other := by rw [hsd'_vid]; simp [sideOfFace, h0, h1]
        have hyf_vid : yf vid = 0 := by simp [yf, show vid ≠ 0 by omega, show vid ≠ 1 by omega, hsd_o]; grind
        rw [hyf_vid]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        grind
      · -- faceHas 1 = true, faceHas 0 = false: sd' vid = B, yf vid = β
        have hsd_b : sd' vid = VSide.B := by rw [hsd'_vid]; simp [sideOfFace, h0, h1]
        have hyf_vid : yf vid = β := by simp [yf, show vid ≠ 0 by omega, show vid ≠ 1 by omega, hsd_b]; grind
        have hnoA := hnoA_if_B hsd_b
        have hterm : ∀ a, a ≠ 0 → sd' a ≠ VSide.A →
            (if a = 1 then 2 * β * β * s else 0) ≤ 2 * yf a * yf vid := by
          intro a ha0 haA
          rw [hyf_vid]
          have ha0b : (a == 0) = false := beq_false_of_ne ha0
          have haAb : (sd' a == VSide.A) = false := beq_false_of_ne haA
          by_cases ha1 : a = 1
          · subst ha1; simp only [yf, ha0b, haAb, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; grind
          · have ha1b : (a == 1) = false := beq_false_of_ne ha1
            simp only [yf, ha0b, haAb, ha1b, Bool.false_eq_true, ↓reduceIte, ha1]
            cases sd' a <;> simp <;> (have := rat_sq_nonneg β; grind)
        have htu := hterm u hnoA.1 hnoA.2.2.2.1
        have htx := hterm x hnoA.2.1 hnoA.2.2.2.2.1
        have hty := hterm y hnoA.2.2.1 hnoA.2.2.2.2.2.1
        have hsum_ge : 2 * β * β * s ≤ 2 * yf u * yf vid + 2 * yf x * yf vid + 2 * yf y * yf vid := by
          rcases hnoA.2.2.2.2.2.2 with hu1 | hx1 | hy1
          · rw [if_pos hu1] at htu; rw [if_neg (by omega)] at htx hty; grind
          · rw [if_pos hx1] at htx; rw [if_neg (by omega)] at htu hty; grind
          · rw [if_pos hy1] at hty; rw [if_neg (by omega)] at htu htx; grind
        simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   Nat.zero_add, rat_natCast_add]
        grind
      · -- faceHas 0 = true, faceHas 1 = false: sd' vid = A, yf vid = α
        have hsd_a : sd' vid = VSide.A := by rw [hsd'_vid]; simp [sideOfFace, h0, h1]
        have hyf_vid : yf vid = α := by simp [yf, show vid ≠ 0 by omega, show vid ≠ 1 by omega, hsd_a]; grind
        have hnoB := hnoB_if_A hsd_a
        have hterm : ∀ a, a ≠ 1 → sd' a ≠ VSide.B →
            (if a = 0 then 2 * α * α * s else 0) ≤ 2 * yf a * yf vid := by
          intro a ha1 haB
          rw [hyf_vid]
          have ha1b : (a == 1) = false := beq_false_of_ne ha1
          have haBb : (sd' a == VSide.B) = false := beq_false_of_ne haB
          by_cases ha0 : a = 0
          · subst ha0; simp only [yf, ha1b, haBb, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; grind
          · have ha0b : (a == 0) = false := beq_false_of_ne ha0
            simp only [yf, ha0b, ha1b, haBb, Bool.false_eq_true, ↓reduceIte, ha0]
            cases sd' a <;> simp <;> (have := rat_sq_nonneg α; grind)
        have htu := hterm u hnoB.1 hnoB.2.2.2.1
        have htx := hterm x hnoB.2.1 hnoB.2.2.2.2.1
        have hty := hterm y hnoB.2.2.1 hnoB.2.2.2.2.2.1
        have hsum_ge : 2 * α * α * s ≤ 2 * yf u * yf vid + 2 * yf x * yf vid + 2 * yf y * yf vid := by
          rcases hnoB.2.2.2.2.2.2 with hu0 | hx0 | hy0
          · rw [if_pos hu0] at htu; rw [if_neg (by omega)] at htx hty; grind
          · rw [if_pos hx0] at htx; rw [if_neg (by omega)] at htu hty; grind
          · rw [if_pos hy0] at hty; rw [if_neg (by omega)] at htu htx; grind
        simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   Nat.zero_add, rat_natCast_add]
        grind
      · -- Both 0 and 1: sd' vid = Other, so yf vid = 0
        have hsd_o : sd' vid = VSide.Other := by rw [hsd'_vid]; simp [sideOfFace, h0, h1]
        have hyf_vid : yf vid = 0 := by simp [yf, show vid ≠ 0 by omega, show vid ≠ 1 by omega, hsd_o]; grind
        rw [hyf_vid]
        simp only [Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        grind

def xA (m : Nat) (s : Rat) : Nat → Rat :=
  fun v => if v == 0 then s else if sideAt m v == VSide.A then 1 else 0

def xB (m : Nat) (s : Rat) : Nat → Rat :=
  fun v => if v == 1 then s else if sideAt m v == VSide.B then 1 else 0

theorem quadForm_append (es1 es2 : List (Nat × Nat)) (x : Nat → Rat) :
    quadForm (es1 ++ es2) x = quadForm es1 x + quadForm es2 x := by
  simp only [quadForm, List.map_append, List.sum_append]

theorem quadForm_congr (es : List (Nat × Nat)) (x y : Nat → Rat)
    (h : ∀ e ∈ es, x e.1 = y e.1 ∧ x e.2 = y e.2) :
    quadForm es x = quadForm es y := by
  unfold quadForm
  congr 1
  apply List.map_congr_left
  intro e he
  rcases h e he with ⟨h1, h2⟩
  rw [h1, h2]

theorem apollonian_clean_and_quad (m : Nat) :
    (∀ f ∈ (apollonian m).faces, cleanFace (sideAt m) f) ∧
    (∀ (s α β : Rat), 0 ≤ s →
      (α * α + β * β) * (2 * ((2 ^ (m + 1) - m - 2 : Nat) : Rat) * s - s * s) ≤
        quadForm (apollonian m).edges (fun v => α * xA m s v + β * xB m s v)) := by
  induction m with
  | zero =>
    constructor
    · intro f hf
      simp only [apollonian, G0, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;>
        (simp only [cleanFace, sideAt]; constructor <;> intro h <;> rcases h with h | h | h <;> cases h)
    · intro s α β _
      have hq : quadForm (apollonian 0).edges (fun v => α * xA 0 s v + β * xB 0 s v) = 2 * α * β * s * s := by
        simp [apollonian, G0, quadForm, xA, xB, sideAt]
        grind
      rw [hq]
      have hd0 : ((2 ^ (0 + 1) - 0 - 2 : Nat) : Rat) = 0 := rfl
      rw [hd0]
      have hsq : 0 ≤ (α + β) * (α + β) := rat_sq_nonneg (α + β)
      have hss : 0 ≤ s * s := rat_sq_nonneg s
      have hmul : 0 ≤ (α + β) * (α + β) * (s * s) := Rat.mul_nonneg hsq hss
      grind
  | succ m ih =>
    rcases ih with ⟨ih_f, ih_q⟩
    have h4le : 4 ≤ (apollonian m).numVerts := apollonian_numVerts_mono 0 m (Nat.zero_le m)
    have hsm := sideAt_small m
    have hstep := subdivide_clean_and_quad (apollonian m).numVerts h4le (sideAt m) hsm.1 hsm.2.1
      (apollonian m).faces (apollonian_valid m).1 ih_f
    refine ⟨hstep.1, ?_⟩
    intro s α β hs
    have hcongr : quadForm (apollonian m).edges (fun v => α * xA (m + 1) s v + β * xB (m + 1) s v) =
        quadForm (apollonian m).edges (fun v => α * xA m s v + β * xB m s v) := by
      apply quadForm_congr
      intro e he
      rcases (apollonian_valid m).2 e he with ⟨e1, e2⟩
      exact ⟨by simp only [xA, xB, sideAt_frozen m e.1 e1], by simp only [xA, xB, sideAt_frozen m e.2 e2]⟩
    simp only [apollonian, stepGraph, quadForm_append]
    rw [hcongr]
    have hq_old := ih_q s α β hs
    have hq_new := hstep.2.2 s α β hs
    have hfc := apollonian_face_counts m
    rw [hfc.2.1, hfc.2.2] at hq_new
    have hD : (2 ^ (m + 1 + 1) - (m + 1) - 2 : Nat) = (2 ^ (m + 1) - m - 2) + (2 ^ (m + 1) - 1) := by
      have hp : m + 2 ≤ 2 ^ (m + 1) := by
        clear ih_f ih_q h4le hsm hstep hcongr hq_old hq_new hfc
        induction m with
        | zero => omega
        | succ k ihk =>
          have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
      have hp2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hD, rat_natCast_add]
    have hq_new' : 2 * α * α * s * ((2 ^ (m + 1) - 1 : Nat) : Rat) + 2 * β * β * s * ((2 ^ (m + 1) - 1 : Nat) : Rat) ≤
        quadForm (subdivideFaces (apollonian m).numVerts (apollonian m).faces).2.2
          (fun v => α * xA (m + 1) s v + β * xB (m + 1) s v) := hq_new
    grind

theorem innerProd_xA_xB (m : Nat) (s : Rat) :
    innerProd (apollonian m).numVerts (xA m s) (xB m s) = 0 := by
  have hsm := sideAt_small m
  unfold innerProd
  have hzero : ∀ v ∈ List.range (apollonian m).numVerts, xA m s v * xB m s v = 0 := by
    intro v _
    by_cases hv0 : v = 0
    · subst hv0; simp [xA, xB, hsm.1]
    · by_cases hv1 : v = 1
      · subst hv1; simp [xA, xB, hsm.2.1]
      · simp only [xA, xB, beq_false_of_ne hv0, beq_false_of_ne hv1, Bool.false_eq_true, ↓reduceIte]
        cases sideAt m v <;> simp
  rw [List.map_congr_left hzero]
  exact list_sum_map_const_zero _

theorem normSq_xA_xB_lincomb (m : Nat) (s α β : Rat) :
    normSq (apollonian m).numVerts (fun v => α * xA m s v + β * xB m s v) =
      (α * α + β * β) * (s * s + ((2 ^ (m + 1) - m - 2 : Nat) : Rat)) := by
  have h4le : 4 ≤ (apollonian m).numVerts := apollonian_numVerts_mono 0 m (Nat.zero_le m)
  have hsm := sideAt_small m
  have hsc := apollonian_side_counts m
  -- Helper: sum of indicator over List.range n equals (countSide n sd target : Rat)
  have hsum_ind : ∀ (n : Nat) (target : VSide),
      ((List.range n).map (fun v => if sideAt m v == target then (1 : Rat) else 0)).sum =
        ((countSide n (sideAt m) target : Nat) : Rat) := by
    intro n target
    induction n with
    | zero => simp [countSide]
    | succ n ihn =>
      have hcs_succ : countSide (n + 1) (sideAt m) target =
          countSide n (sideAt m) target + (if (sideAt m n == target) then 1 else 0) := by
        simp only [countSide, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
                   List.length_append]
        split <;> simp
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_cons,
          List.sum_nil, ihn, hcs_succ, rat_natCast_add]
      split <;> grind
  -- Expand (α * xA + β * xB)^2 pointwise
  have hpt : ∀ v ∈ List.range (apollonian m).numVerts,
      (α * xA m s v + β * xB m s v) * (α * xA m s v + β * xB m s v) =
      ((if v == 0 then α * α * s * s else 0) + (if v == 1 then β * β * s * s else 0)) +
      (α * α * (if sideAt m v == VSide.A then (1 : Rat) else 0) +
       β * β * (if sideAt m v == VSide.B then (1 : Rat) else 0)) := by
    intro v _
    by_cases hv0 : v = 0
    · subst hv0; simp [xA, xB, hsm.1]; grind
    · by_cases hv1 : v = 1
      · subst hv1; simp [xA, xB, hsm.2.1]; grind
      · simp only [xA, xB, beq_false_of_ne hv0, beq_false_of_ne hv1, Bool.false_eq_true, ↓reduceIte]
        cases sideAt m v <;> simp <;> grind
  -- Sum of point mass at k < n over List.range n
  have hdelta : ∀ (n k : Nat) (c : Rat), k < n →
      ((List.range n).map (fun v => if v == k then c else 0)).sum = c := by
    intro n k c hkn
    induction n with
    | zero => omega
    | succ n ihn =>
      simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
      by_cases hkn' : k = n
      · subst hkn'
        have hz : ∀ v ∈ List.range k, (if v == k then c else 0) = 0 := by
          intro v hv; rw [List.mem_range] at hv
          simp [beq_false_of_ne (by omega : v ≠ k)]
        rw [List.map_congr_left hz, list_sum_map_const_zero]
        simp; grind
      · rw [ihn (by omega), beq_false_of_ne (by omega : n ≠ k)]
        simp; grind
  unfold normSq
  rw [List.map_congr_left hpt, list_sum_map_add, list_sum_map_add, list_sum_map_add,
      list_sum_map_mul_left, list_sum_map_mul_left,
      hdelta _ 0 _ (by omega), hdelta _ 1 _ (by omega),
      hsum_ind _ VSide.A, hsum_ind _ VSide.B, hsc.1, hsc.2]
  grind

theorem apollonian_lower_bound (m : Nat) (hm : 1 ≤ m) :
    let D : Nat := 2 ^ (m + 1) - m - 2
    let s : Rat := ((Nat.sqrt D : Nat) : Rat)
    innerProd (apollonian m).numVerts (xA m s) (xB m s) = 0 ∧
    0 < normSq (apollonian m).numVerts (xA m s) ∧
    0 < normSq (apollonian m).numVerts (xB m s) ∧
    ∀ α β : Rat,
      (s - 1 / 2) * normSq (apollonian m).numVerts (fun v => α * xA m s v + β * xB m s v) ≤
        quadForm (apollonian m).edges (fun v => α * xA m s v + β * xB m s v) := by
  intro D s
  have hD_pos : 1 ≤ D := by
    change 1 ≤ 2 ^ (m + 1) - m - 2
    clear s D
    induction m with
    | zero => omega
    | succ k ihk =>
      by_cases hk : k = 0
      · subst hk; decide
      · have := ihk (by omega)
        have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
  have hs_nn : 0 ≤ s := rat_natCast_le (Nat.zero_le _)
  have hs_sq_le : s * s ≤ (D : Rat) := by
    have h1 : Nat.sqrt D * Nat.sqrt D ≤ D := Nat.sqrt_le D
    have h2 : ((Nat.sqrt D * Nat.sqrt D : Nat) : Rat) ≤ (D : Rat) := rat_natCast_le h1
    rw [rat_natCast_mul] at h2
    exact h2
  have hD_pos_rat : (0 : Rat) < (D : Rat) := by
    have : (1 : Rat) ≤ (D : Rat) := rat_natCast_le hD_pos
    grind
  refine ⟨innerProd_xA_xB m s, ?_, ?_, ?_⟩
  · have h := normSq_xA_xB_lincomb m s 1 0
    have heq : (fun v => (1 : Rat) * xA m s v + 0 * xB m s v) = xA m s := by funext v; grind
    rw [heq] at h; rw [h]
    have := rat_sq_nonneg s; grind
  · have h := normSq_xA_xB_lincomb m s 0 1
    have heq : (fun v => (0 : Rat) * xA m s v + 1 * xB m s v) = xB m s := by funext v; grind
    rw [heq] at h; rw [h]
    have := rat_sq_nonneg s; grind
  · intro α β
    rw [normSq_xA_xB_lincomb m s α β]
    have hq := (apollonian_clean_and_quad m).2 s α β hs_nn
    refine Rat.le_trans ?_ hq
    have hab : 0 ≤ α * α + β * β := by
      have h1 := rat_sq_nonneg α; have h2 := rat_sq_nonneg β; grind
    have hdiff : 0 ≤ ((D : Rat) - s * s) * (s + 1 / 2) :=
      Rat.mul_nonneg (by grind) (by grind)
    have hcoeff : (s - 1 / 2) * (s * s + (D : Rat)) ≤ 2 * (D : Rat) * s - s * s := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hcoeff hab
    grind

/-!
================================================================================
SECTION 6: MAIN ASYMPTOTIC THEOREM — θ₂(G_m) / 2^(m/2) → √2
================================================================================
-/

private theorem pow_two_ge_cube (m : Nat) (hm : 11 ≤ m) :
    (m + 1) * (m + 1) * (m + 1) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 10
    · subst hk; decide
    · have hk11 : 11 ≤ k := by omega
      have ihk := ih hk11
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hstep : (k + 2) * (k + 2) * (k + 2) ≤ 2 * ((k + 1) * (k + 1) * (k + 1)) := by
        have hk3 : 3 ≤ k := by omega
        have hkk : 9 ≤ k * k := by
          have := Nat.mul_le_mul hk3 hk3
          omega
        have hk3_ge : 9 * k ≤ k * k * k := by
          have := Nat.mul_le_mul_right k hkk
          omega
        have hlhs : (k + 2) * (k + 2) * (k + 2) = k * k * k + 6 * (k * k) + 12 * k + 8 := by grind
        have hrhs : 2 * ((k + 1) * (k + 1) * (k + 1)) = 2 * (k * k * k) + 6 * (k * k) + 6 * k + 2 := by grind
        omega
      change (k + 2) * (k + 2) * (k + 2) ≤ 2 * 2 ^ k
      omega

private theorem exists_pow_two_gt_mul_sq (K : Nat) :
    ∃ M : Nat, ∀ m : Nat, M ≤ m → K * (m + 1) * (m + 1) < 2 ^ m := by
  refine ⟨max 11 (K + 1), ?_⟩
  intro m hm
  have hm11 : 11 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  have hKm : K < m + 1 := by
    have : K + 1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    omega
  have hcube := pow_two_ge_cube m hm11
  have hpos : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
  have hlt : K * ((m + 1) * (m + 1)) < (m + 1) * ((m + 1) * (m + 1)) :=
    Nat.mul_lt_mul_of_pos_right hKm hpos
  have hassoc1 : K * (m + 1) * (m + 1) = K * ((m + 1) * (m + 1)) := Nat.mul_assoc K (m + 1) (m + 1)
  have hassoc2 : (m + 1) * (m + 1) * (m + 1) = (m + 1) * ((m + 1) * (m + 1)) :=
    Nat.mul_assoc (m + 1) (m + 1) (m + 1)
  omega

private theorem nat_le_sqrt_of_sq_le (a n : Nat) (h : a * a ≤ n) : a ≤ Nat.sqrt n := by
  by_cases hle : a ≤ Nat.sqrt n
  · exact hle
  · have h1 : Nat.sqrt n + 1 ≤ a := by omega
    have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    have h3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    omega

private theorem nat_lt_of_sq_lt (a b : Nat) (h : a * a < b * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have := Nat.mul_le_mul hge hge
    omega

private theorem rat_pos_ge_inv_den (eps : Rat) (heps : 0 < eps) :
    (1 : Rat) ≤ eps * ((eps.den : Nat) : Rat) := by
  have hnum : (0 : Int) < eps.num := by
    rw [Rat.lt_iff] at heps
    simpa using heps
  have h2 : eps * ((eps.den : Nat) : Rat) = (eps.num : Rat) := by
    rw [Rat.mul_def]
    simp only [Rat.num_natCast, Rat.den_natCast, Nat.mul_one, Rat.normalize, Rat.maybeNormalize]
    have hgcd : (eps.num * (eps.den : Int)).natAbs.gcd eps.den = eps.den := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.gcd_eq_right (Nat.dvd_mul_left eps.den eps.num.natAbs)
    have hden_pos : 0 < eps.den := Nat.pos_of_ne_zero eps.den_nz
    simp only [hgcd]
    split
    · rename_i h1
      simp only [h1, Int.ofNat_one, Int.mul_one]
      rfl
    · simp only [Int.divExact_eq_ediv, Nat.divExact_eq_div, Nat.div_self hden_pos,
                 Int.mul_ediv_cancel _ (Int.ofNat_ne_zero.mpr eps.den_nz)]
      rfl
  rw [h2, Rat.le_iff]
  simp
  omega

/--
Main asymptotic resolution of MathOverflow #516405:
For every rational ε > 0, there exists M such that for all m ≥ M there exist
positive rational bounds L, U with
  (2 - ε) · 2^m < L²   and   U² < (2 + ε) · 2^m
such that:
  (1) Q_{G_m}(x) ≤ U · ‖x‖² for every vector x with x(3) = 0
      (so θ₂(G_m) ≤ U by Cauchy interlacing / Courant–Fischer), and
  (2) there exist orthogonal nonzero vectors u, v with
      L · ‖α u + β v‖² ≤ Q_{G_m}(α u + β v) for all α, β ∈ ℚ
      (so L ≤ θ₂(G_m) by Courant–Fischer).
Consequently, √(2 - ε) < θ₂(G_m) / 2^(m/2) < √(2 + ε) for all m ≥ M,
establishing lim_{m → ∞} θ₂(G_m) / 2^(m/2) = √2.
-/
theorem apollonian_second_eigenvalue_limit (eps : Rat) (heps : 0 < eps) :
    ∃ M : Nat, ∀ m : Nat, M ≤ m →
      ∃ L U : Rat,
        0 < L ∧ 0 < U ∧
        (2 - eps) * ((2 ^ m : Nat) : Rat) < L * L ∧
        U * U < (2 + eps) * ((2 ^ m : Nat) : Rat) ∧
        (∀ x : Nat → Rat, x 3 = 0 →
          quadForm (apollonian m).edges x ≤ U * normSq (apollonian m).numVerts x) ∧
        (∃ u v : Nat → Rat,
          innerProd (apollonian m).numVerts u v = 0 ∧
          0 < normSq (apollonian m).numVerts u ∧
          0 < normSq (apollonian m).numVerts v ∧
          ∀ α β : Rat,
            L * normSq (apollonian m).numVerts (fun w => α * u w + β * v w) ≤
              quadForm (apollonian m).edges (fun w => α * u w + β * v w)) := by
  let q : Nat := eps.den
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero eps.den_nz
  have hq_inv : (1 : Rat) ≤ eps * ((q : Nat) : Rat) := rat_pos_ge_inv_den eps heps
  let K : Nat := 200000 * (q * q) + 1000
  rcases exists_pow_two_gt_mul_sq K with ⟨M0, hM0⟩
  refine ⟨max 4 M0, ?_⟩
  intro m hm
  have hm4 : 4 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  have hmM0 : M0 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
  have hKm : K * ((m + 1) * (m + 1)) < 2 ^ m := by
    have := hM0 m hmM0
    rwa [Nat.mul_assoc] at this
  let D : Nat := 2 ^ (m + 1) - m - 2
  let sNat : Nat := Nat.sqrt D
  let s : Rat := (sNat : Rat)
  let L : Rat := s - 1 / 2
  let tNat : Nat := Nat.sqrt (2 ^ (m + 1))
  let rNat : Nat := tNat + 1
  let lam : Rat := (rNat : Rat)
  let U : Rat := lam + 16 * (m : Rat) + 68
  have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2m_ge : 16 ≤ 2 ^ m := by
    have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm4
    omega
  have hD_ge : 2 ^ m ≤ D := by
    change 2 ^ m ≤ 2 ^ (m + 1) - m - 2
    have hK1 : 1 ≤ K := by omega
    have h1 : (m + 1) * (m + 1) ≤ K * ((m + 1) * (m + 1)) := by
      have := Nat.mul_le_mul_right ((m + 1) * (m + 1)) hK1
      simpa using this
    have h2 : m + 2 ≤ (m + 1) * (m + 1) := by
      have := Nat.mul_le_mul_left (m + 1) (by omega : 2 ≤ m + 1)
      omega
    omega
  have hs_ge4 : 4 ≤ sNat := nat_le_sqrt_of_sq_le 4 D (by omega)
  have hL_pos : 0 < L := by
    have h4 : (4 : Rat) ≤ s := rat_natCast_le hs_ge4
    grind
  have hU_pos : 0 < U := by
    have hr1 : (1 : Rat) ≤ lam := rat_natCast_le (by omega : 1 ≤ rNat)
    have hm0 : (0 : Rat) ≤ (m : Rat) := rat_natCast_le (Nat.zero_le m)
    grind
  have hlam_pos : 0 < lam := by
    have hr1 : (1 : Rat) ≤ lam := rat_natCast_le (by omega : 1 ≤ rNat)
    grind
  have hlam_sq : ((2 ^ (m + 1) : Nat) : Rat) ≤ lam * lam := by
    have h1 : 2 ^ (m + 1) < rNat * rNat := Nat.lt_succ_sqrt (2 ^ (m + 1))
    have h2 : ((2 ^ (m + 1) : Nat) : Rat) ≤ ((rNat * rNat : Nat) : Rat) := rat_natCast_le (by omega)
    rw [rat_natCast_mul] at h2
    exact h2
  have h16m_le_lam : 16 * (m : Rat) ≤ lam := by
    have h16sq : (16 * m) * (16 * m) ≤ 2 ^ (m + 1) := by
      have hK256 : 256 ≤ K := by omega
      have h1 : 256 * ((m + 1) * (m + 1)) ≤ K * ((m + 1) * (m + 1)) :=
        Nat.mul_le_mul_right ((m + 1) * (m + 1)) hK256
      have h2 : (16 * m) * (16 * m) ≤ 256 * ((m + 1) * (m + 1)) := by
        have : m * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
        have h3 : (16 * m) * (16 * m) = 256 * (m * m) := by grind
        omega
      omega
    have h16le : 16 * m ≤ tNat := nat_le_sqrt_of_sq_le (16 * m) (2 ^ (m + 1)) h16sq
    have h16le_r : 16 * m ≤ rNat := by omega
    have hrat := rat_natCast_le h16le_r
    rw [rat_natCast_mul] at hrat
    exact hrat
  -- Helper: from q * A < 2^m in Nat, deduce (A : Rat) < eps * (2^m : Rat)
  have hq_to_eps : ∀ A : Nat, q * A < 2 ^ m → (A : Rat) < eps * ((2 ^ m : Nat) : Rat) := by
    intro A hA
    have hq_pos_r : (0 : Rat) < ((q : Nat) : Rat) := by
      have : (1 : Rat) ≤ ((q : Nat) : Rat) := rat_natCast_le hq_pos
      grind
    have hA_rat : ((q : Nat) : Rat) * (A : Rat) < ((2 ^ m : Nat) : Rat) := by
      have hle : q * A + 1 ≤ 2 ^ m := by omega
      have hrat := rat_natCast_le hle
      rw [rat_natCast_add, rat_natCast_mul] at hrat
      grind
    have hmul_eps : ((2 ^ m : Nat) : Rat) ≤ ((q : Nat) : Rat) * (eps * ((2 ^ m : Nat) : Rat)) := by
      have h1 : (1 : Rat) * ((2 ^ m : Nat) : Rat) ≤ (eps * ((q : Nat) : Rat)) * ((2 ^ m : Nat) : Rat) :=
        Rat.mul_le_mul_of_nonneg_right hq_inv (rat_natCast_le (Nat.zero_le _))
      grind
    have hprod_lt : ((q : Nat) : Rat) * (A : Rat) < ((q : Nat) : Rat) * (eps * ((2 ^ m : Nat) : Rat)) := by
      grind
    by_cases hlt : (A : Rat) < eps * ((2 ^ m : Nat) : Rat)
    · exact hlt
    · have hge : eps * ((2 ^ m : Nat) : Rat) ≤ (A : Rat) := by grind
      have := Rat.mul_le_mul_of_nonneg_left hge (by grind : (0 : Rat) ≤ ((q : Nat) : Rat))
      grind
  -- Lower bound inequality: (2 - eps) * 2^m < L * L
  have hL_sq : (2 - eps) * ((2 ^ m : Nat) : Rat) < L * L := by
    have hpart1 : 2 * q * (m + 2) < 2 ^ m := by
      have h1 : 2 * q ≤ K := by
        have hqq : q ≤ q * q := Nat.le_mul_self q
        omega
      have hm2 : m + 2 ≤ (m + 1) * (m + 1) := by
        have := Nat.mul_le_mul_left (m + 1) (by omega : 2 ≤ m + 1)
        omega
      have h2 : (2 * q) * (m + 2) ≤ K * ((m + 1) * (m + 1)) := Nat.mul_le_mul h1 hm2
      omega
    have hpart2 : 6 * q * sNat < 2 ^ m := by
      have hs_sq_le : sNat * sNat ≤ 2 * 2 ^ m := by
        have h1 : sNat * sNat ≤ D := Nat.sqrt_le D
        omega
      have h72 : 72 * (q * q) < 2 ^ m := by
        have h1 : 72 * (q * q) ≤ K := by omega
        have h2 : K ≤ K * ((m + 1) * (m + 1)) := by
          have h1m : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
          have := Nat.mul_le_mul_left K h1m
          simpa using this
        omega
      have hsq_lt : (6 * q * sNat) * (6 * q * sNat) < (2 ^ m) * (2 ^ m) := by
        have heq : (6 * q * sNat) * (6 * q * sNat) = (36 * (q * q)) * (sNat * sNat) := by grind
        rw [heq]
        have h1 : (36 * (q * q)) * (sNat * sNat) ≤ (36 * (q * q)) * (2 * 2 ^ m) :=
          Nat.mul_le_mul_left _ hs_sq_le
        have h2 : (36 * (q * q)) * (2 * 2 ^ m) = (72 * (q * q)) * (2 ^ m) := by grind
        have h3 : (72 * (q * q)) * (2 ^ m) < (2 ^ m) * (2 ^ m) :=
          Nat.mul_lt_mul_of_pos_right h72 (by omega)
        omega
      exact nat_lt_of_sq_lt _ _ hsq_lt
    have hq_sum : q * (m + 2 + 3 * sNat) < 2 ^ m := by
      have : 2 * (q * (m + 2 + 3 * sNat)) = 2 * q * (m + 2) + 6 * q * sNat := by grind
      omega
    have herr_lt : ((m + 2 + 3 * sNat : Nat) : Rat) < eps * ((2 ^ m : Nat) : Rat) :=
      hq_to_eps (m + 2 + 3 * sNat) hq_sum
    have hD_add : D + (m + 2) = 2 * 2 ^ m := by
      change (2 ^ (m + 1) - m - 2) + (m + 2) = 2 * 2 ^ m
      omega
    have hs_upper : D ≤ sNat * sNat + 2 * sNat := by
      have h1 : D < (sNat + 1) * (sNat + 1) := Nat.lt_succ_sqrt D
      have h2 : (sNat + 1) * (sNat + 1) = sNat * sNat + 2 * sNat + 1 := by grind
      omega
    have h2m_le : 2 * 2 ^ m ≤ sNat * sNat + (m + 2 + 2 * sNat) := by omega
    have h2m_le_rat : 2 * ((2 ^ m : Nat) : Rat) ≤ s * s + ((m + 2 + 2 * sNat : Nat) : Rat) := by
      have h1 := rat_natCast_le h2m_le
      rw [rat_natCast_mul, rat_natCast_add, rat_natCast_mul] at h1
      exact h1
    have hcast_diff : ((m + 2 + 3 * sNat : Nat) : Rat) = ((m + 2 + 2 * sNat : Nat) : Rat) + s := by
      have : m + 2 + 3 * sNat = (m + 2 + 2 * sNat) + sNat := by omega
      rw [this, rat_natCast_add]
    grind
  -- Upper bound inequality: U * U < (2 + eps) * 2^m
  have hU_sq : U * U < (2 + eps) * ((2 ^ m : Nat) : Rat) := by
    let E : Nat := 16 * m + 69
    have hU_eq : U = (tNat : Rat) + (E : Rat) := by
      have h1 : U = ((tNat + 1 : Nat) : Rat) + 16 * (m : Rat) + 68 := rfl
      have h2 : E = 16 * m + 69 := rfl
      rw [h1, h2, rat_natCast_add, rat_natCast_add, rat_natCast_mul]
      grind
    have hE_le : E ≤ 69 * (m + 1) := by omega
    have hE_sq_le : E * E ≤ 4761 * ((m + 1) * (m + 1)) := by
      have h1 := Nat.mul_le_mul hE_le hE_le
      have h2 : (69 * (m + 1)) * (69 * (m + 1)) = 4761 * ((m + 1) * (m + 1)) := by grind
      omega
    have hpart1 : 2 * q * (E * E) < 2 ^ m := by
      have h1 : 2 * q * 4761 ≤ K := by
        have hqq : q ≤ q * q := Nat.le_mul_self q
        omega
      have h2 : (2 * q) * (E * E) ≤ (2 * q * 4761) * ((m + 1) * (m + 1)) := by
        have := Nat.mul_le_mul_left (2 * q) hE_sq_le
        have heq : (2 * q) * (4761 * ((m + 1) * (m + 1))) = (2 * q * 4761) * ((m + 1) * (m + 1)) := by grind
        omega
      have h3 : (2 * q * 4761) * ((m + 1) * (m + 1)) ≤ K * ((m + 1) * (m + 1)) :=
        Nat.mul_le_mul_right _ h1
      omega
    have hpart2 : 4 * q * E * tNat < 2 ^ m := by
      have ht_sq_le : tNat * tNat ≤ 2 * 2 ^ m := by
        have h1 : tNat * tNat ≤ 2 ^ (m + 1) := Nat.sqrt_le (2 ^ (m + 1))
        omega
      have h32 : 32 * (q * q) * (E * E) < 2 ^ m := by
        have h1 : 32 * (q * q) * 4761 ≤ K := by omega
        have h2 : (32 * (q * q)) * (E * E) ≤ (32 * (q * q) * 4761) * ((m + 1) * (m + 1)) := by
          have := Nat.mul_le_mul_left (32 * (q * q)) hE_sq_le
          have heq : (32 * (q * q)) * (4761 * ((m + 1) * (m + 1))) =
              (32 * (q * q) * 4761) * ((m + 1) * (m + 1)) := by grind
          omega
        have h3 : (32 * (q * q) * 4761) * ((m + 1) * (m + 1)) ≤ K * ((m + 1) * (m + 1)) :=
          Nat.mul_le_mul_right _ h1
        omega
      have hsq_lt : (4 * q * E * tNat) * (4 * q * E * tNat) < (2 ^ m) * (2 ^ m) := by
        have heq : (4 * q * E * tNat) * (4 * q * E * tNat) = (16 * (q * q) * (E * E)) * (tNat * tNat) := by grind
        rw [heq]
        have h1 : (16 * (q * q) * (E * E)) * (tNat * tNat) ≤ (16 * (q * q) * (E * E)) * (2 * 2 ^ m) :=
          Nat.mul_le_mul_left _ ht_sq_le
        have h2 : (16 * (q * q) * (E * E)) * (2 * 2 ^ m) = (32 * (q * q) * (E * E)) * (2 ^ m) := by grind
        have h3 : (32 * (q * q) * (E * E)) * (2 ^ m) < (2 ^ m) * (2 ^ m) :=
          Nat.mul_lt_mul_of_pos_right h32 (by omega)
        omega
      exact nat_lt_of_sq_lt _ _ hsq_lt
    have hq_sum : q * (2 * E * tNat + E * E) < 2 ^ m := by
      have : 2 * (q * (2 * E * tNat + E * E)) = 4 * q * E * tNat + 2 * q * (E * E) := by grind
      omega
    have herr_lt : ((2 * E * tNat + E * E : Nat) : Rat) < eps * ((2 ^ m : Nat) : Rat) :=
      hq_to_eps (2 * E * tNat + E * E) hq_sum
    have ht_sq_rat : (tNat : Rat) * (tNat : Rat) ≤ 2 * ((2 ^ m : Nat) : Rat) := by
      have h1 : tNat * tNat ≤ 2 * 2 ^ m := by
        have hsq : tNat * tNat ≤ 2 ^ (m + 1) := Nat.sqrt_le (2 ^ (m + 1))
        omega
      have h2 := rat_natCast_le h1
      rw [rat_natCast_mul, rat_natCast_mul] at h2
      exact h2
    have hcast : ((2 * E * tNat + E * E : Nat) : Rat) = 2 * (E : Rat) * (tNat : Rat) + (E : Rat) * (E : Rat) := by
      rw [rat_natCast_add, rat_natCast_mul, rat_natCast_mul, rat_natCast_mul]
      grind
    rw [hU_eq]
    grind
  refine ⟨L, U, hL_pos, hU_pos, hL_sq, hU_sq, ?_, ?_⟩
  · intro x hx3
    exact apollonian_upper_bound m lam hlam_pos hlam_sq h16m_le_lam x hx3
  · rcases apollonian_lower_bound m (by omega : 1 ≤ m) with ⟨horth, hnxA, hnxB, hquad⟩
    exact ⟨xA m s, xB m s, horth, hnxA, hnxB, hquad⟩

end ApollonianEigenvalue

#print axioms ApollonianEigenvalue.apollonian_upper_bound
#print axioms ApollonianEigenvalue.apollonian_lower_bound
#print axioms ApollonianEigenvalue.apollonian_second_eigenvalue_limit
