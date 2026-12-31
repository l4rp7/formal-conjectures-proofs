/-
  MathOverflow #93972 (Andrew D. King, 2012):
  Universal Minority-Degree Obstruction & Exact Disproofs of:
    1. King's Stronger Sub-Question (block size 8, |S_i| <= 9, threshold <= 2)
       via G_1 = K_16 \ (K_7 ⊔ K_{3,3,3}) (16 sets, 9 matchings of size 8),
    2. Parametric Family P(k) at k = 1 (block size 2, |S_i| <= 3, threshold <= 0)
       via K_4 (4 sets, 3 matchings of size 2),
    3. Parametric Family P(k) at k = 2 (block size 4, |S_i| <= 5, threshold <= 1)
       via G_2 = K_8 \ (K_3 ⊔ C_5) (8 sets, 5 matchings of size 4).

  Note: The main MO #93972 question (k = 4, threshold <= 3) remains OPEN;
  the double-counting cut obstruction crosses from UNSAT to non-obstructing
  between k = 2 and k = 3.

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Toolchain: Pure Lean 4 v4.33.1 (zero Mathlib, zero external dependencies,
             zero sorry, zero native_decide, standard axioms only).
  References:
    - Andrew D. King, MathOverflow #93972 (Apr 13, 2012),
      https://mathoverflow.net/questions/93972/a-maximum-discrepancy-hypergraph-2-colouring-problem
    - Nathann Cohen, multigraph-matching dualization (MO #93972 comments, Apr 2012)
    - Left to Solve tracker: https://lefttosolve.com/p/mo-93972
-/

namespace MO93972

/-! ## Section 1: Pure Lean 4 Finite Counting & Summation Infrastructure -/

def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

theorem list_countP_add_not {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

theorem countFin_add_not {n : Nat} (p : Fin n → Bool) :
    countFin p + countFin (fun i => !p i) = n := by
  unfold countFin
  have h := list_countP_add_not (List.finRange n) p
  rw [List.length_finRange] at h
  exact h

theorem list_countP_eq_sum_ite {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

theorem countFin_eq_sumFin {n : Nat} (p : Fin n → Bool) :
    countFin p = sumFin (fun i => if p i then 1 else 0) :=
  list_countP_eq_sum_ite (List.finRange n) p

theorem list_sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g :=
  list_sum_add (List.finRange n) f g

theorem list_sum_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [ih, Nat.succ_mul]
    omega

theorem sumFin_const {n : Nat} (c : Nat) :
    sumFin (fun _ : Fin n => c) = n * c := by
  unfold sumFin
  rw [list_sum_const, List.length_finRange]

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => 0) = 0 := by
  rw [sumFin_const, Nat.mul_zero]

theorem list_sum_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : f a ≤ g a := h a (List.mem_cons_self ..)
    have ht : (t.map f).sum ≤ (t.map g).sum :=
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumFin_le {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g :=
  list_sum_le (List.finRange n) f g (fun i _ => h i)

theorem sumFin_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have h1 := sumFin_le f g (fun i => Nat.le_of_eq (h i))
  have h2 := sumFin_le g f (fun i => Nat.le_of_eq (h i).symm)
  omega

theorem list_sum_comm {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    have h0 : (lb.map (fun _ => 0)).sum = lb.length * 0 := list_sum_const lb 0
    simpa using h0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    rw [← list_sum_add lb (fun b => f a b) (fun b => (t.map (fun x => f x b)).sum)]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) :=
  list_sum_comm (List.finRange m) (List.finRange n) f

theorem sumFin_comm4 {a b c d : Nat} (f : Fin a → Fin b → Fin c → Fin d → Nat) :
    sumFin (fun i => sumFin (fun j => sumFin (fun k => sumFin (fun l => f i j k l)))) =
    sumFin (fun k => sumFin (fun l => sumFin (fun i => sumFin (fun j => f i j k l)))) := by
  calc
    sumFin (fun i => sumFin (fun j => sumFin (fun k => sumFin (fun l => f i j k l))))
      = sumFin (fun i => sumFin (fun k => sumFin (fun j => sumFin (fun l => f i j k l)))) := by
          apply sumFin_congr; intro i; exact sumFin_comm _
    _ = sumFin (fun k => sumFin (fun i => sumFin (fun j => sumFin (fun l => f i j k l)))) :=
          sumFin_comm _
    _ = sumFin (fun k => sumFin (fun i => sumFin (fun l => sumFin (fun j => f i j k l)))) := by
          apply sumFin_congr; intro k; apply sumFin_congr; intro i; exact sumFin_comm _
    _ = sumFin (fun k => sumFin (fun l => sumFin (fun i => sumFin (fun j => f i j k l)))) := by
          apply sumFin_congr; intro k; exact sumFin_comm _

theorem list_sum_const_filter {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    (l.map (fun x => if p x then c else 0)).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp, ih, Nat.succ_mul] <;> omega

theorem sumFin_const_filter {n : Nat} (p : Fin n → Bool) (c : Nat) :
    sumFin (fun i => if p i then c else 0) = countFin p * c :=
  list_sum_const_filter (List.finRange n) p c

theorem sumFin_single_left {m : Nat} (a : Fin m) (f : Fin m → Nat) :
    sumFin (fun i : Fin m => if a == i then f i else 0) = f a := by
  have hmem : a ∈ List.finRange m := List.mem_finRange a
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  unfold sumFin
  generalize List.finRange m = ls at hmem hnd
  induction ls with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have hnd' := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      have hzero : (ys.map (fun i => if a == i then f i else 0)).sum = 0 := by
        have hz : (ys.map (fun i => if a == i then f i else 0)).sum ≤ (ys.map (fun _ => 0)).sum := by
          apply list_sum_le
          intro z hz
          have hne' : (a == z) = false := beq_false_of_ne (fun h => hnd'.1 (h ▸ hz))
          simp [hne']
        rw [list_sum_const] at hz
        omega
      rw [hzero]
      simp
    | inr htail =>
      have hne' : (a == y) = false := beq_false_of_ne (fun h => hnd'.1 (h ▸ htail))
      rw [hne']
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      exact ih htail hnd'.2

theorem sumFin_single_right {m : Nat} (a : Fin m) (f : Fin m → Nat) :
    sumFin (fun i : Fin m => if i == a then f i else 0) = f a := by
  have hcongr : sumFin (fun i : Fin m => if i == a then f i else 0) =
      sumFin (fun i : Fin m => if a == i then f i else 0) := by
    apply sumFin_congr; intro i
    by_cases h : i = a
    · subst h; simp
    · have h1 : (i == a) = false := beq_false_of_ne h
      have h2 : (a == i) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2]
  rw [hcongr, sumFin_single_left]

theorem sumFin_pair_eq {r : Nat} (u v : Fin r) (hne : u ≠ v) (f : Fin r → Nat) :
    sumFin (fun i : Fin r => if (u == i || v == i) then f i else 0) = f u + f v := by
  have hsplit : sumFin (fun i : Fin r => if (u == i || v == i) then f i else 0) =
      sumFin (fun i : Fin r => (if u == i then f i else 0) + (if v == i then f i else 0)) := by
    apply sumFin_congr; intro i
    by_cases hu : u = i
    · have hv : v ≠ i := fun h => hne (hu.trans h.symm)
      have hv' : (v == i) = false := beq_false_of_ne hv
      simp [hu, hv']
    · have hu' : (u == i) = false := beq_false_of_ne hu
      by_cases hv : v = i
      · simp [hu', hv]
      · have hv' : (v == i) = false := beq_false_of_ne hv
        simp [hu', hv']
  rw [hsplit, sumFin_add, sumFin_single_left, sumFin_single_left]

theorem sumFin_eq_zero_of_all_zero {n : Nat} (f : Fin n → Nat) (h : ∀ i, f i = 0) :
    sumFin f = 0 := by
  rw [sumFin_congr f (fun _ => 0) h, sumFin_zero]

/-! ## Section 2: Verbatim Statement of MathOverflow #93972 & Parametric Family -/

/-- A valid hypergraph family for parameter `k` (block size `2*k`, set size `≤ 2*k+1`):
    - `V = Fin l × Fin (2*k)` is partitioned into `l` blocks of size `2*k`,
    - `S_0, ..., S_{r-1}` each have size `≤ 2*k+1`,
    - each `S_i` intersects each block `j` in at most 1 element,
    - each vertex `(j, idx)` lies in at most 2 sets `S_i`. -/
def validFamily (k l r : Nat) (S : Fin r → Fin l → Fin (2 * k) → Bool) : Prop :=
  (∀ i : Fin r, sumFin (fun j : Fin l => countFin (S i j)) ≤ 2 * k + 1) ∧
  (∀ (i : Fin r) (j : Fin l), countFin (S i j) ≤ 1) ∧
  (∀ (j : Fin l) (idx : Fin (2 * k)), countFin (fun i : Fin r => S i j idx) ≤ 2)

/-- A valid balanced 2-coloring for parameter `k` and minority threshold `t`:
    - each block `j` has exactly `k` vertices in `A` (`true`) and `k` in `B` (`false`),
    - every set `S_i` has at most `t` vertices in `A` OR at most `t` vertices in `B`. -/
def validColoring (k t l r : Nat) (S : Fin r → Fin l → Fin (2 * k) → Bool)
    (c : Fin l → Fin (2 * k) → Bool) : Prop :=
  (∀ j : Fin l, countFin (c j) = k) ∧
  (∀ i : Fin r,
    sumFin (fun j : Fin l => countFin (fun idx => S i j idx && c j idx)) ≤ t ∨
    sumFin (fun j : Fin l => countFin (fun idx => S i j idx && !c j idx)) ≤ t)

/-- Main MathOverflow #93972 question (Andrew D. King, 2012): k = 4, t = 3 (REMAINS OPEN). -/
def MO93972_Main : Prop :=
  ∀ (l r : Nat) (S : Fin r → Fin l → Fin 8 → Bool),
    validFamily 4 l r S → ∃ c, validColoring 4 3 l r S c

/-- King's stronger sub-question in MO #93972: k = 4, t = 2 ("at most two in A or at most two in B"). -/
def MO93972_Stronger : Prop :=
  ∀ (l r : Nat) (S : Fin r → Fin l → Fin 8 → Bool),
    validFamily 4 l r S → ∃ c, validColoring 4 2 l r S c

/-- Parametric family P(k) from MO #93972 comments: block size 2*k, |S_i| <= 2*k+1, threshold <= k-1. -/
def MO93972_Parametric (k : Nat) : Prop :=
  ∀ (l r : Nat) (S : Fin r → Fin l → Fin (2 * k) → Bool),
    validFamily k l r S → ∃ c, validColoring k (k - 1) l r S c

/-! ## Section 3: Multigraph-Matching Realization & Universal Obstruction Theorem -/

/-- Dual hypergraph induced by `l` matchings `M : Fin l → Fin (2*k) → Fin r × Fin r`:
    vertex `(j, idx)` belongs to `S_i` iff `i` is an endpoint of edge `M j idx`. -/
def familyOfMatchings {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r) :
    Fin r → Fin l → Fin (2 * k) → Bool :=
  fun i j idx => (M j idx).1 == i || (M j idx).2 == i

/-- Number of edges in `M` crossing the vertex bipartition `R : Fin r → Bool`. -/
def cutEdges {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r) (R : Fin r → Bool) : Nat :=
  sumFin (fun j : Fin l =>
    sumFin (fun idx : Fin (2 * k) =>
      if R (M j idx).1 != R (M j idx).2 then 1 else 0))

/-- Number of edges in `M` with both endpoints in `R` (when `side = true`) or `B` (`side = false`). -/
def internalEdges {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r)
    (R : Fin r → Bool) (side : Bool) : Nat :=
  sumFin (fun j : Fin l =>
    sumFin (fun idx : Fin (2 * k) =>
      if R (M j idx).1 == side && R (M j idx).2 == side then 1 else 0))

/-- Degree of vertex `i` in color `col` (`true` = A/Red, `false` = B/Blue). -/
def colDeg {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r)
    (c : Fin l → Fin (2 * k) → Bool) (col : Bool) (i : Fin r) : Nat :=
  sumFin (fun j : Fin l =>
    countFin (fun idx => familyOfMatchings M i j idx && (c j idx == col)))

/-- Total degree of vertex `i` across all matchings. -/
def totDeg {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r) (i : Fin r) : Nat :=
  sumFin (fun j : Fin l => countFin (familyOfMatchings M i j))

/-- A matching family `M` represents a simple graph if every edge has distinct endpoints
    and no unordered pair `{u, v}` appears twice across all `(j, idx)`. -/
def isSimpleMatchings {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r) : Prop :=
  (∀ j idx, (M j idx).1 ≠ (M j idx).2) ∧
  (∀ j₁ idx₁ j₂ idx₂,
    ((M j₁ idx₁).1 = (M j₂ idx₂).1 ∧ (M j₁ idx₁).2 = (M j₂ idx₂).2) ∨
    ((M j₁ idx₁).1 = (M j₂ idx₂).2 ∧ (M j₁ idx₁).2 = (M j₂ idx₂).1) →
    j₁ = j₂ ∧ idx₁ = idx₂)

theorem colDeg_add {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r)
    (c : Fin l → Fin (2 * k) → Bool) (i : Fin r) :
    colDeg M c true i + colDeg M c false i = totDeg M i := by
  unfold colDeg totDeg
  rw [← sumFin_add]
  apply sumFin_congr
  intro j
  rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
  apply sumFin_congr
  intro idx
  cases familyOfMatchings M i j idx <;> cases c j idx <;> rfl

theorem sum_colDeg_true {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r)
    (h_ne : ∀ j idx, (M j idx).1 ≠ (M j idx).2)
    (c : Fin l → Fin (2 * k) → Bool)
    (h_bal : ∀ j : Fin l, countFin (c j) = k) :
    sumFin (colDeg M c true) = 2 * k * l := by
  unfold colDeg
  rw [sumFin_comm]
  have hinner : ∀ j : Fin l,
      sumFin (fun i : Fin r => countFin (fun idx => familyOfMatchings M i j idx && (c j idx == true))) =
      2 * k := by
    intro j
    have h1 : sumFin (fun i : Fin r => countFin (fun idx => familyOfMatchings M i j idx && (c j idx == true))) =
        sumFin (fun i : Fin r => sumFin (fun idx : Fin (2 * k) =>
          if familyOfMatchings M i j idx && c j idx then 1 else 0)) := by
      apply sumFin_congr; intro i
      rw [countFin_eq_sumFin]; apply sumFin_congr; intro idx
      cases h1 : familyOfMatchings M i j idx <;> cases h2 : c j idx <;> rfl
    rw [h1, sumFin_comm]
    have h2 : sumFin (fun idx : Fin (2 * k) =>
        sumFin (fun i : Fin r => if familyOfMatchings M i j idx && c j idx then 1 else 0)) =
        sumFin (fun idx : Fin (2 * k) => if c j idx then 2 else 0) := by
      apply sumFin_congr; intro idx
      cases hc : c j idx
      · simp [sumFin_zero]
      · have hpair := sumFin_pair_eq (M j idx).1 (M j idx).2 (h_ne j idx) (fun _ => 1)
        have hrew : sumFin (fun i : Fin r => if familyOfMatchings M i j idx && true then 1 else 0) =
            sumFin (fun i : Fin r => if ((M j idx).1 == i || (M j idx).2 == i) then 1 else 0) := by
          apply sumFin_congr; intro i; simp [familyOfMatchings]
        rw [hrew, hpair]; rfl
    rw [h2, sumFin_const_filter, h_bal j]
    omega
  rw [sumFin_congr _ _ hinner, sumFin_const, Nat.mul_comm]

theorem sum_colDeg_false {k l r : Nat} (M : Fin l → Fin (2 * k) → Fin r × Fin r)
    (h_ne : ∀ j idx, (M j idx).1 ≠ (M j idx).2)
    (c : Fin l → Fin (2 * k) → Bool)
    (h_bal : ∀ j : Fin l, countFin (c j) = k) :
    sumFin (colDeg M c false) = 2 * k * l := by
  have h_bal_not : ∀ j : Fin l, countFin (fun idx => !c j idx) = k := by
    intro j
    have h := countFin_add_not (c j)
    rw [h_bal j] at h
    omega
  have h := sum_colDeg_true M h_ne (fun j idx => !c j idx) h_bal_not
  have heq : sumFin (colDeg M c false) = sumFin (colDeg M (fun j idx => !c j idx) true) := by
    apply sumFin_congr; intro i
    unfold colDeg
    apply sumFin_congr; intro j
    rw [countFin_eq_sumFin, countFin_eq_sumFin]
    apply sumFin_congr; intro idx
    dsimp only
    have hbool : ∀ a b : Bool, (if (a && b == false) = true then 1 else 0) =
        (if (a && (!b) == true) = true then 1 else 0) := by
      intro a b; cases a <;> cases b <;> rfl
    exact hbool (familyOfMatchings M i j idx) (c j idx)
  rw [heq, h]

/-- In any simple matching family, `2 * internalEdges M R side ≤ |side| * (|side| - 1)`. -/
theorem two_mul_internalEdges_le {k l r : Nat}
    (M : Fin l → Fin (2 * k) → Fin r × Fin r)
    (h_simp : isSimpleMatchings M)
    (R : Fin r → Bool) (side : Bool) :
    2 * internalEdges M R side ≤
      countFin (fun i => R i == side) * (countFin (fun i => R i == side) - 1) := by
  let hasEdge : Fin r → Fin r → Bool := fun u v =>
    (List.finRange l).any (fun j =>
      (List.finRange (2 * k)).any (fun idx =>
        ((M j idx).1 == u && (M j idx).2 == v) ||
        ((M j idx).1 == v && (M j idx).2 == u)))
  have h_eq : 2 * internalEdges M R side =
      sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
        if (R u == side && R v == side && hasEdge u v) then 1 else 0)) := by
    have h_inner : ∀ u v : Fin r,
        (if (R u == side && R v == side && hasEdge u v) then 1 else 0) =
        sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
          if (R (M j idx).1 == side && R (M j idx).2 == side) &&
             (((M j idx).1 == u && (M j idx).2 == v) ||
              ((M j idx).1 == v && (M j idx).2 == u)) then 1 else 0)) := by
      intro u v
      by_cases hcond : R u == side && R v == side && hasEdge u v
      · simp only [hcond, ite_true]
        have hRu : R u = side := by cases h1 : R u <;> cases h2 : side <;> simp_all
        have hRv : R v = side := by cases h1 : R v <;> cases h2 : side <;> simp_all
        have hhe : hasEdge u v = true := by cases h1 : hasEdge u v <;> simp_all
        simp only [hasEdge, List.any_eq_true] at hhe
        rcases hhe with ⟨j0, _, idx0, _, hhit⟩
        have hmatch0 : ((M j0 idx0).1 = u ∧ (M j0 idx0).2 = v) ∨
                       ((M j0 idx0).1 = v ∧ (M j0 idx0).2 = u) := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hhit
          exact hhit
        have huniq : ∀ j idx,
            (if (R (M j idx).1 == side && R (M j idx).2 == side) &&
                (((M j idx).1 == u && (M j idx).2 == v) ||
                 ((M j idx).1 == v && (M j idx).2 == u)) then 1 else 0) =
            (if j == j0 && idx == idx0 then 1 else 0) := by
          intro j idx
          by_cases hje : j = j0 ∧ idx = idx0
          · rcases hje with ⟨rfl, rfl⟩
            rcases hmatch0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hRu, hRv]
          · have hnot : ¬(((M j idx).1 = u ∧ (M j idx).2 = v) ∨
                          ((M j idx).1 = v ∧ (M j idx).2 = u)) := by
              intro hcur
              have hsame : ((M j idx).1 = (M j0 idx0).1 ∧ (M j idx).2 = (M j0 idx0).2) ∨
                           ((M j idx).1 = (M j0 idx0).2 ∧ (M j idx).2 = (M j0 idx0).1) := by
                rcases hcur with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hmatch0 with ⟨b1, b2⟩ | ⟨b1, b2⟩
                · left; exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
                · right; exact ⟨a1.trans b2.symm, a2.trans b1.symm⟩
                · right; exact ⟨a1.trans b2.symm, a2.trans b1.symm⟩
                · left; exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
              exact hje (h_simp.2 j idx j0 idx0 hsame)
            have hfalse1 : (((M j idx).1 == u && (M j idx).2 == v) ||
                            ((M j idx).1 == v && (M j idx).2 == u)) = false := by
              cases h : (((M j idx).1 == u && (M j idx).2 == v) ||
                         ((M j idx).1 == v && (M j idx).2 == u))
              · rfl
              · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
                exact absurd h hnot
            have hfalse2 : (j == j0 && idx == idx0) = false := by
              cases h : (j == j0 && idx == idx0)
              · rfl
              · simp only [Bool.and_eq_true, beq_iff_eq] at h
                exact absurd h hje
            simp [hfalse1, hfalse2]
        have hsum1 : sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
            if j == j0 && idx == idx0 then 1 else 0)) = 1 := by
          have hinner_j : ∀ j : Fin l,
              sumFin (fun idx : Fin (2 * k) => if j == j0 && idx == idx0 then 1 else 0) =
              if j == j0 then 1 else 0 := by
            intro j
            by_cases hj : j = j0
            · subst hj
              have hrw : sumFin (fun idx : Fin (2 * k) => if j == j && idx == idx0 then 1 else 0) =
                  sumFin (fun idx : Fin (2 * k) => if idx == idx0 then 1 else 0) := by
                apply sumFin_congr; intro idx; simp
              rw [hrw, sumFin_single_right idx0 (fun _ => 1)]
              simp
            · have hjf : (j == j0) = false := beq_false_of_ne hj
              rw [hjf]
              simp only [Bool.false_and, Bool.false_eq_true, ite_false]
              exact sumFin_zero
          rw [sumFin_congr _ _ hinner_j, sumFin_single_right j0 (fun _ => 1)]
        symm
        calc
          sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
              if (R (M j idx).1 == side && R (M j idx).2 == side) &&
                 (((M j idx).1 == u && (M j idx).2 == v) ||
                  ((M j idx).1 == v && (M j idx).2 == u)) then 1 else 0))
            = sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
                if j == j0 && idx == idx0 then 1 else 0)) := by
                apply sumFin_congr; intro j; apply sumFin_congr; intro idx; exact huniq j idx
          _ = 1 := hsum1
      · rw [if_neg hcond]
        symm
        apply sumFin_eq_zero_of_all_zero; intro j
        apply sumFin_eq_zero_of_all_zero; intro idx
        by_cases hhit : (((M j idx).1 == u && (M j idx).2 == v) ||
                         ((M j idx).1 == v && (M j idx).2 == u)) = true
        · have hhe : hasEdge u v = true := by
            simp only [hasEdge, List.any_eq_true]
            exact ⟨j, List.mem_finRange j, idx, List.mem_finRange idx, hhit⟩
          have hside_false : (R (M j idx).1 == side && R (M j idx).2 == side) = false := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hhit
            cases h1 : R u <;> cases h2 : R v <;> cases h3 : side <;>
              rcases hhit with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp_all
          simp [hside_false]
        · simp [hhit]
    have hstep1 : sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
        if (R u == side && R v == side && hasEdge u v) then 1 else 0)) =
      sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
        sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
          if (R (M j idx).1 == side && R (M j idx).2 == side) &&
             (((M j idx).1 == u && (M j idx).2 == v) ||
              ((M j idx).1 == v && (M j idx).2 == u)) then 1 else 0)))) := by
      have ha : sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
          if (R u == side && R v == side && hasEdge u v) then 1 else 0)) =
        sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
          sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
            if (R (M j idx).1 == side && R (M j idx).2 == side) &&
               (((M j idx).1 == u && (M j idx).2 == v) ||
                ((M j idx).1 == v && (M j idx).2 == u)) then 1 else 0)))) := by
        apply sumFin_congr; intro u; apply sumFin_congr; intro v; exact h_inner u v
      rw [ha]
      exact sumFin_comm4 _
    rw [hstep1]
    have h_each : ∀ j idx,
        sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
          if (R (M j idx).1 == side && R (M j idx).2 == side) &&
             (((M j idx).1 == u && (M j idx).2 == v) ||
              ((M j idx).1 == v && (M j idx).2 == u)) then 1 else 0)) =
        2 * (if R (M j idx).1 == side && R (M j idx).2 == side then 1 else 0) := by
      intro j idx
      cases hs : (R (M j idx).1 == side && R (M j idx).2 == side)
      · simp [sumFin_zero]
      · simp only [Bool.true_and, ite_true, Nat.mul_one]
        have hne := h_simp.1 j idx
        have hsplit : ∀ u : Fin r,
            sumFin (fun v : Fin r =>
              if ((M j idx).1 == u && (M j idx).2 == v) ||
                 ((M j idx).1 == v && (M j idx).2 == u) then 1 else 0) =
            (if (M j idx).1 == u then 1 else 0) + (if (M j idx).2 == u then 1 else 0) := by
          intro u
          by_cases hu1 : (M j idx).1 = u
          · have hu2 : (M j idx).2 ≠ u := fun h => hne (hu1.trans h.symm)
            have hu2f : ((M j idx).2 == u) = false := beq_false_of_ne hu2
            have hrw : sumFin (fun v : Fin r =>
                if ((M j idx).1 == u && (M j idx).2 == v) ||
                   ((M j idx).1 == v && (M j idx).2 == u) then 1 else 0) =
                sumFin (fun v : Fin r => if (M j idx).2 == v then 1 else 0) := by
              apply sumFin_congr; intro v; simp [hu1, hu2f]
            rw [hrw, sumFin_single_left (M j idx).2 (fun _ => 1)]
            simp [hu1, hu2f]
          · have hu1f : ((M j idx).1 == u) = false := beq_false_of_ne hu1
            by_cases hu2 : (M j idx).2 = u
            · have hrw : sumFin (fun v : Fin r =>
                  if ((M j idx).1 == u && (M j idx).2 == v) ||
                     ((M j idx).1 == v && (M j idx).2 == u) then 1 else 0) =
                  sumFin (fun v : Fin r => if (M j idx).1 == v then 1 else 0) := by
                apply sumFin_congr; intro v; simp [hu1f, hu2]
              rw [hrw, sumFin_single_left (M j idx).1 (fun _ => 1)]
              simp [hu1f, hu2]
            · have hu2f : ((M j idx).2 == u) = false := beq_false_of_ne hu2
              simp [hu1f, hu2f, sumFin_zero]
        rw [sumFin_congr _ _ hsplit, sumFin_add,
            sumFin_single_left (M j idx).1 (fun _ => 1),
            sumFin_single_left (M j idx).2 (fun _ => 1)]
    unfold internalEdges
    have hmul2 : ∀ {m : Nat} (f : Fin m → Nat), 2 * sumFin f = sumFin (fun x => 2 * f x) := by
      intro m f
      unfold sumFin
      generalize List.finRange m = ls
      induction ls with
      | nil => simp
      | cons a t ih => simp [Nat.mul_add, ih]
    rw [hmul2]
    apply sumFin_congr; intro j
    rw [hmul2]
    apply sumFin_congr; intro idx
    exact (h_each j idx).symm
  rw [h_eq]
  have h_le : sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
        if (R u == side && R v == side && hasEdge u v) then 1 else 0)) ≤
      sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
        if (R u == side && R v == side && (u != v)) then 1 else 0)) := by
    apply sumFin_le; intro u
    apply sumFin_le; intro v
    by_cases heq : u = v
    · subst heq
      have hhe : hasEdge u u = false := by
        cases h : hasEdge u u
        · rfl
        · simp only [hasEdge, List.any_eq_true] at h
          rcases h with ⟨j, _, idx, _, hhit⟩
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hhit
          rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) (h_simp.1 j idx)
          · exact absurd (h1.trans h2.symm) (h_simp.1 j idx)
      simp [hhe]
    · have hne_b : (u != v) = true := bne_iff_ne.mpr heq
      cases R u == side <;> cases R v == side <;> cases hasEdge u v <;> simp [hne_b]
  have h_off : sumFin (fun u : Fin r => sumFin (fun v : Fin r =>
        if (R u == side && R v == side && (u != v)) then 1 else 0)) =
      countFin (fun i => R i == side) * (countFin (fun i => R i == side) - 1) := by
    have hinner : ∀ u : Fin r,
        sumFin (fun v : Fin r => if (R u == side && R v == side && (u != v)) then 1 else 0) =
        if R u == side then countFin (fun i => R i == side) - 1 else 0 := by
      intro u
      cases hu : (R u == side)
      · simp [sumFin_zero]
      · simp only [Bool.true_and, ite_true]
        have htot : sumFin (fun v : Fin r => if (R v == side && (u != v)) then 1 else 0) +
            sumFin (fun v : Fin r => if (R v == side && (u == v)) then 1 else 0) =
            countFin (fun i => R i == side) := by
          rw [← sumFin_add, countFin_eq_sumFin]
          apply sumFin_congr; intro v
          by_cases huv : u = v
          · subst huv; cases R u == side <;> simp
          · have h1 : (u != v) = true := bne_iff_ne.mpr huv
            have h2 : (u == v) = false := beq_false_of_ne huv
            cases R v == side <;> simp [h1, h2]
        have hdiag : sumFin (fun v : Fin r => if (R v == side && (u == v)) then 1 else 0) = 1 := by
          have hrw : sumFin (fun v : Fin r => if (R v == side && (u == v)) then 1 else 0) =
              sumFin (fun v : Fin r => if u == v then (if R v == side then 1 else 0) else 0) := by
            apply sumFin_congr; intro v
            cases (u == v) <;> cases (R v == side) <;> rfl
          rw [hrw, sumFin_single_left u (fun v => if R v == side then 1 else 0)]
          simp [hu]
        omega
    rw [sumFin_congr _ _ hinner, sumFin_const_filter]
  omega

/-- **Theorem 1 (Universal Minority-Degree Cut & Density Obstruction).**
    For any simple `d`-regular graph (`d = 2*k+1`) partitioned into `l` matchings `M` of size `2*k`,
    and any threshold `t` with `2*t < d`, any valid `(k, t)`-coloring `c` induces a vertex
    bipartition `R : Fin r → Bool` (`R i = true` iff `colDeg M c false i ≤ t`) satisfying:
    1. Balance: `(d - t) * |R| ≤ 2*k*l` and `(d - t) * |B| ≤ 2*k*l`,
    2. Cut bound: `cutEdges M R ≤ t * r`,
    3. Density bounds: `2*(k*l) ≤ |R|*(|R|-1) + 2*t*|B|` and `2*(k*l) ≤ |B|*(|B|-1) + 2*t*|R|`. -/
theorem universal_minority_degree_obstruction
    {k t l r : Nat}
    (M : Fin l → Fin (2 * k) → Fin r × Fin r)
    (h_simp : isSimpleMatchings M)
    (h_reg : ∀ i : Fin r, totDeg M i = 2 * k + 1)
    (h_t : 2 * t < 2 * k + 1)
    (c : Fin l → Fin (2 * k) → Bool)
    (h_col : validColoring k t l r (familyOfMatchings M) c) :
    ∃ R : Fin r → Bool,
      let nR := countFin R
      let nB := countFin (fun i => !R i)
      (2 * k + 1 - t) * nR ≤ 2 * k * l ∧
      (2 * k + 1 - t) * nB ≤ 2 * k * l ∧
      cutEdges M R ≤ t * r ∧
      2 * (k * l) ≤ nR * (nR - 1) + 2 * t * nB ∧
      2 * (k * l) ≤ nB * (nB - 1) + 2 * t * nR := by
  let R : Fin r → Bool := fun i => decide (colDeg M c false i ≤ t)
  refine ⟨R, ?_⟩
  have h_pt : ∀ i : Fin r,
      (R i = true → colDeg M c false i ≤ t ∧ colDeg M c true i ≥ 2 * k + 1 - t) ∧
      (R i = false → colDeg M c true i ≤ t ∧ colDeg M c false i ≥ 2 * k + 1 - t) := by
    intro i
    have hsum := colDeg_add M c i
    rw [h_reg i] at hsum
    have hvc := h_col.2 i
    have htr : sumFin (fun j => countFin (fun idx => familyOfMatchings M i j idx && c j idx)) =
        colDeg M c true i := by
      unfold colDeg; apply sumFin_congr; intro j
      rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_congr; intro idx
      cases h1 : familyOfMatchings M i j idx <;> cases h2 : c j idx <;> rfl
    have hfa : sumFin (fun j => countFin (fun idx => familyOfMatchings M i j idx && !c j idx)) =
        colDeg M c false i := by
      unfold colDeg; apply sumFin_congr; intro j
      rw [countFin_eq_sumFin, countFin_eq_sumFin]; apply sumFin_congr; intro idx
      cases h1 : familyOfMatchings M i j idx <;> cases h2 : c j idx <;> rfl
    rw [htr, hfa] at hvc
    constructor
    · intro hR
      have hle : colDeg M c false i ≤ t := of_decide_eq_true hR
      exact ⟨hle, by omega⟩
    · intro hR
      have hgt : ¬(colDeg M c false i ≤ t) := of_decide_eq_false hR
      rcases hvc with h1 | h2
      · exact ⟨h1, by omega⟩
      · exact absurd h2 hgt
  -- 1. Balance bounds
  have h_sumT := sum_colDeg_true M h_simp.1 c h_col.1
  have h_sumF := sum_colDeg_false M h_simp.1 c h_col.1
  have h_balR : (2 * k + 1 - t) * countFin R ≤ 2 * k * l := by
    have h1 : countFin R * (2 * k + 1 - t) = sumFin (fun i => if R i then (2 * k + 1 - t) else 0) :=
      (sumFin_const_filter R (2 * k + 1 - t)).symm
    have h2 : sumFin (fun i => if R i then (2 * k + 1 - t) else 0) ≤ sumFin (colDeg M c true) := by
      apply sumFin_le; intro i
      cases hR : R i
      · simp
      · simp [(h_pt i).1 hR |>.2]
    rw [Nat.mul_comm]
    omega
  have h_balB : (2 * k + 1 - t) * countFin (fun i => !R i) ≤ 2 * k * l := by
    have h1 : countFin (fun i => !R i) * (2 * k + 1 - t) =
        sumFin (fun i => if !R i then (2 * k + 1 - t) else 0) :=
      (sumFin_const_filter (fun i => !R i) (2 * k + 1 - t)).symm
    have h2 : sumFin (fun i => if !R i then (2 * k + 1 - t) else 0) ≤ sumFin (colDeg M c false) := by
      apply sumFin_le; intro i
      cases hR : R i
      · simp [(h_pt i).2 hR |>.2]
      · simp
    rw [Nat.mul_comm]
    omega
  -- 2. Cut bound
  have h_cut : cutEdges M R ≤ t * r := by
    have h_minor_le : sumFin (fun i : Fin r => if R i then colDeg M c false i else colDeg M c true i) ≤
        t * r := by
      have hle : sumFin (fun i : Fin r => if R i then colDeg M c false i else colDeg M c true i) ≤
          sumFin (fun _ : Fin r => t) := by
        apply sumFin_le; intro i
        cases hR : R i
        · simp [(h_pt i).2 hR |>.1]
        · simp [(h_pt i).1 hR |>.1]
      rw [sumFin_const, Nat.mul_comm] at hle
      exact hle
    have h_swap : sumFin (fun i : Fin r => if R i then colDeg M c false i else colDeg M c true i) =
        sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
          (if R (M j idx).1 != c j idx then 1 else 0) +
          (if R (M j idx).2 != c j idx then 1 else 0))) := by
      have hrew : sumFin (fun i : Fin r => if R i then colDeg M c false i else colDeg M c true i) =
          sumFin (fun i : Fin r => sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
            if familyOfMatchings M i j idx && (R i != c j idx) then 1 else 0))) := by
        apply sumFin_congr; intro i
        cases hR : R i
        · simp only [Bool.false_eq_true, ite_false]
          unfold colDeg; apply sumFin_congr; intro j
          rw [countFin_eq_sumFin]; apply sumFin_congr; intro idx
          cases h1 : familyOfMatchings M i j idx <;> cases h2 : c j idx <;> rfl
        · simp only [ite_true]
          unfold colDeg; apply sumFin_congr; intro j
          rw [countFin_eq_sumFin]; apply sumFin_congr; intro idx
          cases h1 : familyOfMatchings M i j idx <;> cases h2 : c j idx <;> rfl
      rw [hrew, sumFin_comm]
      apply sumFin_congr; intro j
      rw [sumFin_comm]
      apply sumFin_congr; intro idx
      have hpair := sumFin_pair_eq (M j idx).1 (M j idx).2 (h_simp.1 j idx)
        (fun i => if R i != c j idx then 1 else 0)
      have hrew2 : sumFin (fun i : Fin r => if familyOfMatchings M i j idx && (R i != c j idx) then 1 else 0) =
          sumFin (fun i : Fin r => if ((M j idx).1 == i || (M j idx).2 == i) then
            (if R i != c j idx then 1 else 0) else 0) := by
        apply sumFin_congr; intro i
        unfold familyOfMatchings
        cases ((M j idx).1 == i || (M j idx).2 == i) <;> cases (R i != c j idx) <;> rfl
      rw [hrew2, hpair]
    have h_cut_le : cutEdges M R ≤
        sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
          (if R (M j idx).1 != c j idx then 1 else 0) +
          (if R (M j idx).2 != c j idx then 1 else 0))) := by
      unfold cutEdges
      apply sumFin_le; intro j
      apply sumFin_le; intro idx
      cases R (M j idx).1 <;> cases R (M j idx).2 <;> cases c j idx <;> decide
    omega
  -- 3. Density bounds
  have h_dens : ∀ (side : Bool),
      2 * (k * l) ≤
        countFin (fun i => R i == side) * (countFin (fun i => R i == side) - 1) +
        2 * t * countFin (fun i => R i == !side) := by
    intro side
    have h_tot_side : sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
        if c j idx == side then 1 else 0)) = k * l := by
      have h1 : ∀ j : Fin l, sumFin (fun idx : Fin (2 * k) => if c j idx == side then 1 else 0) = k := by
        intro j
        cases side
        · have hnot : countFin (fun idx => !c j idx) = k := by
            have h := countFin_add_not (c j); rw [h_col.1 j] at h; omega
          have heq : sumFin (fun idx : Fin (2 * k) => if c j idx == false then 1 else 0) =
              countFin (fun idx => !c j idx) := by
            rw [countFin_eq_sumFin]; apply sumFin_congr; intro idx; cases c j idx <;> rfl
          rw [heq, hnot]
        · have heq : sumFin (fun idx : Fin (2 * k) => if c j idx == true then 1 else 0) =
              countFin (c j) := by
            rw [countFin_eq_sumFin]; apply sumFin_congr; intro idx; cases c j idx <;> rfl
          rw [heq, h_col.1 j]
      rw [sumFin_congr _ _ h1, sumFin_const, Nat.mul_comm]
    have h_split : k * l ≤ internalEdges M R side +
        sumFin (fun i : Fin r => if R i == !side then colDeg M c side i else 0) := by
      have h_rhs : sumFin (fun i : Fin r => if R i == !side then colDeg M c side i else 0) =
          sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
            (if R (M j idx).1 == !side && (c j idx == side) then 1 else 0) +
            (if R (M j idx).2 == !side && (c j idx == side) then 1 else 0))) := by
        have hrew : sumFin (fun i : Fin r => if R i == !side then colDeg M c side i else 0) =
            sumFin (fun i : Fin r => sumFin (fun j : Fin l => sumFin (fun idx : Fin (2 * k) =>
              if familyOfMatchings M i j idx && (R i == !side && (c j idx == side)) then 1 else 0))) := by
          apply sumFin_congr; intro i
          cases hR : (R i == !side)
          · simp [sumFin_zero]
          · simp only [ite_true]
            unfold colDeg; apply sumFin_congr; intro j
            rw [countFin_eq_sumFin]; apply sumFin_congr; intro idx
            cases familyOfMatchings M i j idx <;> cases (c j idx == side) <;> rfl
        rw [hrew, sumFin_comm]
        apply sumFin_congr; intro j
        rw [sumFin_comm]
        apply sumFin_congr; intro idx
        have hpair := sumFin_pair_eq (M j idx).1 (M j idx).2 (h_simp.1 j idx)
          (fun i => if R i == !side && (c j idx == side) then 1 else 0)
        have hrew2 : sumFin (fun i : Fin r =>
            if familyOfMatchings M i j idx && (R i == !side && (c j idx == side)) then 1 else 0) =
            sumFin (fun i : Fin r => if ((M j idx).1 == i || (M j idx).2 == i) then
              (if R i == !side && (c j idx == side) then 1 else 0) else 0) := by
          apply sumFin_congr; intro i
          unfold familyOfMatchings
          cases ((M j idx).1 == i || (M j idx).2 == i) <;>
            cases (R i == !side && (c j idx == side)) <;> rfl
        rw [hrew2, hpair]
      rw [← h_tot_side, h_rhs]
      unfold internalEdges
      rw [← sumFin_add]
      apply sumFin_le; intro j
      rw [← sumFin_add]
      apply sumFin_le; intro idx
      cases R (M j idx).1 <;> cases R (M j idx).2 <;> cases c j idx <;> cases side <;> decide
    have h_opp_le : sumFin (fun i : Fin r => if R i == !side then colDeg M c side i else 0) ≤
        t * countFin (fun i => R i == !side) := by
      have hle : sumFin (fun i : Fin r => if R i == !side then colDeg M c side i else 0) ≤
          sumFin (fun i : Fin r => if R i == !side then t else 0) := by
        apply sumFin_le; intro i
        cases side
        · cases hR : R i
          · simp
          · simp [(h_pt i).1 hR |>.1]
        · cases hR : R i
          · simp [(h_pt i).2 hR |>.1]
          · simp
      rw [sumFin_const_filter, Nat.mul_comm] at hle
      exact hle
    have h_int := two_mul_internalEdges_le M h_simp R side
    have hassoc : 2 * (t * countFin (fun i => R i == !side)) =
        2 * t * countFin (fun i => R i == !side) := (Nat.mul_assoc 2 t _).symm
    omega
  have h_densR := h_dens true
  have h_densB := h_dens false
  have h_cntT : countFin (fun i => R i == true) = countFin R := by
    unfold countFin; congr 1; funext i; cases R i <;> rfl
  have h_cntF : countFin (fun i => R i == false) = countFin (fun i => !R i) := by
    unfold countFin; congr 1; funext i; cases R i <;> rfl
  simp only [Bool.not_true, Bool.not_false, h_cntT, h_cntF] at h_densR h_densB
  exact ⟨h_balR, h_balB, h_cut, h_densR, h_densB⟩

/-! ## Section 4: Theorem 2 — Disproof of King's Stronger Sub-Question (k = 4, t = 2) -/

/-- Explicit 9 perfect matchings partitioning `G_1 = K_16 \ (K_7 ⊔ K_{3,3,3})`.
    Vertices 0..6 form the independent set (removed K_7);
    vertices {7,8,9}, {10,11,12}, {13,14,15} form three disjoint triangles (removed K_{3,3,3});
    all 7 × 9 = 63 edges between {0..6} and {7..15} are present. -/
def M_G1_data : Fin 9 → Fin (2 * 4) → Nat × Nat
  | ⟨0, _⟩, ⟨0, _⟩ => (0, 7)   | ⟨0, _⟩, ⟨1, _⟩ => (1, 10)  | ⟨0, _⟩, ⟨2, _⟩ => (2, 13)  | ⟨0, _⟩, ⟨3, _⟩ => (3, 15)
  | ⟨0, _⟩, ⟨4, _⟩ => (4, 11)  | ⟨0, _⟩, ⟨5, _⟩ => (5, 12)  | ⟨0, _⟩, ⟨6, _⟩ => (6, 14)  | ⟨0, _⟩, ⟨7, _⟩ => (8, 9)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 15)  | ⟨1, _⟩, ⟨1, _⟩ => (1, 14)  | ⟨1, _⟩, ⟨2, _⟩ => (2, 9)   | ⟨1, _⟩, ⟨3, _⟩ => (3, 12)
  | ⟨1, _⟩, ⟨4, _⟩ => (4, 8)   | ⟨1, _⟩, ⟨5, _⟩ => (5, 13)  | ⟨1, _⟩, ⟨6, _⟩ => (6, 7)   | ⟨1, _⟩, ⟨7, _⟩ => (10, 11)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 11)  | ⟨2, _⟩, ⟨1, _⟩ => (1, 15)  | ⟨2, _⟩, ⟨2, _⟩ => (2, 10)  | ⟨2, _⟩, ⟨3, _⟩ => (3, 9)
  | ⟨2, _⟩, ⟨4, _⟩ => (4, 7)   | ⟨2, _⟩, ⟨5, _⟩ => (5, 8)   | ⟨2, _⟩, ⟨6, _⟩ => (6, 12)  | ⟨2, _⟩, ⟨7, _⟩ => (13, 14)
  | ⟨3, _⟩, ⟨0, _⟩ => (0, 12)  | ⟨3, _⟩, ⟨1, _⟩ => (1, 13)  | ⟨3, _⟩, ⟨2, _⟩ => (2, 15)  | ⟨3, _⟩, ⟨3, _⟩ => (3, 11)
  | ⟨3, _⟩, ⟨4, _⟩ => (4, 10)  | ⟨3, _⟩, ⟨5, _⟩ => (5, 14)  | ⟨3, _⟩, ⟨6, _⟩ => (6, 8)   | ⟨3, _⟩, ⟨7, _⟩ => (7, 9)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 9)   | ⟨4, _⟩, ⟨1, _⟩ => (1, 12)  | ⟨4, _⟩, ⟨2, _⟩ => (2, 8)   | ⟨4, _⟩, ⟨3, _⟩ => (3, 10)
  | ⟨4, _⟩, ⟨4, _⟩ => (4, 14)  | ⟨4, _⟩, ⟨5, _⟩ => (5, 7)   | ⟨4, _⟩, ⟨6, _⟩ => (6, 11)  | ⟨4, _⟩, ⟨7, _⟩ => (13, 15)
  | ⟨5, _⟩, ⟨0, _⟩ => (0, 10)  | ⟨5, _⟩, ⟨1, _⟩ => (1, 8)   | ⟨5, _⟩, ⟨2, _⟩ => (2, 7)   | ⟨5, _⟩, ⟨3, _⟩ => (3, 14)
  | ⟨5, _⟩, ⟨4, _⟩ => (4, 13)  | ⟨5, _⟩, ⟨5, _⟩ => (5, 15)  | ⟨5, _⟩, ⟨6, _⟩ => (6, 9)   | ⟨5, _⟩, ⟨7, _⟩ => (11, 12)
  | ⟨6, _⟩, ⟨0, _⟩ => (0, 13)  | ⟨6, _⟩, ⟨1, _⟩ => (1, 7)   | ⟨6, _⟩, ⟨2, _⟩ => (2, 12)  | ⟨6, _⟩, ⟨3, _⟩ => (3, 8)
  | ⟨6, _⟩, ⟨4, _⟩ => (4, 9)   | ⟨6, _⟩, ⟨5, _⟩ => (5, 11)  | ⟨6, _⟩, ⟨6, _⟩ => (6, 10)  | ⟨6, _⟩, ⟨7, _⟩ => (14, 15)
  | ⟨7, _⟩, ⟨0, _⟩ => (0, 8)   | ⟨7, _⟩, ⟨1, _⟩ => (1, 11)  | ⟨7, _⟩, ⟨2, _⟩ => (2, 14)  | ⟨7, _⟩, ⟨3, _⟩ => (3, 7)
  | ⟨7, _⟩, ⟨4, _⟩ => (4, 15)  | ⟨7, _⟩, ⟨5, _⟩ => (5, 9)   | ⟨7, _⟩, ⟨6, _⟩ => (6, 13)  | ⟨7, _⟩, ⟨7, _⟩ => (10, 12)
  | ⟨8, _⟩, ⟨0, _⟩ => (0, 14)  | ⟨8, _⟩, ⟨1, _⟩ => (1, 9)   | ⟨8, _⟩, ⟨2, _⟩ => (2, 11)  | ⟨8, _⟩, ⟨3, _⟩ => (3, 13)
  | ⟨8, _⟩, ⟨4, _⟩ => (4, 12)  | ⟨8, _⟩, ⟨5, _⟩ => (5, 10)  | ⟨8, _⟩, ⟨6, _⟩ => (6, 15)  | ⟨8, _⟩, ⟨7, _⟩ => (7, 8)

def M_G1 (j : Fin 9) (idx : Fin (2 * 4)) : Fin 16 × Fin 16 :=
  let p := M_G1_data j idx
  (⟨p.1 % 16, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 16, Nat.mod_lt _ (by omega)⟩)

/-- Canonical adjacency of `G_1 = K_16 \ (K_7 ⊔ K_{3,3,3})` (ordered u < v). -/
def isG1Edge (u v : Fin 16) : Bool :=
  (u.val < 7 && 7 ≤ v.val) ||
  (7 ≤ u.val && u.val < v.val && (u.val - 7) / 3 == (v.val - 7) / 3)

private theorem M_G1_validFamily : validFamily 4 9 16 (familyOfMatchings M_G1) :=
  ⟨by decide, by decide, by decide⟩

private theorem M_G1_reg : ∀ i : Fin 16, totDeg M_G1 i = 9 := by decide

private theorem M_G1_ordered : ∀ j idx, (M_G1 j idx).1.val < (M_G1 j idx).2.val := by decide

def edgeOwner_G1_data : Nat → Nat → Option (Nat × Nat)
  | 0, 7 => some (0, 0)
  | 1, 10 => some (0, 1)
  | 2, 13 => some (0, 2)
  | 3, 15 => some (0, 3)
  | 4, 11 => some (0, 4)
  | 5, 12 => some (0, 5)
  | 6, 14 => some (0, 6)
  | 8, 9 => some (0, 7)
  | 0, 15 => some (1, 0)
  | 1, 14 => some (1, 1)
  | 2, 9 => some (1, 2)
  | 3, 12 => some (1, 3)
  | 4, 8 => some (1, 4)
  | 5, 13 => some (1, 5)
  | 6, 7 => some (1, 6)
  | 10, 11 => some (1, 7)
  | 0, 11 => some (2, 0)
  | 1, 15 => some (2, 1)
  | 2, 10 => some (2, 2)
  | 3, 9 => some (2, 3)
  | 4, 7 => some (2, 4)
  | 5, 8 => some (2, 5)
  | 6, 12 => some (2, 6)
  | 13, 14 => some (2, 7)
  | 0, 12 => some (3, 0)
  | 1, 13 => some (3, 1)
  | 2, 15 => some (3, 2)
  | 3, 11 => some (3, 3)
  | 4, 10 => some (3, 4)
  | 5, 14 => some (3, 5)
  | 6, 8 => some (3, 6)
  | 7, 9 => some (3, 7)
  | 0, 9 => some (4, 0)
  | 1, 12 => some (4, 1)
  | 2, 8 => some (4, 2)
  | 3, 10 => some (4, 3)
  | 4, 14 => some (4, 4)
  | 5, 7 => some (4, 5)
  | 6, 11 => some (4, 6)
  | 13, 15 => some (4, 7)
  | 0, 10 => some (5, 0)
  | 1, 8 => some (5, 1)
  | 2, 7 => some (5, 2)
  | 3, 14 => some (5, 3)
  | 4, 13 => some (5, 4)
  | 5, 15 => some (5, 5)
  | 6, 9 => some (5, 6)
  | 11, 12 => some (5, 7)
  | 0, 13 => some (6, 0)
  | 1, 7 => some (6, 1)
  | 2, 12 => some (6, 2)
  | 3, 8 => some (6, 3)
  | 4, 9 => some (6, 4)
  | 5, 11 => some (6, 5)
  | 6, 10 => some (6, 6)
  | 14, 15 => some (6, 7)
  | 0, 8 => some (7, 0)
  | 1, 11 => some (7, 1)
  | 2, 14 => some (7, 2)
  | 3, 7 => some (7, 3)
  | 4, 15 => some (7, 4)
  | 5, 9 => some (7, 5)
  | 6, 13 => some (7, 6)
  | 10, 12 => some (7, 7)
  | 0, 14 => some (8, 0)
  | 1, 9 => some (8, 1)
  | 2, 11 => some (8, 2)
  | 3, 13 => some (8, 3)
  | 4, 12 => some (8, 4)
  | 5, 10 => some (8, 5)
  | 6, 15 => some (8, 6)
  | 7, 8 => some (8, 7)
  | _, _ => none

def edgeOwner_G1 (u v : Fin 16) : Option (Fin 9 × Fin (2 * 4)) :=
  match edgeOwner_G1_data u.val v.val with
  | some (j, idx) => some (⟨j % 9, Nat.mod_lt _ (by omega)⟩, ⟨idx % (2 * 4), Nat.mod_lt _ (by omega)⟩)
  | none => none

private theorem M_G1_owner : ∀ j idx, edgeOwner_G1 (M_G1 j idx).1 (M_G1 j idx).2 = some (j, idx) := by
  decide

private theorem M_G1_simple : isSimpleMatchings M_G1 := by
  constructor
  · intro j idx h
    have hlt := M_G1_ordered j idx
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro j1 idx1 j2 idx2 h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ho1 := M_G1_owner j1 idx1
      have ho2 := M_G1_owner j2 idx2
      rw [h1, h2, ho2] at ho1
      injection ho1 with hp
      exact Prod.mk.inj hp.symm
    · have hlt1 := M_G1_ordered j1 idx1
      have hlt2 := M_G1_ordered j2 idx2
      rw [h1, h2] at hlt1
      omega

private theorem M_G1_is_G1 : ∀ j idx, isG1Edge (M_G1 j idx).1 (M_G1 j idx).2 = true := by decide

private theorem G1_edge_has_owner :
    ∀ u v : Fin 16, isG1Edge u v = true →
      (match edgeOwner_G1 u v with
       | some (j, idx) => (M_G1 j idx).1 == u && (M_G1 j idx).2 == v
       | none => false) = true := by decide

private theorem finRange_16_split :
    List.finRange 16 =
      (List.finRange 7).map (fun x => (⟨x.val, by omega⟩ : Fin 16)) ++
      (List.finRange 9).map (fun y => (⟨7 + y.val, by omega⟩ : Fin 16)) := by decide

private theorem finRange_9_split :
    List.finRange 9 =
      (List.finRange 3).map (fun x => (⟨x.val, by omega⟩ : Fin 9)) ++
      (List.finRange 3).map (fun x => (⟨3 + x.val, by omega⟩ : Fin 9)) ++
      (List.finRange 3).map (fun x => (⟨6 + x.val, by omega⟩ : Fin 9)) := by decide

private theorem finRange_3_eq :
    List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide

private theorem g1_tri_edges_7 :
    (∀ v : Fin 16, isG1Edge ⟨7, by omega⟩ v = (v == ⟨8, by omega⟩ || v == ⟨9, by omega⟩)) ∧
    (∀ v : Fin 16, isG1Edge ⟨8, by omega⟩ v = (v == ⟨9, by omega⟩)) ∧
    (∀ v : Fin 16, isG1Edge ⟨9, by omega⟩ v = false) ∧
    (⟨8, by omega⟩ : Fin 16) ≠ ⟨9, by omega⟩ := by decide

private theorem g1_tri_edges_10 :
    (∀ v : Fin 16, isG1Edge ⟨10, by omega⟩ v = (v == ⟨11, by omega⟩ || v == ⟨12, by omega⟩)) ∧
    (∀ v : Fin 16, isG1Edge ⟨11, by omega⟩ v = (v == ⟨12, by omega⟩)) ∧
    (∀ v : Fin 16, isG1Edge ⟨12, by omega⟩ v = false) ∧
    (⟨11, by omega⟩ : Fin 16) ≠ ⟨12, by omega⟩ := by decide

private theorem g1_tri_edges_13 :
    (∀ v : Fin 16, isG1Edge ⟨13, by omega⟩ v = (v == ⟨14, by omega⟩ || v == ⟨15, by omega⟩)) ∧
    (∀ v : Fin 16, isG1Edge ⟨14, by omega⟩ v = (v == ⟨15, by omega⟩)) ∧
    (∀ v : Fin 16, isG1Edge ⟨15, by omega⟩ v = false) ∧
    (⟨14, by omega⟩ : Fin 16) ≠ ⟨15, by omega⟩ := by decide

/-- Helper: in `G_1`, `cutEdges M_G1 R` equals the exact positive-product cut formula
    `a*(9-b) + (7-a)*b + b1*(3-b1) + b2*(3-b2) + b3*(3-b3)`. -/
private theorem cutEdges_M_G1_eq (R : Fin 16 → Bool) :
    let a  := countFin (fun x : Fin 7 => R ⟨x.val, by omega⟩)
    let b1 := countFin (fun x : Fin 3 => R ⟨7 + x.val, by omega⟩)
    let b2 := countFin (fun x : Fin 3 => R ⟨10 + x.val, by omega⟩)
    let b3 := countFin (fun x : Fin 3 => R ⟨13 + x.val, by omega⟩)
    let b  := b1 + b2 + b3
    cutEdges M_G1 R =
      a * (9 - b) + (7 - a) * b + b1 * (3 - b1) + b2 * (3 - b2) + b3 * (3 - b3) := by
  have h_biject : cutEdges M_G1 R =
      sumFin (fun u : Fin 16 => sumFin (fun v : Fin 16 =>
        if isG1Edge u v && (R u != R v) then 1 else 0)) := by
    have h_inner : ∀ u v : Fin 16,
        (if isG1Edge u v && (R u != R v) then 1 else 0) =
        sumFin (fun j : Fin 9 => sumFin (fun idx : Fin (2 * 4) =>
          if (M_G1 j idx).1 == u && (M_G1 j idx).2 == v && (R (M_G1 j idx).1 != R (M_G1 j idx).2)
          then 1 else 0)) := by
      intro u v
      by_cases hedge : isG1Edge u v = true
      · have hcov := G1_edge_has_owner u v hedge
        cases ho : edgeOwner_G1 u v with
        | none => rw [ho] at hcov; cases hcov
        | some p =>
        rcases p with ⟨j0, idx0⟩
        rw [ho] at hcov
        simp only [Bool.and_eq_true, beq_iff_eq] at hcov
        rcases hcov with ⟨h1, h2⟩
        have huniq : ∀ j idx,
            (if (M_G1 j idx).1 == u && (M_G1 j idx).2 == v && (R (M_G1 j idx).1 != R (M_G1 j idx).2)
             then 1 else 0) =
            (if j == j0 && idx == idx0 && (R u != R v) then 1 else 0) := by
          intro j idx
          by_cases hje : j = j0 ∧ idx = idx0
          · rcases hje with ⟨rfl, rfl⟩
            simp [h1, h2]
          · have hne : ¬((M_G1 j idx).1 = u ∧ (M_G1 j idx).2 = v) := by
              intro hcur
              exact hje (M_G1_simple.2 j idx j0 idx0 (Or.inl ⟨hcur.1.trans h1.symm, hcur.2.trans h2.symm⟩))
            have hf1 : ((M_G1 j idx).1 == u && (M_G1 j idx).2 == v) = false := by
              cases h : ((M_G1 j idx).1 == u && (M_G1 j idx).2 == v)
              · rfl
              · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hne
            have hf2 : (j == j0 && idx == idx0) = false := by
              cases h : (j == j0 && idx == idx0)
              · rfl
              · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hje
            simp [hf1, hf2]
        have hsum_single : ∀ c : Bool,
            sumFin (fun j : Fin 9 => sumFin (fun idx : Fin (2 * 4) =>
              if j == j0 && idx == idx0 && c then 1 else 0)) = if c then 1 else 0 := by
          intro c
          cases c
          · simp [sumFin_zero]
          · simp only [Bool.and_true, ite_true]
            have h1' : ∀ j : Fin 9,
                sumFin (fun idx : Fin (2 * 4) => if j == j0 && idx == idx0 then 1 else 0) =
                if j == j0 then 1 else 0 := by
              intro j
              by_cases hj : j = j0
              · subst hj
                have hrw : sumFin (fun idx : Fin (2 * 4) => if j == j && idx == idx0 then 1 else 0) =
                    sumFin (fun idx : Fin (2 * 4) => if idx == idx0 then 1 else 0) := by
                  apply sumFin_congr; intro idx; simp
                rw [hrw, sumFin_single_right idx0 (fun _ => 1)]; simp
              · have hjf : (j == j0) = false := beq_false_of_ne hj
                rw [hjf]; simp [sumFin_zero]
            rw [sumFin_congr _ _ h1', sumFin_single_right j0 (fun _ => 1)]
        symm
        calc
          sumFin (fun j : Fin 9 => sumFin (fun idx : Fin (2 * 4) =>
              if (M_G1 j idx).1 == u && (M_G1 j idx).2 == v && (R (M_G1 j idx).1 != R (M_G1 j idx).2)
              then 1 else 0))
            = sumFin (fun j : Fin 9 => sumFin (fun idx : Fin (2 * 4) =>
                if j == j0 && idx == idx0 && (R u != R v) then 1 else 0)) := by
                apply sumFin_congr; intro j; apply sumFin_congr; intro idx; exact huniq j idx
          _ = if (R u != R v) then 1 else 0 := hsum_single (R u != R v)
          _ = if isG1Edge u v && (R u != R v) then 1 else 0 := by simp [hedge]
      · have hf : isG1Edge u v = false := by cases h : isG1Edge u v <;> simp_all
        simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false]
        symm
        apply sumFin_eq_zero_of_all_zero; intro j
        apply sumFin_eq_zero_of_all_zero; intro idx
        have hne : ((M_G1 j idx).1 == u && (M_G1 j idx).2 == v) = false := by
          cases h : ((M_G1 j idx).1 == u && (M_G1 j idx).2 == v)
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq] at h
            have hge := M_G1_is_G1 j idx
            rw [h.1, h.2] at hge
            rw [hge] at hf; cases hf
        simp [hne]
    have hsw : sumFin (fun u : Fin 16 => sumFin (fun v : Fin 16 =>
        if isG1Edge u v && (R u != R v) then 1 else 0)) =
      sumFin (fun j : Fin 9 => sumFin (fun idx : Fin (2 * 4) =>
        sumFin (fun u : Fin 16 => sumFin (fun v : Fin 16 =>
          if (M_G1 j idx).1 == u && (M_G1 j idx).2 == v && (R (M_G1 j idx).1 != R (M_G1 j idx).2)
          then 1 else 0)))) := by
      have ha : sumFin (fun u : Fin 16 => sumFin (fun v : Fin 16 =>
          if isG1Edge u v && (R u != R v) then 1 else 0)) =
        sumFin (fun u : Fin 16 => sumFin (fun v : Fin 16 =>
          sumFin (fun j : Fin 9 => sumFin (fun idx : Fin (2 * 4) =>
            if (M_G1 j idx).1 == u && (M_G1 j idx).2 == v && (R (M_G1 j idx).1 != R (M_G1 j idx).2)
            then 1 else 0)))) := by
        apply sumFin_congr; intro u; apply sumFin_congr; intro v; exact h_inner u v
      rw [ha]
      exact sumFin_comm4 _
    rw [hsw]
    unfold cutEdges
    apply sumFin_congr; intro j
    apply sumFin_congr; intro idx
    cases hc : (R (M_G1 j idx).1 != R (M_G1 j idx).2)
    · simp [sumFin_zero]
    · simp only [Bool.and_true, ite_true]
      have h1' : ∀ u : Fin 16,
          sumFin (fun v : Fin 16 => if (M_G1 j idx).1 == u && (M_G1 j idx).2 == v then 1 else 0) =
          if (M_G1 j idx).1 == u then 1 else 0 := by
        intro u
        by_cases hu : (M_G1 j idx).1 = u
        · subst hu
          have hrw : sumFin (fun v : Fin 16 => if (M_G1 j idx).1 == (M_G1 j idx).1 && (M_G1 j idx).2 == v then 1 else 0) =
              sumFin (fun v : Fin 16 => if (M_G1 j idx).2 == v then 1 else 0) := by
            apply sumFin_congr; intro v; simp
          rw [hrw, sumFin_single_left (M_G1 j idx).2 (fun _ => 1)]; simp
        · have huf : ((M_G1 j idx).1 == u) = false := beq_false_of_ne hu
          rw [huf]; simp [sumFin_zero]
      rw [sumFin_congr _ _ h1', sumFin_single_left (M_G1 j idx).1 (fun _ => 1)]
  rw [h_biject]
  have h_b3 : ∀ (x y z : Bool),
      (if x != y then 1 else 0) + (if x != z then 1 else 0) + (if y != z then 1 else 0) =
      ((if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0)) *
      (3 - ((if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0))) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  have h_bp : ∀ (p : Fin 7 → Bool) (q : Fin 9 → Bool),
      sumFin (fun x : Fin 7 => sumFin (fun y : Fin 9 => if p x != q y then 1 else 0)) =
      countFin p * (9 - countFin q) + (7 - countFin p) * countFin q := by
    intro p q
    have hinner : ∀ x : Fin 7,
        sumFin (fun y : Fin 9 => if p x != q y then 1 else 0) =
        if p x then (9 - countFin q) else countFin q := by
      intro x
      cases hp : p x
      · simp only [Bool.false_eq_true, ite_false]
        rw [countFin_eq_sumFin]; apply sumFin_congr; intro y; cases q y <;> rfl
      · simp only [ite_true]
        have hnot := countFin_add_not q
        have hq : sumFin (fun y : Fin 9 => if true != q y then 1 else 0) = countFin (fun y => !q y) := by
          rw [countFin_eq_sumFin]; apply sumFin_congr; intro y; cases q y <;> rfl
        omega
    rw [sumFin_congr _ _ hinner]
    have hsplit : sumFin (fun x : Fin 7 => if p x then (9 - countFin q) else countFin q) =
        sumFin (fun x : Fin 7 => (if p x then (9 - countFin q) else 0) +
                                 (if !p x then countFin q else 0)) := by
      apply sumFin_congr; intro x; cases p x <;> simp
    rw [hsplit, sumFin_add, sumFin_const_filter, sumFin_const_filter]
    have hp := countFin_add_not p
    have hsub : countFin (fun i => !p i) = 7 - countFin p := by omega
    rw [hsub]
  have h_sum16_split : ∀ g : Fin 16 → Nat,
      sumFin g =
        sumFin (fun x : Fin 7 => g ⟨x.val, by omega⟩) +
        sumFin (fun y : Fin 9 => g ⟨7 + y.val, by omega⟩) := by
    intro g
    unfold sumFin
    rw [finRange_16_split, List.map_append, List.sum_append, List.map_map, List.map_map]
    rfl
  have h_sum9_split : ∀ g : Fin 9 → Nat,
      sumFin g =
        sumFin (fun x : Fin 3 => g ⟨x.val, by omega⟩) +
        sumFin (fun x : Fin 3 => g ⟨3 + x.val, by omega⟩) +
        sumFin (fun x : Fin 3 => g ⟨6 + x.val, by omega⟩) := by
    intro g
    unfold sumFin
    rw [finRange_9_split, List.map_append, List.map_append, List.sum_append, List.sum_append,
        List.map_map, List.map_map, List.map_map]
    rfl
  have h_sum3_expand : ∀ g : Fin 3 → Nat,
      sumFin g = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := by
    intro g
    unfold sumFin
    rw [finRange_3_eq]; simp [Nat.add_assoc]
  have h_q_sum :
      countFin (fun y : Fin 9 => R ⟨7 + y.val, by omega⟩) =
      countFin (fun x : Fin 3 => R ⟨7 + x.val, by omega⟩) +
      countFin (fun x : Fin 3 => R ⟨10 + x.val, by omega⟩) +
      countFin (fun x : Fin 3 => R ⟨13 + x.val, by omega⟩) := by
    rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin]
    rw [h_sum9_split]
    have h1 : sumFin (fun x : Fin 3 => if R ⟨7 + (3 + x.val), by omega⟩ = true then 1 else 0) =
              sumFin (fun x : Fin 3 => if R ⟨10 + x.val, by omega⟩ = true then 1 else 0) := by
      apply sumFin_congr; intro x
      have heq : (⟨7 + (3 + x.val), by omega⟩ : Fin 16) = ⟨10 + x.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
    have h2 : sumFin (fun x : Fin 3 => if R ⟨7 + (6 + x.val), by omega⟩ = true then 1 else 0) =
              sumFin (fun x : Fin 3 => if R ⟨13 + x.val, by omega⟩ = true then 1 else 0) := by
      apply sumFin_congr; intro x
      have heq : (⟨7 + (6 + x.val), by omega⟩ : Fin 16) = ⟨13 + x.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
    rw [h1, h2]
  have h_tri1 :
      countFin (fun x : Fin 3 => R ⟨7 + x.val, by omega⟩) =
      (if R ⟨7, by omega⟩ then 1 else 0) +
      (if R ⟨8, by omega⟩ then 1 else 0) +
      (if R ⟨9, by omega⟩ then 1 else 0) := by
    rw [countFin_eq_sumFin, h_sum3_expand]; rfl
  have h_tri2 :
      countFin (fun x : Fin 3 => R ⟨10 + x.val, by omega⟩) =
      (if R ⟨10, by omega⟩ then 1 else 0) +
      (if R ⟨11, by omega⟩ then 1 else 0) +
      (if R ⟨12, by omega⟩ then 1 else 0) := by
    rw [countFin_eq_sumFin, h_sum3_expand]; rfl
  have h_tri3 :
      countFin (fun x : Fin 3 => R ⟨13 + x.val, by omega⟩) =
      (if R ⟨13, by omega⟩ then 1 else 0) +
      (if R ⟨14, by omega⟩ then 1 else 0) +
      (if R ⟨15, by omega⟩ then 1 else 0) := by
    rw [countFin_eq_sumFin, h_sum3_expand]; rfl
  have h_bp_inst := h_bp (fun x : Fin 7 => R ⟨x.val, by omega⟩)
                         (fun y : Fin 9 => R ⟨7 + y.val, by omega⟩)
  rw [h_q_sum] at h_bp_inst
  have h_t1 := h_b3 (R ⟨7, by omega⟩) (R ⟨8, by omega⟩) (R ⟨9, by omega⟩)
  have h_t2 := h_b3 (R ⟨10, by omega⟩) (R ⟨11, by omega⟩) (R ⟨12, by omega⟩)
  have h_t3 := h_b3 (R ⟨13, by omega⟩) (R ⟨14, by omega⟩) (R ⟨15, by omega⟩)
  rw [← h_tri1] at h_t1
  rw [← h_tri2] at h_t2
  rw [← h_tri3] at h_t3
  have h_row_left : ∀ x : Fin 7,
      sumFin (fun v : Fin 16 => if isG1Edge ⟨x.val, by omega⟩ v && (R ⟨x.val, by omega⟩ != R v) then 1 else 0) =
      sumFin (fun y : Fin 9 => if R ⟨x.val, by omega⟩ != R ⟨7 + y.val, by omega⟩ then 1 else 0) := by
    intro x
    rw [h_sum16_split]
    have h0 : sumFin (fun x' : Fin 7 =>
        if isG1Edge ⟨x.val, by omega⟩ ⟨x'.val, by omega⟩ && (R ⟨x.val, by omega⟩ != R ⟨x'.val, by omega⟩)
        then 1 else 0) = 0 := by
      apply sumFin_eq_zero_of_all_zero; intro x'
      have hfalse : isG1Edge ⟨x.val, by omega⟩ ⟨x'.val, by omega⟩ = false := by
        unfold isG1Edge; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hfalse]
    rw [h0, Nat.zero_add]
    apply sumFin_congr; intro y
    have htrue : isG1Edge ⟨x.val, by omega⟩ ⟨7 + y.val, by omega⟩ = true := by
      unfold isG1Edge; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    simp [htrue]
  have h_row_right : ∀ (a b c : Fin 16),
      (∀ v : Fin 16, isG1Edge a v = (v == b || v == c)) →
      (∀ v : Fin 16, isG1Edge b v = (v == c)) →
      (∀ v : Fin 16, isG1Edge c v = false) →
      b ≠ c →
      sumFin (fun v : Fin 16 => if isG1Edge a v && (R a != R v) then 1 else 0) +
      sumFin (fun v : Fin 16 => if isG1Edge b v && (R b != R v) then 1 else 0) +
      sumFin (fun v : Fin 16 => if isG1Edge c v && (R c != R v) then 1 else 0) =
      (if R a != R b then 1 else 0) + (if R a != R c then 1 else 0) + (if R b != R c then 1 else 0) := by
    intro a b c ha hb hc hbc
    have hsum_c : sumFin (fun v : Fin 16 => if isG1Edge c v && (R c != R v) then 1 else 0) = 0 := by
      apply sumFin_eq_zero_of_all_zero; intro v; simp [hc v]
    have hsum_b : sumFin (fun v : Fin 16 => if isG1Edge b v && (R b != R v) then 1 else 0) =
        if R b != R c then 1 else 0 := by
      have hrw : sumFin (fun v : Fin 16 => if isG1Edge b v && (R b != R v) then 1 else 0) =
          sumFin (fun v : Fin 16 => if v == c then (if R b != R v then 1 else 0) else 0) := by
        apply sumFin_congr; intro v; rw [hb v]; cases (v == c) <;> simp
      rw [hrw, sumFin_single_right c (fun v => if R b != R v then 1 else 0)]
    have hsum_a : sumFin (fun v : Fin 16 => if isG1Edge a v && (R a != R v) then 1 else 0) =
        (if R a != R b then 1 else 0) + (if R a != R c then 1 else 0) := by
      have hrw : sumFin (fun v : Fin 16 => if isG1Edge a v && (R a != R v) then 1 else 0) =
          sumFin (fun v : Fin 16 =>
            (if v == b then (if R a != R v then 1 else 0) else 0) +
            (if v == c then (if R a != R v then 1 else 0) else 0)) := by
        apply sumFin_congr; intro v; rw [ha v]
        by_cases hvb : v = b
        · subst hvb; have hvnc : (v == c) = false := beq_false_of_ne hbc; simp [hvnc]
        · have hvnb : (v == b) = false := beq_false_of_ne hvb
          cases (v == c) <;> simp [hvnb]
      rw [hrw, sumFin_add, sumFin_single_right b (fun v => if R a != R v then 1 else 0),
          sumFin_single_right c (fun v => if R a != R v then 1 else 0)]
    rw [hsum_a, hsum_b, hsum_c]; omega
  have h_decomp :
      sumFin (fun u : Fin 16 => sumFin (fun v : Fin 16 =>
        if isG1Edge u v && (R u != R v) then 1 else 0)) =
      sumFin (fun x : Fin 7 => sumFin (fun y : Fin 9 =>
        if R ⟨x.val, by omega⟩ != R ⟨7 + y.val, by omega⟩ then 1 else 0)) +
      ((if R ⟨7, by omega⟩ != R ⟨8, by omega⟩ then 1 else 0) +
       (if R ⟨7, by omega⟩ != R ⟨9, by omega⟩ then 1 else 0) +
       (if R ⟨8, by omega⟩ != R ⟨9, by omega⟩ then 1 else 0)) +
      ((if R ⟨10, by omega⟩ != R ⟨11, by omega⟩ then 1 else 0) +
       (if R ⟨10, by omega⟩ != R ⟨12, by omega⟩ then 1 else 0) +
       (if R ⟨11, by omega⟩ != R ⟨12, by omega⟩ then 1 else 0)) +
      ((if R ⟨13, by omega⟩ != R ⟨14, by omega⟩ then 1 else 0) +
       (if R ⟨13, by omega⟩ != R ⟨15, by omega⟩ then 1 else 0) +
       (if R ⟨14, by omega⟩ != R ⟨15, by omega⟩ then 1 else 0)) := by
    rw [h_sum16_split]
    have hLpart : sumFin (fun x : Fin 7 => sumFin (fun v : Fin 16 =>
        if isG1Edge ⟨x.val, by omega⟩ v && (R ⟨x.val, by omega⟩ != R v) then 1 else 0)) =
      sumFin (fun x : Fin 7 => sumFin (fun y : Fin 9 =>
        if R ⟨x.val, by omega⟩ != R ⟨7 + y.val, by omega⟩ then 1 else 0)) :=
      sumFin_congr _ _ h_row_left
    rw [hLpart, h_sum9_split]
    rw [h_sum3_expand, h_sum3_expand, h_sum3_expand]
    have hR1 := h_row_right ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨9, by omega⟩ g1_tri_edges_7.1 g1_tri_edges_7.2.1 g1_tri_edges_7.2.2.1 g1_tri_edges_7.2.2.2
    have hR2 := h_row_right ⟨10, by omega⟩ ⟨11, by omega⟩ ⟨12, by omega⟩ g1_tri_edges_10.1 g1_tri_edges_10.2.1 g1_tri_edges_10.2.2.1 g1_tri_edges_10.2.2.2
    have hR3 := h_row_right ⟨13, by omega⟩ ⟨14, by omega⟩ ⟨15, by omega⟩ g1_tri_edges_13.1 g1_tri_edges_13.2.1 g1_tri_edges_13.2.2.1 g1_tri_edges_13.2.2.2
    simp only [Nat.add_zero, Nat.reduceAdd] at hR1 hR2 hR3 ⊢
    omega
  rw [h_decomp, h_bp_inst, h_t1, h_t2, h_t3]

private theorem countFin_16_split (R : Fin 16 → Bool) :
    countFin R =
      countFin (fun x : Fin 7 => R ⟨x.val, by omega⟩) +
      countFin (fun x : Fin 3 => R ⟨7 + x.val, by omega⟩) +
      countFin (fun x : Fin 3 => R ⟨10 + x.val, by omega⟩) +
      countFin (fun x : Fin 3 => R ⟨13 + x.val, by omega⟩) := by
  have hL : List.finRange 16 =
      (List.finRange 7).map (fun x => (⟨x.val, by omega⟩ : Fin 16)) ++
      (List.finRange 3).map (fun x => (⟨7 + x.val, by omega⟩ : Fin 16)) ++
      (List.finRange 3).map (fun x => (⟨10 + x.val, by omega⟩ : Fin 16)) ++
      (List.finRange 3).map (fun x => (⟨13 + x.val, by omega⟩ : Fin 16)) := by clear R; decide
  rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin]
  unfold sumFin
  rw [hL, List.map_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.sum_append,
      List.map_map, List.map_map, List.map_map, List.map_map]
  rfl

/-- Pure kernel-checked algebraic inequality on the 512 tuples `Fin 8 × Fin 4 × Fin 4 × Fin 4`:
    whenever `a + b1 + b2 + b3 ∈ {7, 8, 9}`, the cut in `G_1` is at least `33 > 32`. -/
private theorem G1_cut_lower_bound :
    ∀ (a : Fin 8) (b1 b2 b3 : Fin 4),
      let b := b1.val + b2.val + b3.val
      let r := a.val + b
      (r = 7 ∨ r = 8 ∨ r = 9) →
      33 ≤ a.val * (9 - b) + (7 - a.val) * b +
           b1.val * (3 - b1.val) + b2.val * (3 - b2.val) + b3.val * (3 - b3.val) := by
  decide

private theorem countFin_le_n {n : Nat} (p : Fin n → Bool) : countFin p ≤ n := by
  have h := countFin_add_not p; omega

/-- **Theorem 2: Disproof of King's Stronger Sub-Question in MathOverflow #93972 (k = 4, t = 2).**
    There exists a valid family of 16 sets of size 9 on 9 blocks of size 8 (realized by the
    simple 9-regular graph `G_1 = K_16 \ (K_7 ⊔ K_{3,3,3})`) that admits NO balanced (4,4)-coloring
    in which every set has at most 2 vertices in A or at most 2 vertices in B. -/
theorem mo93972_stronger_disproof : ¬ MO93972_Stronger := by
  intro hStrong
  rcases hStrong 9 16 (familyOfMatchings M_G1) M_G1_validFamily with ⟨c, hc⟩
  rcases universal_minority_degree_obstruction M_G1 M_G1_simple M_G1_reg (by omega) c hc with
    ⟨R, hBalR, hBalB, hCut, hDensR, hDensB⟩
  have hTot : countFin R + countFin (fun i => !R i) = 16 := countFin_add_not R
  have hNe6 : countFin R ≠ 6 := by
    intro h6
    have hB : countFin (fun i => !R i) = 10 := by omega
    rw [h6, hB] at hDensR
    omega
  have hNe10 : countFin R ≠ 10 := by
    intro h10
    have hB : countFin (fun i => !R i) = 6 := by omega
    rw [h10, hB] at hDensB
    omega
  have hSplit := countFin_16_split R
  have hEq := cutEdges_M_G1_eq R
  have ha  : countFin (fun x : Fin 7 => R ⟨x.val, by omega⟩) < 8 := Nat.lt_succ_of_le (countFin_le_n _)
  have hb1 : countFin (fun x : Fin 3 => R ⟨7 + x.val, by omega⟩) < 4 := Nat.lt_succ_of_le (countFin_le_n _)
  have hb2 : countFin (fun x : Fin 3 => R ⟨10 + x.val, by omega⟩) < 4 := Nat.lt_succ_of_le (countFin_le_n _)
  have hb3 : countFin (fun x : Fin 3 => R ⟨13 + x.val, by omega⟩) < 4 := Nat.lt_succ_of_le (countFin_le_n _)
  dsimp only at hEq
  generalize ha_eq  : countFin (fun x : Fin 7 => R ⟨x.val, by omega⟩) = a at hSplit hEq ha
  generalize hb1_eq : countFin (fun x : Fin 3 => R ⟨7 + x.val, by omega⟩) = b1 at hSplit hEq hb1
  generalize hb2_eq : countFin (fun x : Fin 3 => R ⟨10 + x.val, by omega⟩) = b2 at hSplit hEq hb2
  generalize hb3_eq : countFin (fun x : Fin 3 => R ⟨13 + x.val, by omega⟩) = b3 at hSplit hEq hb3
  have hlb := G1_cut_lower_bound ⟨a, ha⟩ ⟨b1, hb1⟩ ⟨b2, hb2⟩ ⟨b3, hb3⟩ (by dsimp only; omega)
  dsimp only at hlb
  omega

/-! ## Section 5: Theorem 3 — Disproof of Parametric Family P(k) at k = 1 and k = 2 -/

/-- Explicit 3 perfect matchings of `K_4` (k = 1, t = 0). -/
def M_K4_data : Fin 3 → Fin (2 * 1) → Nat × Nat
  | ⟨0, _⟩, ⟨0, _⟩ => (0, 1) | ⟨0, _⟩, ⟨1, _⟩ => (2, 3)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 2) | ⟨1, _⟩, ⟨1, _⟩ => (1, 3)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 3) | ⟨2, _⟩, ⟨1, _⟩ => (1, 2)

def M_K4 (j : Fin 3) (idx : Fin (2 * 1)) : Fin 4 × Fin 4 :=
  let p := M_K4_data j idx
  (⟨p.1 % 4, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 4, Nat.mod_lt _ (by omega)⟩)

private theorem M_K4_validFamily : validFamily 1 3 4 (familyOfMatchings M_K4) :=
  ⟨by decide, by decide, by decide⟩

private theorem M_K4_reg : ∀ i : Fin 4, totDeg M_K4 i = 3 := by decide

private theorem M_K4_simple : isSimpleMatchings M_K4 := ⟨by decide, by decide⟩

private theorem K4_cut_pos :
    ∀ R : Fin 4 → Bool, countFin R = 2 → 1 ≤ cutEdges M_K4 R := by
  intro R hR
  have h4 : ∀ (r0 r1 r2 r3 : Bool),
      let f : Fin 4 → Bool := fun i => match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3
      countFin f = 2 → 1 ≤ cutEdges M_K4 f := by decide
  have heq : R = fun i : Fin 4 => match i.val with
      | 0 => R ⟨0, by omega⟩ | 1 => R ⟨1, by omega⟩
      | 2 => R ⟨2, by omega⟩ | _ => R ⟨3, by omega⟩ := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  rw [heq] at hR ⊢
  exact h4 _ _ _ _ hR

/-- **Theorem 3a: Disproof of Parametric Family P(1) (block size 2, |S_i| <= 3, threshold <= 0).** -/
theorem mo93972_parametric_k1_disproof : ¬ MO93972_Parametric 1 := by
  intro hP1
  rcases hP1 3 4 (familyOfMatchings M_K4) M_K4_validFamily with ⟨c, hc⟩
  rcases universal_minority_degree_obstruction M_K4 M_K4_simple M_K4_reg (by omega) c hc with
    ⟨R, hBalR, hBalB, hCut, _, _⟩
  have hTot : countFin R + countFin (fun i => !R i) = 4 := countFin_add_not R
  have hR2 : countFin R = 2 := by omega
  have hpos := K4_cut_pos R hR2
  omega

/-- Explicit 5 perfect matchings of `G_2 = K_8 \ (K_3 ⊔ C_5)` (k = 2, t = 1). -/
def M_G2_data : Fin 5 → Fin (2 * 2) → Nat × Nat
  | ⟨0, _⟩, ⟨0, _⟩ => (0, 3) | ⟨0, _⟩, ⟨1, _⟩ => (1, 6) | ⟨0, _⟩, ⟨2, _⟩ => (2, 4) | ⟨0, _⟩, ⟨3, _⟩ => (5, 7)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 5) | ⟨1, _⟩, ⟨1, _⟩ => (1, 3) | ⟨1, _⟩, ⟨2, _⟩ => (2, 7) | ⟨1, _⟩, ⟨3, _⟩ => (4, 6)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 6) | ⟨2, _⟩, ⟨1, _⟩ => (1, 5) | ⟨2, _⟩, ⟨2, _⟩ => (2, 3) | ⟨2, _⟩, ⟨3, _⟩ => (4, 7)
  | ⟨3, _⟩, ⟨0, _⟩ => (0, 4) | ⟨3, _⟩, ⟨1, _⟩ => (1, 7) | ⟨3, _⟩, ⟨2, _⟩ => (2, 5) | ⟨3, _⟩, ⟨3, _⟩ => (3, 6)
  | ⟨4, _⟩, ⟨0, _⟩ => (0, 7) | ⟨4, _⟩, ⟨1, _⟩ => (1, 4) | ⟨4, _⟩, ⟨2, _⟩ => (2, 6) | ⟨4, _⟩, ⟨3, _⟩ => (3, 5)

def M_G2 (j : Fin 5) (idx : Fin (2 * 2)) : Fin 8 × Fin 8 :=
  let p := M_G2_data j idx
  (⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % 8, Nat.mod_lt _ (by omega)⟩)

private theorem M_G2_validFamily : validFamily 2 5 8 (familyOfMatchings M_G2) :=
  ⟨by decide, by decide, by decide⟩

private theorem M_G2_reg : ∀ i : Fin 8, totDeg M_G2 i = 5 := by decide

private theorem M_G2_simple : isSimpleMatchings M_G2 := ⟨by decide, by decide⟩

private theorem G2_cut_ge_10 :
    ∀ R : Fin 8 → Bool, countFin R = 4 → 10 ≤ cutEdges M_G2 R := by
  intro R hR
  have h8 : ∀ (r0 r1 r2 r3 r4 r5 r6 r7 : Bool),
      let f : Fin 8 → Bool := fun i => match i.val with
        | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3
        | 4 => r4 | 5 => r5 | 6 => r6 | _ => r7
      countFin f = 4 → 10 ≤ cutEdges M_G2 f := by decide
  have heq : R = fun i : Fin 8 => match i.val with
      | 0 => R ⟨0, by omega⟩ | 1 => R ⟨1, by omega⟩ | 2 => R ⟨2, by omega⟩ | 3 => R ⟨3, by omega⟩
      | 4 => R ⟨4, by omega⟩ | 5 => R ⟨5, by omega⟩ | 6 => R ⟨6, by omega⟩ | _ => R ⟨7, by omega⟩ := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  rw [heq] at hR ⊢
  exact h8 _ _ _ _ _ _ _ _ hR

/-- **Theorem 3b: Disproof of Parametric Family P(2) (block size 4, |S_i| <= 5, threshold <= 1).** -/
theorem mo93972_parametric_k2_disproof : ¬ MO93972_Parametric 2 := by
  intro hP2
  rcases hP2 5 8 (familyOfMatchings M_G2) M_G2_validFamily with ⟨c, hc⟩
  rcases universal_minority_degree_obstruction M_G2 M_G2_simple M_G2_reg (by omega) c hc with
    ⟨R, hBalR, hBalB, hCut, hDensR, hDensB⟩
  have hTot : countFin R + countFin (fun i => !R i) = 8 := countFin_add_not R
  have hNe3 : countFin R ≠ 3 := by
    intro h3
    have hB : countFin (fun i => !R i) = 5 := by omega
    rw [h3, hB] at hDensR
    omega
  have hNe5 : countFin R ≠ 5 := by
    intro h5
    have hB : countFin (fun i => !R i) = 3 := by omega
    rw [h5, hB] at hDensB
    omega
  have hR4 : countFin R = 4 := by omega
  have hlb := G2_cut_ge_10 R hR4
  omega

end MO93972

#print axioms MO93972.universal_minority_degree_obstruction
#print axioms MO93972.mo93972_stronger_disproof
#print axioms MO93972.mo93972_parametric_k1_disproof
#print axioms MO93972.mo93972_parametric_k2_disproof
