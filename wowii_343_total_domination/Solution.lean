module

/-!
# Proof of Written on the Wall II — Conjecture 343

Complete zero-Mathlib, zero-`sorry` Lean 4.36.0 proof of:
1. `annihilationNumber_ge_half`: $A(G) \ge \lfloor n/2 \rfloor$ for every finite simple graph $G$.
2. `nonpath_tree_two_mul_total_dom_le`: $2\gamma_t(T) \le n + c(T[D_2])$ for every non-path finite tree $T$.
3. `tree_total_dom_le_half_add_deg2_components`: $\gamma_t(T) \le \lfloor n/2 \rfloor + \lceil c(T[D_2])/2 \rceil$
   for every finite tree $T$ on $n > 2$ vertices.
4. `wowii_343`: Written on the Wall II (Graffiti.pc) Conjecture 343.

Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
-/

@[expose] public section

namespace WOWII343

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- The complement graph `Gᶜ` on `Fin n`. -/
def complement {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := if u = v then false else !(G.adj u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h', G.symm u v]
  irrefl u := by simp

/-- The degree of vertex `v` in `G`. -/
def degree {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Twice the number of edges of `G` (sum of all degrees). -/
def degreeSum {n : Nat} (G : SimpleGraph n) : Nat :=
  ((List.finRange n).map (degree G)).sum

/-- The number of undirected edges of `G`, equal to `degreeSum G / 2`. -/
def numEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  degreeSum G / 2

/-- Non-decreasing degree sequence of `G`. -/
def sortedDegrees {n : Nat} (G : SimpleGraph n) : List Nat :=
  ((List.finRange n).map (degree G)).mergeSort (· ≤ ·)

/-- Annihilation number `A(G)` (WOW-II Definition 89). -/
def annihilationNumber {n : Nat} (G : SimpleGraph n) : Nat :=
  let ds := sortedDegrees G
  let m := numEdges G
  ((List.range (n + 1)).filter (fun k => (ds.take k).sum ≤ m)).foldl Nat.max 0

/-- A walk in `G` is a nonempty list of vertices where consecutive vertices are adjacent. -/
def IsWalk {n : Nat} (G : SimpleGraph n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ IsWalk G (v :: rest)

/-- A graph `G` is connected if every pair of vertices is joined by a walk. -/
def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, ∃ w : List (Fin n), IsWalk G w ∧ w.head? = some u ∧ w.getLast? = some v

/-- A graph `G` is acyclic if it contains no simple cycle of length at least 3. -/
def IsAcyclic {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ (w : List (Fin n)) (u : Fin n),
    w.length ≥ 3 → w.Nodup → w.head? = some u →
    IsWalk G (w ++ [u]) → False

/-- A finite simple graph `G` on `Fin n` is a tree if it is connected and acyclic. -/
def IsTree {n : Nat} (G : SimpleGraph n) : Prop :=
  Connected G ∧ IsAcyclic G

/-- A subset `D : Fin n → Bool` is a total dominating set of `G` (WOW-II Definition 94). -/
def IsTotalDominatingSet {n : Nat} (G : SimpleGraph n) (D : Fin n → Bool) : Prop :=
  ∀ v : Fin n, ∃ u : Fin n, D u = true ∧ G.adj v u = true

/-- Cardinality of a Boolean subset `D : Fin n → Bool`. -/
def subsetCard {n : Nat} (D : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun v => D v)).length

/-- Reachability within the induced subgraph `G[D₂]` of degree-2 vertices. -/
def IsD2Walk {n : Nat} (G : SimpleGraph n) : List (Fin n) → Prop
  | [] => False
  | [u] => degree G u = 2
  | u :: v :: rest => degree G u = 2 ∧ G.adj u v = true ∧ IsD2Walk G (v :: rest)

/-- Two vertices `u, v` lie in the same connected component of `G[D₂]`. -/
def SameD2Component {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Prop :=
  ∃ w : List (Fin n), IsD2Walk G w ∧ w.head? = some u ∧ w.getLast? = some v

/-- `v` is the canonical (minimum-index) representative of its connected component in `G[D₂]`. -/
def IsD2CompRep {n : Nat} (G : SimpleGraph n) (v : Fin n) : Prop :=
  degree G v = 2 ∧ ∀ u : Fin n, SameD2Component G u v → v.val ≤ u.val

/-- Number of connected components of `G[D₂]` (WOW-II Definition 117). -/
noncomputable def deg2Components {n : Nat} (G : SimpleGraph n) : Nat :=
  letI := Classical.propDecidable
  ((List.finRange n).filter (fun v => decide (IsD2CompRep G v))).length

/-- Total domination number `γ_t(G)` (WOW-II Definition 94). -/
noncomputable def totalDominationNumber {n : Nat} (G : SimpleGraph n) : Nat :=
  letI := Classical.propDecidable
  ((List.range (n + 1)).filter
    (fun k => decide (∃ D : Fin n → Bool, IsTotalDominatingSet G D ∧ subsetCard D ≤ k))).headD n

/-! ### Section 1: Universal Annihilation Number Lower Bound `A(G) ≥ ⌊n/2⌋` -/

private theorem foldl_max_ge_init (L : List Nat) (init : Nat) :
    init ≤ L.foldl Nat.max init := by
  induction L generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init x) (ih (Nat.max init x))

private theorem foldl_max_ge_mem {L : List Nat} {x init : Nat} (hx : x ∈ L) :
    x ≤ L.foldl Nat.max init := by
  induction L generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hx with
    | inl hxy =>
      subst hxy
      exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init ys (Nat.max init x))
    | inr hxs =>
      exact ih hxs

private theorem list_sum_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih₁ ih₂ => omega

private theorem filter_split_count {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter p).length =
      (l.filter (fun x => p x && q x)).length +
      (l.filter (fun x => p x && !q x)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih] <;> omega

private theorem sum_filter_comm {α β : Type} (l₁ : List α) (l₂ : List β) (p : α → β → Bool) :
    (l₁.map (fun a => (l₂.filter (fun b => p a b)).length)).sum =
    (l₂.map (fun b => (l₁.filter (fun a => p a b)).length)).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    induction l₂ with
    | nil => rfl
    | cons _ _ ih2 => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih2
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction l₂ with
    | nil => simp
    | cons b bs ih2 =>
      cases h : p a b <;> simp [List.filter_cons, List.map_cons, List.sum_cons, h] at ih2 ⊢ <;> omega

private theorem degreeSum_even {n : Nat} (G : SimpleGraph n) :
    degreeSum G % 2 = 0 := by
  unfold degreeSum degree
  have hsplit :
      ((List.finRange n).map (fun v => ((List.finRange n).filter (fun u => G.adj v u)).length)).sum =
      ((List.finRange n).map (fun v => ((List.finRange n).filter (fun u => G.adj v u && decide (v.val < u.val))).length)).sum +
      ((List.finRange n).map (fun v => ((List.finRange n).filter (fun u => G.adj v u && !decide (v.val < u.val))).length)).sum := by
    have hmap : ∀ l : List (Fin n),
        (l.map (fun v => ((List.finRange n).filter (fun u => G.adj v u)).length)).sum =
        (l.map (fun v => ((List.finRange n).filter (fun u => G.adj v u && decide (v.val < u.val))).length)).sum +
        (l.map (fun v => ((List.finRange n).filter (fun u => G.adj v u && !decide (v.val < u.val))).length)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hf := filter_split_count (fun u => G.adj x u) (fun u => decide (x.val < u.val)) (List.finRange n)
        omega
    exact hmap (List.finRange n)
  have hsym :
      ((List.finRange n).map (fun v => ((List.finRange n).filter (fun u => G.adj v u && !decide (v.val < u.val))).length)).sum =
      ((List.finRange n).map (fun v => ((List.finRange n).filter (fun u => G.adj v u && decide (v.val < u.val))).length)).sum := by
    rw [sum_filter_comm]
    congr 1
    apply List.map_congr_left
    intro u _
    congr 1
    apply List.filter_congr
    intro v _
    rw [G.symm v u]
    by_cases hAdj : G.adj u v = true
    · have hne : u ≠ v := by
        intro heq; subst heq; rw [G.irrefl] at hAdj; cases hAdj
      have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hlt : u.val < v.val
      · have hnot : ¬(v.val < u.val) := by omega
        simp [hAdj, hlt, hnot]
      · have hgt : v.val < u.val := by omega
        simp [hAdj, hlt, hgt]
    · have hAdjF : G.adj u v = false := Bool.eq_false_iff.mpr hAdj
      simp [hAdjF]
  omega

private theorem sum_take_le_sum_drop_take_of_pairwise {L : List Nat}
    (hsort : L.Pairwise (· ≤ ·)) {k : Nat} (hk : 2 * k ≤ L.length) :
    (L.take k).sum ≤ ((L.drop k).take k).sum := by
  have hlen1 : (L.take k).length = k := List.length_take_of_le (by omega)
  have hlen2 : ((L.drop k).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  -- Compare elementwise: for i < k, L[i] ≤ L[k + i]
  suffices h : ∀ (l₁ l₂ : List Nat), l₁.length = l₂.length →
      (∀ (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] ≤ l₂[i]) →
      l₁.sum ≤ l₂.sum by
    apply h (L.take k) ((L.drop k).take k) (by omega)
    intro i h1 h2
    have hi : i < k := by omega
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    have hlt : i < k + i := by omega
    have hki : k + i < L.length := by omega
    exact List.pairwise_iff_getElem.mp hsort i (k + i) (by omega) hki hlt
  intro l₁ l₂ hlen hle
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.sum_cons]
      have hab : a ≤ b := hle 0 (by simp) (by simp)
      have htail : as.sum ≤ bs.sum := ih bs (by simp at hlen; exact hlen) (fun i h1 h2 =>
        hle (i + 1) (by simp; exact h1) (by simp; exact h2))
      omega

private theorem two_mul_take_half_le_sum {L : List Nat} (hsort : L.Pairwise (· ≤ ·)) :
    2 * (L.take (L.length / 2)).sum ≤ L.sum := by
  let k := L.length / 2
  have hk : 2 * k ≤ L.length := by omega
  have h1 := sum_take_le_sum_drop_take_of_pairwise hsort hk
  have h2 : (L.take k).sum + ((L.drop k).take k).sum ≤ L.sum := by
    have hsplit1 : L.sum = (L.take k).sum + (L.drop k).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hsplit2 : (L.drop k).sum = ((L.drop k).take k).sum + ((L.drop k).drop k).sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega
  change 2 * (L.take k).sum ≤ L.sum
  omega

theorem annihilationNumber_ge_half {n : Nat} (G : SimpleGraph n) :
    n / 2 ≤ annihilationNumber G := by
  unfold annihilationNumber
  let ds := sortedDegrees G
  let m := numEdges G
  have hperm : ds.Perm ((List.finRange n).map (degree G)) := List.mergeSort_perm _ _
  have hlen : ds.length = n := by
    rw [hperm.length_eq, List.length_map, List.length_finRange]
  have hsum : ds.sum = degreeSum G := list_sum_perm hperm
  have heven : degreeSum G % 2 = 0 := degreeSum_even G
  have h2m : ds.sum = 2 * m := by
    change ds.sum = 2 * (degreeSum G / 2)
    omega
  have hsort : ds.Pairwise (· ≤ ·) := by
    have hpair := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (l := (List.finRange n).map (degree G))
      (by intro a b c hab hbc; exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by intro a b; by_cases h : a ≤ b; exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true h)); exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (by omega))))
    exact hpair.imp (by intro a b h; exact of_decide_eq_true h)
  have hhalf := two_mul_take_half_le_sum hsort
  rw [hlen, h2m] at hhalf
  have hle : (ds.take (n / 2)).sum ≤ m := by omega
  have hmem : n / 2 ∈ (List.range (n + 1)).filter (fun k => decide ((ds.take k).sum ≤ m)) := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    simp [hle]
  exact foldl_max_ge_mem hmem

/-! ### Section 2: Upper Bound Helper for `totalDominationNumber` -/

private theorem headD_filter_range_le {n k : Nat} (p : Nat → Bool)
    (hk : k ≤ n) (hpk : p k = true) :
    ((List.range (n + 1)).filter p).headD n ≤ k := by
  have hmem : k ∈ (List.range (n + 1)).filter p := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (by omega), hpk⟩
  have hsorted : ((List.range (n + 1)).filter p).Pairwise (· ≤ ·) := by
    apply List.Pairwise.filter
    exact (List.pairwise_lt_range).imp (fun h => Nat.le_of_lt h)
  cases hf : (List.range (n + 1)).filter p with
  | nil => rw [hf] at hmem; simp at hmem
  | cons a as =>
    simp only [List.headD_cons]
    rw [hf] at hmem hsorted
    cases List.mem_cons.mp hmem with
    | inl hka => omega
    | inr hkas => exact (List.pairwise_cons.mp hsorted).1 k hkas

private theorem totalDominationNumber_le_of_exists {n k : Nat} (G : SimpleGraph n)
    (D : Fin n → Bool) (hdom : IsTotalDominatingSet G D) (hcard : subsetCard D ≤ k) :
    totalDominationNumber G ≤ k := by
  by_cases hkn : k ≤ n
  · unfold totalDominationNumber
    letI := Classical.propDecidable
    apply headD_filter_range_le _ hkn
    exact decide_eq_true ⟨D, hdom, hcard⟩
  · -- If k > n, totalDominationNumber G ≤ n < k
    have hcard_le_n : subsetCard D ≤ n := by
      unfold subsetCard
      have h := List.length_filter_le (fun v => D v) (List.finRange n)
      rw [List.length_finRange] at h
      exact h
    unfold totalDominationNumber
    letI := Classical.propDecidable
    have hle := headD_filter_range_le
      (fun m => decide (∃ D' : Fin n → Bool, IsTotalDominatingSet G D' ∧ subsetCard D' ≤ m))
      (Nat.le_refl n) (decide_eq_true ⟨D, hdom, hcard_le_n⟩)
    exact Nat.le_trans hle (Nat.le_of_lt (Nat.lt_of_not_ge hkn))

/-! ### Section 3: Tree Path Uniqueness, Depth, Parent, and Children -/

private theorem getLast?_append_of_ne_nil' {α : Type} (l₁ : List α) {l₂ : List α} (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    have hne : as ++ l₂ ≠ [] := by
      intro heq
      have := List.append_eq_nil_iff.mp heq
      exact h this.2
    simp only [List.cons_append]
    cases h' : as ++ l₂ with
    | nil => exact False.elim (hne h')
    | cons b bs =>
      rw [List.getLast?_cons_cons, ← h']
      exact ih

private theorem head?_append_of_ne_nil' {α : Type} {l₁ : List α} (l₂ : List α) (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := by
  cases l₁ with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

private theorem dropLast_append_getLast' {α : Type} {l : List α} (h : l ≠ []) :
    l.dropLast ++ [l.getLast h] = l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [List.dropLast_cons_cons, List.getLast_cons (List.cons_ne_nil b bs), List.cons_append]
      exact congrArg (a :: ·) (ih (List.cons_ne_nil b bs))

private theorem nodup_singleton' {α : Type} (a : α) : [a].Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

private theorem nodup_reverse' {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.reverse_cons, List.nodup_append]
    have ha : a ∉ as := (List.nodup_cons.mp h).1
    have has : as.Nodup := (List.nodup_cons.mp h).2
    refine ⟨ih has, nodup_singleton' a, fun x hx y hy => ?_⟩
    simp at hy; subst hy
    intro heq; subst heq
    exact ha (List.mem_reverse.mp hx)

private theorem isWalk_append_overlap {n : Nat} {G : SimpleGraph n} {p q : List (Fin n)} {x : Fin n}
    (h1 : IsWalk G (p ++ [x])) (h2 : IsWalk G (x :: q)) :
    IsWalk G (p ++ x :: q) := by
  induction p with
  | nil => exact h2
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h1 ⊢
      exact ⟨h1.1, h2⟩
    | cons b bs =>
      simp only [List.cons_append] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

private theorem isWalk_prefix {n : Nat} {G : SimpleGraph n} {p q : List (Fin n)} {x : Fin n}
    (h : IsWalk G (p ++ x :: q)) : IsWalk G (p ++ [x]) := by
  induction p with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h ⊢
      exact ⟨h.1, trivial⟩
    | cons b bs =>
      simp only [List.cons_append] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem isWalk_suffix {n : Nat} {G : SimpleGraph n} {p q : List (Fin n)} {x : Fin n}
    (h : IsWalk G (p ++ x :: q)) : IsWalk G (x :: q) := by
  induction p with
  | nil => exact h
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h
      exact h.2
    | cons b bs =>
      simp only [List.cons_append] at h
      exact ih h.2

private theorem isWalk_reverse {n : Nat} {G : SimpleGraph n} {w : List (Fin n)}
    (h : IsWalk G w) : IsWalk G w.reverse := by
  induction w with
  | nil => exact False.elim h
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      have h1 : G.adj a b = true := h.1
      have h2 : IsWalk G (b :: bs).reverse := ih h.2
      simp only [List.reverse_cons] at h2 ⊢
      have hgl : bs.reverse ++ [b] ++ [a] = bs.reverse ++ b :: [a] := by simp
      rw [hgl]
      exact isWalk_append_overlap h2 ⟨by rw [G.symm]; exact h1, trivial⟩

private theorem not_nodup_split {α : Type} [DecidableEq α] {l : List α} (h : ¬ l.Nodup) :
    ∃ p m q x, l = p ++ x :: m ++ x :: q := by
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons a as ih =>
    by_cases hmem : a ∈ as
    · rcases List.mem_iff_append.mp hmem with ⟨m, q, rfl⟩
      exact ⟨[], m, q, a, by simp⟩
    · have hnot : ¬ as.Nodup := fun has => h (List.nodup_cons.mpr ⟨hmem, has⟩)
      rcases ih hnot with ⟨p, m, q, x, rfl⟩
      exact ⟨a :: p, m, q, x, by simp⟩

private theorem head_append_of_cons_eq {α : Type} {p : List α} {x : α} {q₁ q₂ : List α} :
    (p ++ x :: q₁).head? = (p ++ x :: q₂).head? := by
  cases p <;> simp

private theorem getLast_append_of_eq {α : Type} {p₁ p₂ : List α} {x : α} {q : List α} :
    (p₁ ++ x :: q).getLast? = (p₂ ++ x :: q).getLast? := by
  rw [getLast?_append_of_ne_nil' p₁ (List.cons_ne_nil x q),
      getLast?_append_of_ne_nil' p₂ (List.cons_ne_nil x q)]

private theorem exists_nodup_walk {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : List (Fin n)) (hw : IsWalk G w) (hh : w.head? = some u) (hl : w.getLast? = some v) :
    ∃ w' : List (Fin n), IsWalk G w' ∧ w'.Nodup ∧ w'.head? = some u ∧ w'.getLast? = some v := by
  suffices ∀ k (w : List (Fin n)), w.length ≤ k →
      IsWalk G w → w.head? = some u → w.getLast? = some v →
      ∃ w' : List (Fin n), IsWalk G w' ∧ w'.Nodup ∧ w'.head? = some u ∧ w'.getLast? = some v from
    this w.length w (Nat.le_refl _) hw hh hl
  intro k
  induction k with
  | zero =>
    intro w hlen hw _ _
    cases w with
    | nil => exact False.elim hw
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro w hlen hw hh hl
    by_cases hnd : w.Nodup
    · exact ⟨w, hw, hnd, hh, hl⟩
    · rcases not_nodup_split hnd with ⟨p, m, q, x, rfl⟩
      have h1 : IsWalk G (p ++ [x]) := by
        have hrew : p ++ x :: m ++ x :: q = p ++ x :: (m ++ x :: q) := by simp
        rw [hrew] at hw
        exact isWalk_prefix hw
      have h2 : IsWalk G (x :: q) := by
        have hmid : p ++ x :: m ++ x :: q = (p ++ x :: m) ++ x :: q := by simp
        rw [hmid] at hw
        exact isWalk_suffix hw
      have hw' : IsWalk G (p ++ x :: q) := isWalk_append_overlap h1 h2
      have hh' : (p ++ x :: q).head? = some u := by
        have hrew : p ++ x :: m ++ x :: q = p ++ x :: (m ++ x :: q) := by simp
        rw [hrew] at hh
        rw [← hh]
        exact head_append_of_cons_eq
      have hl' : (p ++ x :: q).getLast? = some v := by
        have hrew : p ++ x :: m ++ x :: q = (p ++ x :: m) ++ x :: q := by simp
        rw [hrew] at hl
        rw [← hl]
        exact getLast_append_of_eq
      have hlen' : (p ++ x :: q).length ≤ k := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      exact ih (p ++ x :: q) hlen' hw' hh' hl'

private theorem first_common {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hex : ∃ x, x ∈ l₁ ∧ x ∈ l₂) :
    ∃ p x q, l₁ = p ++ x :: q ∧ x ∈ l₂ ∧ ∀ y ∈ p, y ∉ l₂ := by
  induction l₁ with
  | nil => rcases hex with ⟨x, hx, _⟩; simp at hx
  | cons a as ih =>
    by_cases ha : a ∈ l₂
    · exact ⟨[], a, as, rfl, ha, by intro y hy; simp at hy⟩
    · have hex' : ∃ x, x ∈ as ∧ x ∈ l₂ := by
        rcases hex with ⟨x, hx1, hx2⟩
        cases List.mem_cons.mp hx1 with
        | inl hxa => subst hxa; exact False.elim (ha hx2)
        | inr hxs => exact ⟨x, hxs, hx2⟩
      rcases ih hex' with ⟨p, x, q, rfl, hxl2, hdisj⟩
      refine ⟨a :: p, x, q, rfl, hxl2, ?_⟩
      intro y hy
      cases List.mem_cons.mp hy with
      | inl hya => subst hya; exact ha
      | inr hyp => exact hdisj y hyp

private theorem mem_of_getLast?_eq_some {α : Type} {l : List α} {x : α}
    (h : l.getLast? = some x) : x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    cases as with
    | nil => simp at h; subst h; simp
    | cons b bs =>
      have h' : (b :: bs).getLast? = some x := by simpa using h
      exact List.mem_cons_of_mem a (ih h')

private theorem nodup_walk_unique {n : Nat} {G : SimpleGraph n} (hAc : IsAcyclic G)
    {u v : Fin n} {w₁ w₂ : List (Fin n)}
    (hw₁ : IsWalk G w₁) (hnd₁ : w₁.Nodup) (hh₁ : w₁.head? = some u) (hl₁ : w₁.getLast? = some v)
    (hw₂ : IsWalk G w₂) (hnd₂ : w₂.Nodup) (hh₂ : w₂.head? = some u) (hl₂ : w₂.getLast? = some v) :
    w₁ = w₂ := by
  induction w₁ generalizing u w₂ with
  | nil => exact False.elim hw₁
  | cons a as ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh₁
    cases hh₁
    cases w₂ with
    | nil => exact False.elim hw₂
    | cons a₂ bs =>
      simp only [List.head?_cons, Option.some.injEq] at hh₂
      cases hh₂
      cases as with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl₁
        cases hl₁
        cases bs with
        | nil => rfl
        | cons b bs' =>
          have hmem : v ∈ b :: bs' := mem_of_getLast?_eq_some (by simpa using hl₂)
          exact False.elim ((List.nodup_cons.mp hnd₂).1 hmem)
      | cons b r₁ =>
        cases bs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl₂
          cases hl₂
          have hmem : v ∈ b :: r₁ := mem_of_getLast?_eq_some (by simpa using hl₁)
          exact False.elim ((List.nodup_cons.mp hnd₁).1 hmem)
        | cons c r₂ =>
          by_cases hbc : b = c
          · cases hbc
            have htail := ih hw₁.2 (List.nodup_cons.mp hnd₁).2 rfl (by simpa using hl₁)
              hw₂.2 (List.nodup_cons.mp hnd₂).2 rfl (by simpa using hl₂)
            rw [htail]
          · have hv1 : v ∈ b :: r₁ := mem_of_getLast?_eq_some (by simpa using hl₁)
            have hv2 : v ∈ c :: r₂ := mem_of_getLast?_eq_some (by simpa using hl₂)
            rcases first_common ⟨v, hv1, hv2⟩ with ⟨p₁, x, q₁, hsplit1, hxl2, hdisj⟩
            rcases List.mem_iff_append.mp hxl2 with ⟨p₂, q₂, hsplit2⟩
            let cyc := a :: (p₁ ++ x :: p₂.reverse)
            have hlen_ge : cyc.length ≥ 3 := by
              have hnotboth : ¬(p₁ = [] ∧ p₂ = []) := by
                rintro ⟨hp1, hp2⟩
                rw [hp1] at hsplit1; rw [hp2] at hsplit2
                simp at hsplit1 hsplit2
                exact hbc (hsplit1.1.trans hsplit2.1.symm)
              have hsum : p₁.length + p₂.length ≥ 1 := by
                cases p₁ with
                | nil =>
                  cases p₂ with
                  | nil => exact False.elim (hnotboth ⟨rfl, rfl⟩)
                  | cons _ _ => simp
                | cons _ _ => simp; omega
              simp only [cyc, List.length_cons, List.length_append, List.length_reverse]
              omega
            have ha_not1 : a ∉ b :: r₁ := (List.nodup_cons.mp hnd₁).1
            have ha_not2 : a ∉ c :: r₂ := (List.nodup_cons.mp hnd₂).1
            have hnd_r1 : (b :: r₁).Nodup := (List.nodup_cons.mp hnd₁).2
            have hnd_r2 : (c :: r₂).Nodup := (List.nodup_cons.mp hnd₂).2
            rw [hsplit1] at ha_not1 hnd_r1
            rw [hsplit2] at ha_not2 hnd_r2
            have hcyc_nd : cyc.Nodup := by
              rw [List.nodup_cons]
              refine ⟨?_, ?_⟩
              · intro hmem
                simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hmem
                rcases hmem with hp1 | rfl | hp2
                · exact ha_not1 (List.mem_append_left _ hp1)
                · exact ha_not1 (List.mem_append_right _ (List.mem_cons_self ..))
                · exact ha_not2 (List.mem_append_left _ hp2)
              · rw [List.nodup_append]
                have hnd_p1 : p₁.Nodup := (List.nodup_append.mp hnd_r1).1
                have hnd_p2 : p₂.Nodup := (List.nodup_append.mp hnd_r2).1
                have hx_not_p2 : x ∉ p₂ := by
                  intro hxp2
                  exact (List.nodup_append.mp hnd_r2).2.2 x hxp2 x (List.mem_cons_self ..) rfl
                refine ⟨hnd_p1, ?_, ?_⟩
                · rw [List.nodup_cons]
                  exact ⟨by simpa using hx_not_p2, nodup_reverse' hnd_p2⟩
                · intro y hyp1 z hz
                  simp only [List.mem_cons, List.mem_reverse] at hz
                  rcases hz with hzx | hzp2
                  · subst hzx
                    exact (List.nodup_append.mp hnd_r1).2.2 y hyp1 z (List.mem_cons_self ..)
                  · intro heq; subst heq
                    exact hdisj y hyp1 (by rw [hsplit2]; exact List.mem_append_left _ hzp2)
            have hcyc_walk : IsWalk G (cyc ++ [a]) := by
              have hw1' : IsWalk G ((a :: p₁) ++ x :: q₁) := by
                simpa [hsplit1] using hw₁
              have hw1_pref : IsWalk G ((a :: p₁) ++ [x]) := isWalk_prefix hw1'
              have hw2' : IsWalk G ((a :: p₂) ++ x :: q₂) := by
                simpa [hsplit2] using hw₂
              have hw2_pref : IsWalk G ((a :: p₂) ++ [x]) := isWalk_prefix hw2'
              have hw2_rev : IsWalk G (x :: (p₂.reverse ++ [a])) := by
                have hrev := isWalk_reverse hw2_pref
                simpa [List.reverse_append, List.reverse_cons] using hrev
              have heq : cyc ++ [a] = (a :: p₁) ++ x :: (p₂.reverse ++ [a]) := by
                simp [cyc, List.append_assoc]
              rw [heq]
              exact isWalk_append_overlap hw1_pref hw2_rev
            exact False.elim (hAc cyc a hlen_ge hcyc_nd rfl hcyc_walk)

private theorem exists_unique_nodup_walk {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r v : Fin n) :
    ∃ w : List (Fin n), IsWalk G w ∧ w.Nodup ∧ w.head? = some r ∧ w.getLast? = some v := by
  rcases hT.1 r v with ⟨w, hw, hh, hl⟩
  exact exists_nodup_walk w hw hh hl

private noncomputable def pathFrom {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r v : Fin n) : List (Fin n) :=
  Classical.choose (exists_unique_nodup_walk hT r v)

private theorem pathFrom_spec {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r v : Fin n) :
    IsWalk G (pathFrom G hT r v) ∧ (pathFrom G hT r v).Nodup ∧
    (pathFrom G hT r v).head? = some r ∧ (pathFrom G hT r v).getLast? = some v :=
  Classical.choose_spec (exists_unique_nodup_walk hT r v)

private theorem pathFrom_eq {n : Nat} {G : SimpleGraph n} (hT : IsTree G) {r v : Fin n}
    {w : List (Fin n)} (hw : IsWalk G w) (hnd : w.Nodup)
    (hh : w.head? = some r) (hl : w.getLast? = some v) :
    pathFrom G hT r v = w := by
  have hs := pathFrom_spec hT r v
  exact nodup_walk_unique hT.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hw hnd hh hl

private theorem pathFrom_self {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r : Fin n) :
    pathFrom G hT r r = [r] :=
  pathFrom_eq hT trivial (nodup_singleton' r) rfl rfl

private noncomputable def depth {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r v : Fin n) : Nat :=
  (pathFrom G hT r v).length - 1

private theorem pathFrom_length_pos {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r v : Fin n) :
    1 ≤ (pathFrom G hT r v).length := by
  have hs := pathFrom_spec hT r v
  cases h : pathFrom G hT r v with
  | nil => rw [h] at hs; exact False.elim hs.1
  | cons _ _ => simp

private theorem nodup_fin_length_le {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) :
    l.length ≤ n := by
  have hsub : ∀ x ∈ l, x ∈ List.finRange n := fun x _ => List.mem_finRange x
  have hle : l.length ≤ (List.finRange n).length := by
    suffices ∀ (a b : List (Fin n)), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length from
      this l (List.finRange n) hnd hsub
    intro a
    induction a with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
      intro b hnd_a hsub_a
      have hx_b : x ∈ b := hsub_a x (List.mem_cons_self ..)
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd_a).2
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd_a).1
      have hsub_xs : ∀ y ∈ xs, y ∈ b.erase x := by
        intro y hy
        have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsub_a y (List.mem_cons_of_mem x hy))
      have hih := ih (b.erase x) hnd_xs hsub_xs
      have herase : (b.erase x).length + 1 = b.length := by
        have := List.length_erase_of_mem hx_b
        have hpos : 0 < b.length := List.length_pos_of_mem hx_b
        omega
      simp only [List.length_cons]
      omega
  rw [List.length_finRange] at hle
  exact hle

private theorem depth_lt_n {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r v : Fin n) :
    depth G hT r v < n := by
  have h1 := pathFrom_length_pos hT r v
  have h2 := nodup_fin_length_le (pathFrom_spec hT r v).2.1
  unfold depth
  omega

private theorem pathFrom_adj_cases {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r u v : Fin n) (hadj : G.adj u v = true) :
    pathFrom G hT r v = pathFrom G hT r u ++ [v] ∨
    pathFrom G hT r u = pathFrom G hT r v ++ [u] := by
  have hsu := pathFrom_spec hT r u
  by_cases hv : v ∈ pathFrom G hT r u
  · rcases List.mem_iff_append.mp hv with ⟨p, q, hsplit⟩
    have hw_pref : IsWalk G (p ++ [v]) := by
      rw [hsplit] at hsu; exact isWalk_prefix hsu.1
    have hnd_pref : (p ++ [v]).Nodup := by
      have hnd := hsu.2.1; rw [hsplit] at hnd
      have h1 := (List.nodup_append.mp hnd).1
      have h2 := (List.nodup_append.mp hnd).2.2
      rw [List.nodup_append]
      exact ⟨h1, nodup_singleton' v, fun a ha b hb => by
        simp at hb; rw [hb]; exact h2 a ha v (List.mem_cons_self ..)⟩
    have hh_pref : (p ++ [v]).head? = some r := by
      have hh := hsu.2.2.1; rw [hsplit] at hh
      rw [← hh]; exact head_append_of_cons_eq
    have hpv : pathFrom G hT r v = p ++ [v] :=
      pathFrom_eq hT hw_pref hnd_pref hh_pref (by simp)
    cases q with
    | nil =>
      have hlast := hsu.2.2.2; rw [hsplit] at hlast
      simp at hlast; subst hlast
      rw [G.irrefl] at hadj; cases hadj
    | cons w ws =>
      cases ws with
      | nil =>
        have hlast := hsu.2.2.2; rw [hsplit] at hlast
        simp at hlast; subst hlast
        right
        rw [hsplit, hpv]
        simp
      | cons w2 ws2 =>
        let cyc := v :: w :: w2 :: ws2
        have hlen : cyc.length ≥ 3 := by simp [cyc]
        have hnd_cyc : cyc.Nodup := by
          have hnd := hsu.2.1; rw [hsplit] at hnd
          exact (List.nodup_append.mp hnd).2.1
        have hw_cyc : IsWalk G (cyc ++ [v]) := by
          have hw_suf : IsWalk G cyc := by
            rw [hsplit] at hsu; exact isWalk_suffix hsu.1
          have hlast_cyc : cyc.getLast? = some u := by
            have hlast := hsu.2.2.2; rw [hsplit] at hlast
            have heq : p ++ v :: w :: w2 :: ws2 = p ++ cyc := rfl
            rw [heq, getLast?_append_of_ne_nil' p (List.cons_ne_nil _ _)] at hlast
            exact hlast
          have hcyc_split : ∃ pref, cyc = pref ++ [u] := by
            have hne : cyc ≠ [] := List.cons_ne_nil _ _
            have hdl : cyc.dropLast ++ [cyc.getLast hne] = cyc := dropLast_append_getLast' hne
            have hgl : cyc.getLast hne = u := by
              rw [List.getLast?_eq_some_getLast hne] at hlast_cyc
              exact Option.some.inj hlast_cyc
            exact ⟨cyc.dropLast, by rw [← hgl, hdl]⟩
          rcases hcyc_split with ⟨pref, hpref⟩
          rw [hpref] at hw_suf ⊢
          have heq : pref ++ [u] ++ [v] = pref ++ u :: [v] := by simp
          rw [heq]
          exact isWalk_append_overlap hw_suf ⟨hadj, trivial⟩
        exact False.elim (hT.2 cyc v hlen hnd_cyc rfl hw_cyc)
  · left
    have hne : pathFrom G hT r u ≠ [] := by
      intro h; rw [h] at hsu; exact False.elim hsu.1
    have hdl := dropLast_append_getLast' hne
    have hgl : (pathFrom G hT r u).getLast hne = u := by
      have hl := hsu.2.2.2
      rw [List.getLast?_eq_some_getLast hne] at hl
      exact Option.some.inj hl
    rw [hgl] at hdl
    have hw_ext : IsWalk G (pathFrom G hT r u ++ [v]) := by
      have heq : pathFrom G hT r u ++ [v] = (pathFrom G hT r u).dropLast ++ u :: [v] := by
        simpa [List.append_assoc] using congrArg (· ++ [v]) hdl.symm
      rw [heq]
      apply isWalk_append_overlap
      · rw [hdl]; exact hsu.1
      · exact ⟨hadj, trivial⟩
    have hnd_ext : (pathFrom G hT r u ++ [v]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hsu.2.1, nodup_singleton' v, fun a ha b hb => by
        simp at hb; rw [hb]; intro heq; subst heq; exact hv ha⟩
    have hh_ext : (pathFrom G hT r u ++ [v]).head? = some r := by
      rw [head?_append_of_ne_nil' _ hne]; exact hsu.2.2.1
    exact pathFrom_eq hT hw_ext hnd_ext hh_ext (by simp)

private noncomputable def isChild {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u v : Fin n) : Bool :=
  G.adj u v && decide (depth G hT r v = depth G hT r u + 1)

private theorem isChild_iff_pathFrom {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r u v : Fin n) :
    isChild G hT r u v = true ↔ pathFrom G hT r v = pathFrom G hT r u ++ [v] := by
  constructor
  · intro h
    unfold isChild at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases pathFrom_adj_cases hT r u v h.1 with heq | heq
    · exact heq
    · exfalso
      have hd : depth G hT r u = depth G hT r v + 1 := by
        unfold depth
        have h1 := pathFrom_length_pos hT r v
        rw [heq, List.length_append, List.length_singleton]
        omega
      omega
  · intro heq
    have hs := pathFrom_spec hT r v
    have hsu := pathFrom_spec hT r u
    have hne : pathFrom G hT r u ≠ [] := by
      intro h; rw [h] at hsu; exact False.elim hsu.1
    have hdl := dropLast_append_getLast' hne
    have hgl : (pathFrom G hT r u).getLast hne = u := by
      have hl := hsu.2.2.2
      rw [List.getLast?_eq_some_getLast hne] at hl
      exact Option.some.inj hl
    have hadj : G.adj u v = true := by
      have hw := hs.1
      rw [heq, ← hdl, hgl] at hw
      have hw' : IsWalk G ((pathFrom G hT r u).dropLast ++ u :: [v]) := by
        simpa [List.append_assoc] using hw
      exact (isWalk_suffix hw').1
    have hd : depth G hT r v = depth G hT r u + 1 := by
      unfold depth
      have h1 := pathFrom_length_pos hT r u
      rw [heq, List.length_append, List.length_singleton]
      omega
    unfold isChild
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadj, hd⟩

private theorem exists_parent {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r v : Fin n) (hne : v ≠ r) :
    ∃ p : Fin n, isChild G hT r p v = true := by
  have hs := pathFrom_spec hT r v
  have hlen : 2 ≤ (pathFrom G hT r v).length := by
    cases h : pathFrom G hT r v with
    | nil => rw [h] at hs; exact False.elim hs.1
    | cons a as =>
      cases as with
      | nil =>
        have hh := hs.2.2.1; rw [h] at hh; simp at hh
        have hl := hs.2.2.2; rw [h] at hl; simp at hl
        exact False.elim (hne (hl.symm.trans hh))
      | cons _ _ => simp
  have hne_l : pathFrom G hT r v ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  have hdl := dropLast_append_getLast' hne_l
  have hgl : (pathFrom G hT r v).getLast hne_l = v := by
    have hl := hs.2.2.2
    rw [List.getLast?_eq_some_getLast hne_l] at hl
    exact Option.some.inj hl
  have hpref_ne : (pathFrom G hT r v).dropLast ≠ [] := by
    intro h
    have := List.length_dropLast (xs := pathFrom G hT r v)
    rw [h] at this; simp at this; omega
  let p := (pathFrom G hT r v).dropLast.getLast hpref_ne
  have hpref_walk : IsWalk G (pathFrom G hT r v).dropLast := by
    have hw := hs.1
    rw [← hdl, hgl] at hw
    have hdl2 := dropLast_append_getLast' hpref_ne
    have hrew : (pathFrom G hT r v).dropLast ++ [v] =
        (pathFrom G hT r v).dropLast.dropLast ++ p :: [v] := by
      simpa [p, List.append_assoc] using congrArg (· ++ [v]) hdl2.symm
    rw [hrew] at hw
    have hp := isWalk_prefix hw
    simpa [p, hdl2] using hp
  have hpref_nd : (pathFrom G hT r v).dropLast.Nodup := by
    have hnd := hs.2.1
    rw [← hdl] at hnd
    exact (List.nodup_append.mp hnd).1
  have hpref_head : (pathFrom G hT r v).dropLast.head? = some r := by
    have hh := hs.2.2.1
    rw [← hdl, head?_append_of_ne_nil' _ hpref_ne] at hh
    exact hh
  have hpref_last : (pathFrom G hT r v).dropLast.getLast? = some p := by
    exact List.getLast?_eq_some_getLast hpref_ne
  have hp_eq : pathFrom G hT r p = (pathFrom G hT r v).dropLast :=
    pathFrom_eq hT hpref_walk hpref_nd hpref_head hpref_last
  refine ⟨p, (isChild_iff_pathFrom hT r p v).mpr ?_⟩
  rw [hgl] at hdl
  rw [hp_eq, hdl]

private theorem parent_unique {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r p₁ p₂ v : Fin n} (h1 : isChild G hT r p₁ v = true) (h2 : isChild G hT r p₂ v = true) :
    p₁ = p₂ := by
  have e1 := (isChild_iff_pathFrom hT r p₁ v).mp h1
  have e2 := (isChild_iff_pathFrom hT r p₂ v).mp h2
  have heq : pathFrom G hT r p₁ = pathFrom G hT r p₂ :=
    List.append_inj_left' (e1.symm.trans e2) rfl
  have hl1 := (pathFrom_spec hT r p₁).2.2.2
  have hl2 := (pathFrom_spec hT r p₂).2.2.2
  rw [heq] at hl1
  exact Option.some.inj (hl1.symm.trans hl2)

private noncomputable def children {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun v => isChild G hT r u v)

private theorem degree_root_eq_children_length {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) :
    degree G r = (children G hT r r).length := by
  unfold degree children
  congr 1
  apply List.filter_congr
  intro v _
  by_cases hadj : G.adj r v = true
  · have hcases := pathFrom_adj_cases hT r r v hadj
    rcases hcases with heq | heq
    · have hc : isChild G hT r r v = true := (isChild_iff_pathFrom hT r r v).mpr heq
      simp [hadj, hc]
    · rw [pathFrom_self hT r] at heq
      have hlen := congrArg List.length heq
      have hpos := pathFrom_length_pos hT r v
      simp only [List.length_singleton, List.length_append] at hlen
      omega
  · have hadjF : G.adj r v = false := Bool.eq_false_iff.mpr hadj
    simp [isChild, hadjF]

private theorem degree_nonroot_eq_children_length_add_one {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r u : Fin n} (hne : u ≠ r) :
    degree G u = (children G hT r u).length + 1 := by
  rcases exists_parent hT r u hne with ⟨p, hp⟩
  have hpu_adj : G.adj u p = true := by
    rw [G.symm]
    unfold isChild at hp
    exact (Bool.and_eq_true .. |>.mp hp).1
  have hsplit := filter_split_count (fun v => G.adj u v) (fun v => decide (v = p)) (List.finRange n)
  have h1 : ((List.finRange n).filter (fun v => G.adj u v && decide (v = p))).length = 1 := by
    have hcongr : (List.finRange n).filter (fun v => G.adj u v && decide (v = p)) =
        (List.finRange n).filter (fun v => decide (v = p)) := by
      apply List.filter_congr
      intro v _
      by_cases hvp : v = p
      · subst hvp; simp [hpu_adj]
      · simp [hvp]
    rw [hcongr]
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have hmem : p ∈ List.finRange n := List.mem_finRange p
    suffices ∀ (l : List (Fin n)), l.Nodup → p ∈ l → (l.filter (fun v => decide (v = p))).length = 1 from
      this _ hnd hmem
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons x xs ih =>
      intro hnd' hm
      cases List.mem_cons.mp hm with
      | inl hpx =>
        cases hpx
        have hnot : p ∉ xs := (List.nodup_cons.mp hnd').1
        have hnil : xs.filter (fun v => decide (v = p)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp only [decide_eq_true_eq]
          intro heq; subst heq; exact hnot hy
        simp [hnil]
      | inr hpxs =>
        have hne_xp : x ≠ p := fun h => (List.nodup_cons.mp hnd').1 (h ▸ hpxs)
        simp [hne_xp, ih (List.nodup_cons.mp hnd').2 hpxs]
  have h2 : (List.finRange n).filter (fun v => G.adj u v && !decide (v = p)) = children G hT r u := by
    unfold children
    apply List.filter_congr
    intro v _
    by_cases hadj : G.adj u v = true
    · rcases pathFrom_adj_cases hT r u v hadj with heq | heq
      · have hch : isChild G hT r u v = true := (isChild_iff_pathFrom hT r u v).mpr heq
        have hvp : v ≠ p := by
          intro h; rw [h] at heq
          have heq2 := (isChild_iff_pathFrom hT r p u).mp hp
          have h1' := congrArg List.length heq
          have h2' := congrArg List.length heq2
          simp only [List.length_append, List.length_singleton] at h1' h2'
          omega
        simp [hadj, hch, hvp]
      · have hch_vu : isChild G hT r v u = true := (isChild_iff_pathFrom hT r v u).mpr heq
        have hvp : v = p := parent_unique hT hch_vu hp
        subst hvp
        have hnot : isChild G hT r u v = false := by
          apply Bool.eq_false_iff.mpr
          intro hc
          have heq2 := (isChild_iff_pathFrom hT r u v).mp hc
          have h1' := congrArg List.length heq
          have h2' := congrArg List.length heq2
          simp only [List.length_append, List.length_singleton] at h1' h2'
          omega
        simp [hadj, hnot]
    · have hadjF : G.adj u v = false := Bool.eq_false_iff.mpr hadj
      simp [isChild, hadjF]
  unfold degree
  rw [hsplit, h1, h2]
  omega

/-! ### Section 4: `deg2Components` Bijection and Subtree Weight `Phi` -/

private theorem nodup_sub_length_le {α : Type} [DecidableEq α] {a b : List α}
    (hnd : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    have hx_b : x ∈ b := hsub x (List.mem_cons_self ..)
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hsub_xs : ∀ y ∈ xs, y ∈ b.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hih := ih hnd_xs hsub_xs
    have herase : (b.erase x).length + 1 = b.length := by
      have := List.length_erase_of_mem hx_b
      have hpos : 0 < b.length := List.length_pos_of_mem hx_b
      omega
    simp only [List.length_cons]
    omega

private theorem map_nodup_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp hnd).2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hxs, hfx⟩
    have hax : x = a := hinj x (List.mem_cons_of_mem a hxs) a (List.mem_cons_self ..) hfx
    subst hax
    exact (List.nodup_cons.mp hnd).1 hxs

private theorem filter_length_eq_of_bij {n : Nat} (p q : Fin n → Bool) (f g : Fin n → Fin n)
    (hfg : ∀ x, p x = true → q (f x) = true ∧ g (f x) = x)
    (hgf : ∀ y, q y = true → p (g y) = true ∧ f (g y) = y) :
    ((List.finRange n).filter p).length = ((List.finRange n).filter q).length := by
  have hle1 : ((List.finRange n).filter p).length ≤ ((List.finRange n).filter q).length := by
    have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    have hnd_map : (((List.finRange n).filter p).map f).Nodup := by
      apply map_nodup_of_inj_on hnd
      intro x hx y hy hxy
      have hpx := (List.mem_filter.mp hx).2
      have hpy := (List.mem_filter.mp hy).2
      have := congrArg g hxy
      rw [(hfg x hpx).2, (hfg y hpy).2] at this
      exact this
    have hsub : ∀ z ∈ ((List.finRange n).filter p).map f, z ∈ (List.finRange n).filter q := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (hfg x (List.mem_filter.mp hx).2).1⟩
    have := nodup_sub_length_le hnd_map hsub
    simpa [List.length_map] using this
  have hle2 : ((List.finRange n).filter q).length ≤ ((List.finRange n).filter p).length := by
    have hnd : ((List.finRange n).filter q).Nodup := (List.nodup_finRange n).filter q
    have hnd_map : (((List.finRange n).filter q).map g).Nodup := by
      apply map_nodup_of_inj_on hnd
      intro x hx y hy hxy
      have hqx := (List.mem_filter.mp hx).2
      have hqy := (List.mem_filter.mp hy).2
      have := congrArg f hxy
      rw [(hgf x hqx).2, (hgf y hqy).2] at this
      exact this
    have hsub : ∀ z ∈ ((List.finRange n).filter q).map g, z ∈ (List.finRange n).filter p := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (hgf x (List.mem_filter.mp hx).2).1⟩
    have := nodup_sub_length_le hnd_map hsub
    simpa [List.length_map] using this
  omega

private theorem isD2Walk_append_overlap {n : Nat} {G : SimpleGraph n} {p q : List (Fin n)} {x : Fin n}
    (h1 : IsD2Walk G (p ++ [x])) (h2 : IsD2Walk G (x :: q)) :
    IsD2Walk G (p ++ x :: q) := by
  induction p with
  | nil => exact h2
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h1 ⊢
      exact ⟨h1.1, h1.2.1, h2⟩
    | cons b bs =>
      simp only [List.cons_append] at h1 ⊢
      exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

private theorem isD2Walk_reverse {n : Nat} {G : SimpleGraph n} {w : List (Fin n)}
    (h : IsD2Walk G w) : IsD2Walk G w.reverse := by
  induction w with
  | nil => exact False.elim h
  | cons a as ih =>
    cases as with
    | nil => exact h
    | cons b bs =>
      have h1 : degree G a = 2 := h.1
      have hadj : G.adj a b = true := h.2.1
      have h2 : IsD2Walk G (b :: bs).reverse := ih h.2.2
      have hdegb : degree G b = 2 := by
        cases bs with
        | nil => exact h.2.2
        | cons _ _ => exact h.2.2.1
      simp only [List.reverse_cons] at h2 ⊢
      have hgl : bs.reverse ++ [b] ++ [a] = bs.reverse ++ b :: [a] := by simp
      rw [hgl]
      exact isD2Walk_append_overlap h2 ⟨hdegb, by rw [G.symm]; exact hadj, h1⟩

private theorem sameD2_refl {n : Nat} {G : SimpleGraph n} {v : Fin n} (hd : degree G v = 2) :
    SameD2Component G v v :=
  ⟨[v], hd, rfl, rfl⟩

private theorem sameD2_symm {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (h : SameD2Component G u v) : SameD2Component G v u := by
  rcases h with ⟨w, hw, hh, hl⟩
  refine ⟨w.reverse, isD2Walk_reverse hw, ?_, ?_⟩
  · rw [List.head?_reverse, hl]
  · rw [List.getLast?_reverse, hh]

private theorem sameD2_trans {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h1 : SameD2Component G u v) (h2 : SameD2Component G v w) :
    SameD2Component G u w := by
  rcases h1 with ⟨w₁, hw₁, hh₁, hl₁⟩
  rcases h2 with ⟨w₂, hw₂, hh₂, hl₂⟩
  have hne₁ : w₁ ≠ [] := by intro h; rw [h] at hw₁; exact False.elim hw₁
  have hdl := dropLast_append_getLast' hne₁
  have hgl : w₁.getLast hne₁ = v := by
    rw [List.getLast?_eq_some_getLast hne₁] at hl₁
    exact Option.some.inj hl₁
  rw [hgl] at hdl
  cases w₂ with
  | nil => exact False.elim hw₂
  | cons v' q =>
    simp only [List.head?_cons, Option.some.injEq] at hh₂
    subst hh₂
    refine ⟨w₁.dropLast ++ v' :: q, ?_, ?_, ?_⟩
    · apply isD2Walk_append_overlap
      · rw [hdl]; exact hw₁
      · exact hw₂
    · have h1 : (w₁.dropLast ++ [v']).head? = some u := by rw [hdl]; exact hh₁
      rw [← h1]
      exact head_append_of_cons_eq
    · rw [getLast?_append_of_ne_nil' _ (List.cons_ne_nil _ _)]
      exact hl₂

private theorem isD2Walk_deg {n : Nat} {G : SimpleGraph n} {w : List (Fin n)}
    (hw : IsD2Walk G w) : ∀ x ∈ w, degree G x = 2 := by
  induction w with
  | nil => exact False.elim hw
  | cons a as ih =>
    intro x hx
    cases as with
    | nil => simp at hx; subst hx; exact hw
    | cons b bs =>
      cases List.mem_cons.mp hx with
      | inl hxa => subst hxa; exact hw.1
      | inr hxs => exact ih hw.2.2 x hxs

private def isTopD2 {n : Nat} (G : SimpleGraph n) (hT : IsTree G) (r v : Fin n) : Prop :=
  degree G v = 2 ∧ ∃ p : Fin n, isChild G hT r p v = true ∧ degree G p ≠ 2

private noncomputable def topD2Count {n : Nat} (G : SimpleGraph n) (hT : IsTree G) (r : Fin n) : Nat :=
  letI := Classical.propDecidable
  ((List.finRange n).filter (fun v => decide (isTopD2 G hT r v))).length

private theorem exists_topD2_in_comp {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r : Fin n} (hr : degree G r ≠ 2) :
    ∀ v : Fin n, degree G v = 2 →
      ∃ t : Fin n, isTopD2 G hT r t ∧ SameD2Component G v t := by
  suffices ∀ k (v : Fin n), depth G hT r v ≤ k → degree G v = 2 →
      ∃ t : Fin n, isTopD2 G hT r t ∧ SameD2Component G v t from
    fun v hv => this (depth G hT r v) v (Nat.le_refl _) hv
  intro k
  induction k with
  | zero =>
    intro v hd hdv
    have hvr : v = r := by
      have hs := pathFrom_spec hT r v
      unfold depth at hd
      cases h : pathFrom G hT r v with
      | nil => rw [h] at hs; exact False.elim hs.1
      | cons a as =>
        cases as with
        | nil =>
          have hh := hs.2.2.1; rw [h] at hh; simp at hh
          have hl := hs.2.2.2; rw [h] at hl; simp at hl
          exact hl.symm.trans hh
        | cons _ _ => rw [h] at hd; simp at hd
    subst hvr; exact False.elim (hr hdv)
  | succ k ih =>
    intro v hd hdv
    have hne : v ≠ r := by intro h; subst h; exact hr hdv
    rcases exists_parent hT r v hne with ⟨p, hp⟩
    by_cases hdp : degree G p = 2
    · have hdp_lt : depth G hT r p ≤ k := by
        have hch := hp
        unfold isChild at hch
        have hdeq : depth G hT r v = depth G hT r p + 1 :=
          of_decide_eq_true ((Bool.and_eq_true ..).mp hch).2
        omega
      rcases ih p hdp_lt hdp with ⟨t, ht, hsame⟩
      have hadj : G.adj v p = true := by
        rw [G.symm]; unfold isChild at hp; exact ((Bool.and_eq_true ..).mp hp).1
      have hvp : SameD2Component G v p := ⟨[v, p], ⟨hdv, hadj, hdp⟩, rfl, rfl⟩
      exact ⟨t, ht, sameD2_trans hvp hsame⟩
    · exact ⟨v, ⟨hdv, p, hp, hdp⟩, sameD2_refl hdv⟩

private theorem d2Walk_stays_in_subtree_of_topD2 {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r t : Fin n} (ht : isTopD2 G hT r t) :
    ∀ w : List (Fin n), IsD2Walk G w → w.head? = some t →
      ∀ x ∈ w, t ∈ pathFrom G hT r x := by
  intro w hw hh
  rcases ht with ⟨_, p, hp, hdp⟩
  suffices ∀ (w : List (Fin n)), IsD2Walk G w →
      (∀ u, w.head? = some u → t ∈ pathFrom G hT r u) →
      ∀ x ∈ w, t ∈ pathFrom G hT r x by
    apply this w hw
    intro u hu
    rw [hh] at hu
    have htu : t = u := Option.some.inj hu
    subst htu
    exact mem_of_getLast?_eq_some (pathFrom_spec hT r t).2.2.2
  intro w'
  induction w' with
  | nil => intro hw'; exact False.elim hw'
  | cons a as ih =>
    intro hw' hhead x hx
    have ha_in : t ∈ pathFrom G hT r a := hhead a rfl
    cases List.mem_cons.mp hx with
    | inl hxa => subst hxa; exact ha_in
    | inr hxs =>
      cases as with
      | nil => simp at hxs
      | cons b bs =>
        have hadj : G.adj a b = true := hw'.2.1
        have hdb : degree G b = 2 := isD2Walk_deg hw'.2.2 b (List.mem_cons_self ..)
        have hb_in : t ∈ pathFrom G hT r b := by
          rcases pathFrom_adj_cases hT r a b hadj with heq | heq
          · rw [heq]; exact List.mem_append_left _ ha_in
          · by_cases hat : a = t
            · subst hat
              have hch : isChild G hT r b a = true := (isChild_iff_pathFrom hT r b a).mpr heq
              have hbp : b = p := parent_unique hT hch hp
              subst hbp
              exact False.elim (hdp hdb)
            · rw [heq] at ha_in
              rcases List.mem_append.mp ha_in with hb' | ha'
              · exact hb'
              · simp at ha'; exact False.elim (hat ha'.symm)
        exact ih hw'.2.2 (fun u hu => by
          simp only [List.head?_cons, Option.some.injEq] at hu
          subst hu; exact hb_in) x hxs

private theorem topD2_unique_of_sameComp {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r t₁ t₂ : Fin n} (ht₁ : isTopD2 G hT r t₁) (ht₂ : isTopD2 G hT r t₂)
    (hsame : SameD2Component G t₁ t₂) : t₁ = t₂ := by
  rcases hsame with ⟨w, hw, hh, hl⟩
  have h12 : t₁ ∈ pathFrom G hT r t₂ :=
    d2Walk_stays_in_subtree_of_topD2 hT ht₁ w hw hh t₂ (mem_of_getLast?_eq_some hl)
  rcases sameD2_symm ⟨w, hw, hh, hl⟩ with ⟨w', hw', hh', hl'⟩
  have h21 : t₂ ∈ pathFrom G hT r t₁ :=
    d2Walk_stays_in_subtree_of_topD2 hT ht₂ w' hw' hh' t₁ (mem_of_getLast?_eq_some hl')
  -- If t₁ ∈ pathFrom r t₂ then pathFrom r t₁ is a prefix of pathFrom r t₂
  have hlen12 : (pathFrom G hT r t₁).length ≤ (pathFrom G hT r t₂).length := by
    rcases List.mem_iff_append.mp h12 with ⟨p, q, hsplit⟩
    have hsu := pathFrom_spec hT r t₂
    have hw_p : IsWalk G (p ++ [t₁]) := by rw [hsplit] at hsu; exact isWalk_prefix hsu.1
    have hnd_p : (p ++ [t₁]).Nodup := by
      have hnd := hsu.2.1; rw [hsplit] at hnd
      rw [List.nodup_append]
      exact ⟨(List.nodup_append.mp hnd).1, nodup_singleton' t₁, fun a ha b hb => by
        simp at hb; rw [hb]; exact (List.nodup_append.mp hnd).2.2 a ha t₁ (List.mem_cons_self ..)⟩
    have hh_p : (p ++ [t₁]).head? = some r := by
      have hh2 := hsu.2.2.1; rw [hsplit] at hh2; rw [← hh2]; exact head_append_of_cons_eq
    have heq : pathFrom G hT r t₁ = p ++ [t₁] := pathFrom_eq hT hw_p hnd_p hh_p (getLast?_append_of_ne_nil' p (List.cons_ne_nil _ []))
    rw [heq, hsplit]; simp
  rcases List.mem_iff_append.mp h21 with ⟨p, q, hsplit⟩
  have hsu := pathFrom_spec hT r t₁
  have hw_p : IsWalk G (p ++ [t₂]) := by rw [hsplit] at hsu; exact isWalk_prefix hsu.1
  have hnd_p : (p ++ [t₂]).Nodup := by
    have hnd := hsu.2.1; rw [hsplit] at hnd
    rw [List.nodup_append]
    exact ⟨(List.nodup_append.mp hnd).1, nodup_singleton' t₂, fun a ha b hb => by
      simp at hb; rw [hb]; exact (List.nodup_append.mp hnd).2.2 a ha t₂ (List.mem_cons_self ..)⟩
  have hh_p : (p ++ [t₂]).head? = some r := by
    have hh1 := hsu.2.2.1; rw [hsplit] at hh1; rw [← hh1]; exact head_append_of_cons_eq
  have heq : pathFrom G hT r t₂ = p ++ [t₂] := pathFrom_eq hT hw_p hnd_p hh_p (getLast?_append_of_ne_nil' p (List.cons_ne_nil _ []))
  have hqnil : q = [] := by
    cases q with
    | nil => rfl
    | cons _ _ =>
      have hlen21 : (pathFrom G hT r t₂).length < (pathFrom G hT r t₁).length := by
        rw [heq, hsplit]; simp
      omega
  rw [hqnil] at hsplit
  have hlast := hsu.2.2.2; rw [hsplit] at hlast
  simp at hlast
  exact hlast.symm

private theorem exists_d2CompRep {n : Nat} {G : SimpleGraph n} (v : Fin n) (hd : degree G v = 2) :
    ∃ c : Fin n, IsD2CompRep G c ∧ SameD2Component G v c := by
  letI := Classical.propDecidable
  let L := (List.finRange n).filter (fun u => decide (SameD2Component G v u))
  have hv_mem : v ∈ L :=
    List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true (sameD2_refl hd)⟩
  have hsorted : L.Pairwise (fun a b : Fin n => a.val ≤ b.val) := by
    apply List.Pairwise.filter
    have hlt : (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_finRange]
      exact hij
    exact hlt.imp (fun h => Nat.le_of_lt h)
  cases hL : L with
  | nil => rw [hL] at hv_mem; simp at hv_mem
  | cons c cs =>
    have hc_mem : c ∈ L := by rw [hL]; exact List.mem_cons_self ..
    have hvc : SameD2Component G v c := of_decide_eq_true (List.mem_filter.mp hc_mem).2
    have hdc : degree G c = 2 := by
      rcases hvc with ⟨w, hw, _, hl⟩
      exact isD2Walk_deg hw c (mem_of_getLast?_eq_some hl)
    refine ⟨c, ⟨hdc, ?_⟩, hvc⟩
    intro u huc
    have hvu : SameD2Component G v u := sameD2_trans hvc (sameD2_symm huc)
    have hu_mem : u ∈ c :: cs := by
      rw [← hL]
      exact List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hvu⟩
    cases List.mem_cons.mp hu_mem with
    | inl hcu => subst hcu; exact Nat.le_refl _
    | inr hucs =>
      rw [hL] at hsorted
      exact (List.pairwise_cons.mp hsorted).1 u hucs

private theorem deg2Components_eq_topD2 {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r : Fin n} (hr : degree G r ≠ 2) :
    deg2Components G = topD2Count G hT r := by
  letI := Classical.propDecidable
  unfold deg2Components topD2Count
  let f : Fin n → Fin n := fun v =>
    if h : degree G v = 2 then Classical.choose (exists_topD2_in_comp hT hr v h) else v
  let g : Fin n → Fin n := fun v =>
    if h : degree G v = 2 then Classical.choose (exists_d2CompRep v h) else v
  apply filter_length_eq_of_bij _ _ f g
  · intro x hx
    have hrep : IsD2CompRep G x := of_decide_eq_true hx
    have hdx : degree G x = 2 := hrep.1
    have hfx_eq : f x = Classical.choose (exists_topD2_in_comp hT hr x hdx) := by simp [f, hdx]
    have hfx_spec := Classical.choose_spec (exists_topD2_in_comp hT hr x hdx)
    rw [← hfx_eq] at hfx_spec
    have hgfx_eq : g (f x) = Classical.choose (exists_d2CompRep (f x) hfx_spec.1.1) := by simp [g, hfx_spec.1.1]
    have hgfx_spec := Classical.choose_spec (exists_d2CompRep (f x) hfx_spec.1.1)
    rw [← hgfx_eq] at hgfx_spec
    refine ⟨decide_eq_true hfx_spec.1, ?_⟩
    have hsame : SameD2Component G x (g (f x)) := sameD2_trans hfx_spec.2 hgfx_spec.2
    have hle1 : x.val ≤ (g (f x)).val := hrep.2 (g (f x)) (sameD2_symm hsame)
    have hle2 : (g (f x)).val ≤ x.val := hgfx_spec.1.2 x hsame
    exact Fin.ext (Nat.le_antisymm hle2 hle1)
  · intro y hy
    have htop : isTopD2 G hT r y := of_decide_eq_true hy
    have hdy : degree G y = 2 := htop.1
    have hgy_eq : g y = Classical.choose (exists_d2CompRep y hdy) := by simp [g, hdy]
    have hgy_spec := Classical.choose_spec (exists_d2CompRep y hdy)
    rw [← hgy_eq] at hgy_spec
    have hfgy_eq : f (g y) = Classical.choose (exists_topD2_in_comp hT hr (g y) hgy_spec.1.1) :=
      by simp [f, hgy_spec.1.1]
    have hfgy_spec := Classical.choose_spec (exists_topD2_in_comp hT hr (g y) hgy_spec.1.1)
    rw [← hfgy_eq] at hfgy_spec
    refine ⟨decide_eq_true hgy_spec.1, ?_⟩
    have hsame : SameD2Component G (f (g y)) y :=
      sameD2_trans (sameD2_symm hfgy_spec.2) (sameD2_symm hgy_spec.2)
    exact topD2_unique_of_sameComp hT hfgy_spec.1 htop hsame

/-! #### Subtree Membership and Weight `Phi` -/

private noncomputable def inSubtree {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u w : Fin n) : Bool :=
  decide (u ∈ pathFrom G hT r w)

private noncomputable def isTopD2Bool {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r w : Fin n) : Bool :=
  letI := Classical.propDecidable
  decide (isTopD2 G hT r w)

private noncomputable def subSize {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u : Fin n) : Nat :=
  ((List.finRange n).filter (fun w => inSubtree G hT r u w)).length

private noncomputable def subTopD2 {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u : Fin n) : Nat :=
  ((List.finRange n).filter (fun w => inSubtree G hT r u w && decide (w ≠ u) && isTopD2Bool G hT r w)).length

private noncomputable def Phi {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u : Fin n) : Nat :=
  subSize G hT r u + subTopD2 G hT r u

private theorem inSubtree_root {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r w : Fin n) :
    inSubtree G hT r r w = true := by
  unfold inSubtree
  rw [decide_eq_true_eq]
  have hs := pathFrom_spec hT r w
  cases h : pathFrom G hT r w with
  | nil => rw [h] at hs; exact False.elim hs.1
  | cons a as =>
    have hh := hs.2.2.1; rw [h] at hh; simp at hh; subst hh
    exact List.mem_cons_self ..

private theorem inSubtree_self {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r u : Fin n) :
    inSubtree G hT r u u = true := by
  unfold inSubtree
  rw [decide_eq_true_eq]
  exact mem_of_getLast?_eq_some (pathFrom_spec hT r u).2.2.2

private theorem inSubtree_iff_prefix {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r u w : Fin n) :
    inSubtree G hT r u w = true ↔ ∃ q, pathFrom G hT r w = pathFrom G hT r u ++ q := by
  unfold inSubtree
  rw [decide_eq_true_eq]
  constructor
  · intro hu
    rcases List.mem_iff_append.mp hu with ⟨p, q, hsplit⟩
    have hsu := pathFrom_spec hT r w
    have hw_p : IsWalk G (p ++ [u]) := by rw [hsplit] at hsu; exact isWalk_prefix hsu.1
    have hnd_p : (p ++ [u]).Nodup := by
      have hnd := hsu.2.1; rw [hsplit] at hnd
      rw [List.nodup_append]
      exact ⟨(List.nodup_append.mp hnd).1, nodup_singleton' u, fun a ha b hb => by
        simp at hb; rw [hb]; exact (List.nodup_append.mp hnd).2.2 a ha u (List.mem_cons_self ..)⟩
    have hh_p : (p ++ [u]).head? = some r := by
      have hh := hsu.2.2.1; rw [hsplit] at hh; rw [← hh]; exact head_append_of_cons_eq
    have heq : pathFrom G hT r u = p ++ [u] := pathFrom_eq hT hw_p hnd_p hh_p (getLast?_append_of_ne_nil' p (List.cons_ne_nil _ []))
    exact ⟨q, by rw [heq, hsplit]; simp⟩
  · rintro ⟨q, hq⟩
    rw [hq]
    exact List.mem_append_left q (mem_of_getLast?_eq_some (pathFrom_spec hT r u).2.2.2)

private theorem inSubtree_strict_iff_child {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r u w : Fin n) :
    (inSubtree G hT r u w = true ∧ w ≠ u) ↔
    ∃ v, isChild G hT r u v = true ∧ inSubtree G hT r v w = true := by
  constructor
  · rintro ⟨hin, hne⟩
    rcases (inSubtree_iff_prefix hT r u w).mp hin with ⟨q, hq⟩
    cases q with
    | nil =>
      simp at hq
      have hl1 := (pathFrom_spec hT r w).2.2.2
      have hl2 := (pathFrom_spec hT r u).2.2.2
      rw [hq] at hl1
      exact False.elim (hne (Option.some.inj (hl1.symm.trans hl2)))
    | cons v q' =>
      have hsw := pathFrom_spec hT r w
      have hsu := pathFrom_spec hT r u
      have hne_u : pathFrom G hT r u ≠ [] := by
        intro h; rw [h] at hsu; exact False.elim hsu.1
      have hw_pref : IsWalk G (pathFrom G hT r u ++ [v]) := by
        rw [hq] at hsw; exact isWalk_prefix hsw.1
      have hnd_pref : (pathFrom G hT r u ++ [v]).Nodup := by
        have hnd := hsw.2.1; rw [hq] at hnd
        rw [List.nodup_append]
        exact ⟨(List.nodup_append.mp hnd).1, nodup_singleton' v, fun a ha b hb => by
          simp at hb; rw [hb]; exact (List.nodup_append.mp hnd).2.2 a ha v (List.mem_cons_self ..)⟩
      have hh_pref : (pathFrom G hT r u ++ [v]).head? = some r := by
        rw [head?_append_of_ne_nil' _ hne_u]; exact hsu.2.2.1
      have hpv : pathFrom G hT r v = pathFrom G hT r u ++ [v] :=
        pathFrom_eq hT hw_pref hnd_pref hh_pref (by simp)
      refine ⟨v, (isChild_iff_pathFrom hT r u v).mpr hpv, (inSubtree_iff_prefix hT r v w).mpr ⟨q', ?_⟩⟩
      rw [hq, hpv]; simp
  · rintro ⟨v, hch, hvw⟩
    have hpv := (isChild_iff_pathFrom hT r u v).mp hch
    rcases (inSubtree_iff_prefix hT r v w).mp hvw with ⟨q, hq⟩
    refine ⟨(inSubtree_iff_prefix hT r u w).mpr ⟨v :: q, by rw [hq, hpv]; simp⟩, ?_⟩
    intro heq; subst heq
    have hlen := congrArg List.length hq
    rw [hpv] at hlen; simp at hlen

private theorem inSubtree_children_disjoint {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r u v₁ v₂ w : Fin n}
    (h1 : isChild G hT r u v₁ = true) (h2 : isChild G hT r u v₂ = true)
    (hw1 : inSubtree G hT r v₁ w = true) (hw2 : inSubtree G hT r v₂ w = true) :
    v₁ = v₂ := by
  have hp1 := (isChild_iff_pathFrom hT r u v₁).mp h1
  have hp2 := (isChild_iff_pathFrom hT r u v₂).mp h2
  rcases (inSubtree_iff_prefix hT r v₁ w).mp hw1 with ⟨q₁, hq₁⟩
  rcases (inSubtree_iff_prefix hT r v₂ w).mp hw2 with ⟨q₂, hq₂⟩
  rw [hp1] at hq₁; rw [hp2] at hq₂
  have heq : pathFrom G hT r u ++ (v₁ :: q₁) = pathFrom G hT r u ++ (v₂ :: q₂) := by
    simpa [List.append_assoc] using hq₁.symm.trans hq₂
  have hcons := List.append_cancel_left heq
  exact (List.cons.inj hcons).1

private theorem filter_length_partition {n : Nat} (p : Fin n → Bool)
    (cs : List (Fin n)) (hnd : cs.Nodup) (f : Fin n → Fin n → Bool)
    (hdisj : ∀ v₁ ∈ cs, ∀ v₂ ∈ cs, ∀ w, f v₁ w = true → f v₂ w = true → v₁ = v₂) :
    ((List.finRange n).filter (fun w => p w && cs.any (fun v => f v w))).length =
    (cs.map (fun v => ((List.finRange n).filter (fun w => p w && f v w)).length)).sum := by
  induction cs with
  | nil => simp
  | cons v vs ih =>
    have hv_not : v ∉ vs := (List.nodup_cons.mp hnd).1
    have hnd_vs : vs.Nodup := (List.nodup_cons.mp hnd).2
    have hdisj_vs : ∀ v₁ ∈ vs, ∀ v₂ ∈ vs, ∀ w, f v₁ w = true → f v₂ w = true → v₁ = v₂ :=
      fun v₁ h1 v₂ h2 => hdisj v₁ (List.mem_cons_of_mem v h1) v₂ (List.mem_cons_of_mem v h2)
    have hsplit := filter_split_count (fun w => p w && (v :: vs).any (fun x => f x w)) (fun w => f v w) (List.finRange n)
    have h1 : (List.finRange n).filter (fun w => (p w && (v :: vs).any (fun x => f x w)) && f v w) =
        (List.finRange n).filter (fun w => p w && f v w) := by
      apply List.filter_congr
      intro w _
      cases hp : p w <;> cases hfv : f v w <;> simp [hfv]
    have h2 : (List.finRange n).filter (fun w => (p w && (v :: vs).any (fun x => f x w)) && !f v w) =
        (List.finRange n).filter (fun w => p w && vs.any (fun x => f x w)) := by
      apply List.filter_congr
      intro w _
      cases hp : p w <;> cases hfv : f v w
      · simp
      · simp
      · simp [hfv]
      · simp only [Bool.true_and, Bool.not_true, Bool.and_false]
        symm
        rw [List.any_eq_false]
        intro x hx hfxT
        have hxv : x = v := hdisj x (List.mem_cons_of_mem v hx) v (List.mem_cons_self ..) w hfxT hfv
        subst hxv
        exact hv_not hx
    rw [hsplit, h1, h2, ih hnd_vs hdisj_vs]
    simp

private theorem Phi_root {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r : Fin n) :
    Phi G hT r r = n + topD2Count G hT r := by
  unfold Phi subSize subTopD2 topD2Count isTopD2Bool
  have h1 : ((List.finRange n).filter (fun w => inSubtree G hT r r w)).length = n := by
    have heq : (List.finRange n).filter (fun w => inSubtree G hT r r w) = List.finRange n := by
      rw [List.filter_eq_self]
      intro w _; exact inSubtree_root hT r w
    rw [heq, List.length_finRange]
  have h2 : (List.finRange n).filter (fun w => inSubtree G hT r r w && decide (w ≠ r) &&
      (letI := Classical.propDecidable; decide (isTopD2 G hT r w))) =
      (List.finRange n).filter (fun w => letI := Classical.propDecidable; decide (isTopD2 G hT r w)) := by
    apply List.filter_congr
    intro w _
    rw [inSubtree_root hT r w, Bool.true_and]
    by_cases hwr : w = r
    · subst hwr
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and]
      symm
      letI := Classical.propDecidable
      apply decide_eq_false
      rintro ⟨_, p, hp, _⟩
      have heq := (isChild_iff_pathFrom hT w p w).mp hp
      rw [pathFrom_self hT w] at heq
      have hlen := congrArg List.length heq
      have hpos := pathFrom_length_pos hT w p
      simp only [List.length_singleton, List.length_append] at hlen
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_trans hpos (Nat.le_refl _))) (Nat.add_right_cancel (m := 1) (n := 0) (k := (pathFrom G hT w p).length) (by simpa [Nat.zero_add] using hlen.symm))
    · simp [hwr]
  rw [h1, h2]

private theorem child_topD2_iff {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r u v : Fin n} (hch : isChild G hT r u v = true) :
    isTopD2 G hT r v ↔ degree G v = 2 ∧ degree G u ≠ 2 := by
  constructor
  · rintro ⟨hdv, p, hp, hdp⟩
    have hpu : p = u := parent_unique hT hp hch
    subst hpu
    exact ⟨hdv, hdp⟩
  · rintro ⟨hdv, hdu⟩
    exact ⟨hdv, u, hch, hdu⟩

private theorem Phi_eq_one_add_sum_children {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r u : Fin n) :
    Phi G hT r u = 1 + ((children G hT r u).map (fun v =>
      Phi G hT r v + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0)).sum := by
  let cs := children G hT r u
  have hnd : cs.Nodup := (List.nodup_finRange n).filter _
  have hdisj : ∀ v₁ ∈ cs, ∀ v₂ ∈ cs, ∀ w,
      inSubtree G hT r v₁ w = true → inSubtree G hT r v₂ w = true → v₁ = v₂ := by
    intro v₁ h1 v₂ h2 w hw1 hw2
    exact inSubtree_children_disjoint hT (List.mem_filter.mp h1).2 (List.mem_filter.mp h2).2 hw1 hw2
  -- 1. subSize u = 1 + (cs.map subSize).sum
  have hsize : subSize G hT r u = 1 + (cs.map (subSize G hT r)).sum := by
    unfold subSize
    have hsp := filter_split_count (fun w => inSubtree G hT r u w) (fun w => decide (w = u)) (List.finRange n)
    have hself : ((List.finRange n).filter (fun w => inSubtree G hT r u w && decide (w = u))).length = 1 := by
      have hc : (List.finRange n).filter (fun w => inSubtree G hT r u w && decide (w = u)) =
          (List.finRange n).filter (fun w => decide (w = u)) := by
        apply List.filter_congr; intro w _
        by_cases hwu : w = u
        · subst hwu; simp [inSubtree_self hT r w]
        · simp [hwu]
      rw [hc]
      have hnd_r := List.nodup_finRange n
      have hm := List.mem_finRange u
      suffices ∀ (l : List (Fin n)), l.Nodup → u ∈ l → (l.filter (fun w => decide (w = u))).length = 1 from
        this _ hnd_r hm
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons x xs ih =>
        intro hnd' hm'
        cases List.mem_cons.mp hm' with
        | inl hux =>
          cases hux
          have hnot : u ∉ xs := (List.nodup_cons.mp hnd').1
          have hnil : xs.filter (fun w => decide (w = u)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy; simp only [decide_eq_true_eq]; intro h; subst h; exact hnot hy
          simp [hnil]
        | inr huxs =>
          have hne : x ≠ u := fun h => (List.nodup_cons.mp hnd').1 (h ▸ huxs)
          simp [hne, ih (List.nodup_cons.mp hnd').2 huxs]
    have hrest : (List.finRange n).filter (fun w => inSubtree G hT r u w && !decide (w = u)) =
        (List.finRange n).filter (fun w => true && cs.any (fun v => inSubtree G hT r v w)) := by
      apply List.filter_congr; intro w _
      rw [Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true]
      rw [inSubtree_strict_iff_child hT r u w]
      constructor
      · rintro ⟨v, hch, hvw⟩
        exact ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, hch⟩, hvw⟩
      · rintro ⟨v, hv, hvw⟩
        exact ⟨v, (List.mem_filter.mp hv).2, hvw⟩
    rw [hsp, hself, hrest, filter_length_partition (fun _ => true) cs hnd (fun v w => inSubtree G hT r v w) hdisj]
    simp
  -- 2. subTopD2 u = (cs.map (fun v => subTopD2 v + if ... then 1 else 0)).sum
  have htop : subTopD2 G hT r u = (cs.map (fun v =>
      subTopD2 G hT r v + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0)).sum := by
    unfold subTopD2
    have hrew : (List.finRange n).filter (fun w => inSubtree G hT r u w && decide (w ≠ u) && isTopD2Bool G hT r w) =
        (List.finRange n).filter (fun w => isTopD2Bool G hT r w && cs.any (fun v => inSubtree G hT r v w)) := by
      apply List.filter_congr; intro w _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      constructor
      · rintro ⟨⟨hin, hne⟩, ht⟩
        rcases (inSubtree_strict_iff_child hT r u w).mp ⟨hin, hne⟩ with ⟨v, hch, hvw⟩
        exact ⟨ht, v, List.mem_filter.mpr ⟨List.mem_finRange v, hch⟩, hvw⟩
      · rintro ⟨ht, v, hv, hvw⟩
        have ⟨hin, hne⟩ := (inSubtree_strict_iff_child hT r u w).mpr ⟨v, (List.mem_filter.mp hv).2, hvw⟩
        exact ⟨⟨hin, hne⟩, ht⟩
    rw [hrew, filter_length_partition (fun w => isTopD2Bool G hT r w) cs hnd (fun v w => inSubtree G hT r v w) hdisj]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    have hch : isChild G hT r u v = true := (List.mem_filter.mp hv).2
    have hsp := filter_split_count (fun w => isTopD2Bool G hT r w && inSubtree G hT r v w)
      (fun w => decide (w = v)) (List.finRange n)
    have h_ne : (List.finRange n).filter (fun w => (isTopD2Bool G hT r w && inSubtree G hT r v w) && !decide (w = v)) =
        (List.finRange n).filter (fun w => inSubtree G hT r v w && decide (w ≠ v) && isTopD2Bool G hT r w) := by
      apply List.filter_congr; intro w _
      cases isTopD2Bool G hT r w <;> cases inSubtree G hT r v w <;> by_cases hwv : w = v <;> simp [hwv]
    have h_eq : ((List.finRange n).filter (fun w => (isTopD2Bool G hT r w && inSubtree G hT r v w) && decide (w = v))).length =
        if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0 := by
      by_cases hcond : degree G v = 2 ∧ degree G u ≠ 2
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hcond))]
        have htopv : isTopD2Bool G hT r v = true := by
          unfold isTopD2Bool; letI := Classical.propDecidable
          exact decide_eq_true ((child_topD2_iff hT hch).mpr hcond)
        have hc : (List.finRange n).filter (fun w => (isTopD2Bool G hT r w && inSubtree G hT r v w) && decide (w = v)) =
            (List.finRange n).filter (fun w => decide (w = v)) := by
          apply List.filter_congr; intro w _
          by_cases hwv : w = v
          · subst hwv; simp [htopv, inSubtree_self hT r w]
          · simp [hwv]
        rw [hc]
        have hnd_r := List.nodup_finRange n
        have hm := List.mem_finRange v
        suffices ∀ (l : List (Fin n)), l.Nodup → v ∈ l → (l.filter (fun w => decide (w = v))).length = 1 from
          this _ hnd_r hm
        intro l
        induction l with
        | nil => intro _ h; simp at h
        | cons x xs ih =>
          intro hnd' hm'
          cases List.mem_cons.mp hm' with
          | inl hvx =>
            cases hvx
            have hnot : v ∉ xs := (List.nodup_cons.mp hnd').1
            have hnil : xs.filter (fun w => decide (w = v)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy; simp only [decide_eq_true_eq]; intro h; subst h; exact hnot hy
            simp [hnil]
          | inr hvxs =>
            have hne : x ≠ v := fun h => (List.nodup_cons.mp hnd').1 (h ▸ hvxs)
            simp [hne, ih (List.nodup_cons.mp hnd').2 hvxs]
      · rw [ite_eq_right_iff.mpr (fun hy => False.elim (hcond hy))]
        have htopv : isTopD2Bool G hT r v = false := by
          unfold isTopD2Bool; letI := Classical.propDecidable
          exact decide_eq_false (fun h => hcond ((child_topD2_iff hT hch).mp h))
        have hnil : (List.finRange n).filter (fun w => (isTopD2Bool G hT r w && inSubtree G hT r v w) && decide (w = v)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro w _
          by_cases hwv : w = v
          · subst hwv; simp [htopv]
          · simp [hwv]
        rw [hnil]; rfl
    rw [hsp, h_ne, h_eq]; omega
  -- Combine hsize and htop
  unfold Phi
  rw [hsize, htop]
  have hsum_add : ∀ (l : List (Fin n)) (f g : Fin n → Nat),
      (l.map f).sum + (l.map g).sum = (l.map (fun x => f x + g x)).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
  have hc := hsum_add cs (subSize G hT r) (fun v => subTopD2 G hT r v + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0)
  have heq : (cs.map (fun v => subSize G hT r v + (subTopD2 G hT r v + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0))).sum =
      (cs.map (fun v => (subSize G hT r v + subTopD2 G hT r v) + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _; omega
  change 1 + (cs.map (subSize G hT r)).sum + (cs.map (fun v => subTopD2 G hT r v + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0)).sum =
      1 + (cs.map (fun v => (subSize G hT r v + subTopD2 G hT r v) + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0)).sum
  omega

/-! ### Section 5: Four-State Finite-Automaton Induction for Non-Path Trees -/

private noncomputable def PhiPartial {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u : Fin n) (cs : List (Fin n)) : Nat :=
  1 + (cs.map (fun v => Phi G hT r v + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0)).sum

private noncomputable def inPartial {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u : Fin n) (cs : List (Fin n)) (w : Fin n) : Bool :=
  decide (w = u) || cs.any (fun v => inSubtree G hT r v w)

private theorem inPartial_children_eq {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r u w : Fin n) :
    inPartial G hT r u (children G hT r u) w = inSubtree G hT r u w := by
  unfold inPartial children
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_filter]
  constructor
  · rintro (rfl | ⟨v, ⟨_, hch⟩, hvw⟩)
    · exact inSubtree_self hT r w
    · exact ((inSubtree_strict_iff_child hT r u w).mpr ⟨v, hch, hvw⟩).1
  · intro hin
    by_cases hwu : w = u
    · exact Or.inl hwu
    · rcases (inSubtree_strict_iff_child hT r u w).mp ⟨hin, hwu⟩ with ⟨v, hch, hvw⟩
      exact Or.inr ⟨v, ⟨List.mem_finRange v, hch⟩, hvw⟩

private def StateCond {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) (D : Fin n → Bool)
    (u : Fin n) (s : Fin 4) : Prop :=
  match s.val with
  | 0 => D u = false
  | 1 => D u = false ∧ ∃ x : Fin n, S x = true ∧ D x = true ∧ G.adj u x = true
  | 2 => D u = true
  | _ => D u = true ∧ ∃ x : Fin n, S x = true ∧ D x = true ∧ G.adj u x = true

private def PartialRealizes {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u : Fin n) (cs : List (Fin n)) (s : Fin 4) (t : Int) : Prop :=
  ∃ D : Fin n → Bool,
    (∀ w, D w = true → inPartial G hT r u cs w = true) ∧
    (∀ w, inPartial G hT r u cs w = true → w ≠ u →
      ∃ x, inPartial G hT r u cs x = true ∧ D x = true ∧ G.adj w x = true) ∧
    StateCond G (inPartial G hT r u cs) D u s ∧
    2 * (subsetCard D : Int) ≤ (PhiPartial G hT r u cs : Int) + t

private def Realizes {n : Nat} (G : SimpleGraph n) (hT : IsTree G)
    (r u : Fin n) (s : Fin 4) (t : Int) : Prop :=
  PartialRealizes G hT r u (children G hT r u) s t

private theorem partialRealizes_mono {n : Nat} {G : SimpleGraph n} {hT : IsTree G}
    {r u : Fin n} {cs : List (Fin n)} {s : Fin 4} {t t' : Int}
    (hle : t ≤ t') (h : PartialRealizes G hT r u cs s t) :
    PartialRealizes G hT r u cs s t' := by
  rcases h with ⟨D, hsup, hdom, hst, hcost⟩
  exact ⟨D, hsup, hdom, hst, by omega⟩

private theorem subsetCard_disjoint_or {n : Nat} (D₁ D₂ : Fin n → Bool)
    (hdisj : ∀ w, D₁ w = true → D₂ w = true → False) :
    subsetCard (fun w => D₁ w || D₂ w) = subsetCard D₁ + subsetCard D₂ := by
  unfold subsetCard
  suffices ∀ l : List (Fin n),
      (l.filter (fun w => D₁ w || D₂ w)).length =
      (l.filter (fun w => D₁ w)).length + (l.filter (fun w => D₂ w)).length from
    this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases h1 : D₁ x <;> cases h2 : D₂ x
    · simp [h1, h2, ih]
    · simp [h1, h2, ih]; omega
    · simp [h1, h2, ih]; omega
    · exact False.elim (hdisj x h1 h2)

private theorem subsetCard_false {n : Nat} : subsetCard (fun _ : Fin n => false) = 0 := by
  unfold subsetCard; simp

private theorem subsetCard_singleton {n : Nat} (u : Fin n) :
    subsetCard (fun w : Fin n => decide (w = u)) = 1 := by
  unfold subsetCard
  have hnd := List.nodup_finRange n
  have hm := List.mem_finRange u
  suffices ∀ l : List (Fin n), l.Nodup → u ∈ l → (l.filter (fun w => decide (w = u))).length = 1 from
    this _ hnd hm
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    intro hnd' hm'
    cases List.mem_cons.mp hm' with
    | inl hux =>
      cases hux
      have hnot : u ∉ xs := (List.nodup_cons.mp hnd').1
      have hnil : xs.filter (fun w => decide (w = u)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy; simp only [decide_eq_true_eq]; intro h; subst h; exact hnot hy
      simp [hnil]
    | inr huxs =>
      have hne : x ≠ u := fun h => (List.nodup_cons.mp hnd').1 (h ▸ huxs)
      simp [hne, ih (List.nodup_cons.mp hnd').2 huxs]

private theorem partialRealizes_nil_0 {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r u : Fin n) :
    PartialRealizes G hT r u [] 0 (-1) := by
  refine ⟨fun _ => false, (by intro _ h; cases h), ?_, rfl, ?_⟩
  · intro w hw hne
    unfold inPartial at hw
    simp only [List.any_nil, Bool.or_false, decide_eq_true_eq] at hw
    exact False.elim (hne hw)
  · simp [PhiPartial, subsetCard_false]

private theorem partialRealizes_nil_2 {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r u : Fin n) :
    PartialRealizes G hT r u [] 2 1 := by
  refine ⟨fun w => decide (w = u), ?_, ?_, (by simp [StateCond]), ?_⟩
  · intro w hw
    unfold inPartial
    simp only [decide_eq_true_eq] at hw
    simp [hw]
  · intro w hw hne
    unfold inPartial at hw
    simp only [List.any_nil, Bool.or_false, decide_eq_true_eq] at hw
    exact False.elim (hne hw)
  · simp [PhiPartial, subsetCard_singleton]

private abbrev ValidTrans (sc sv s' : Fin 4) : Prop :=
  (sc.val = 0 ∧ sv.val = 1 ∧ s'.val = 0) ∨
  (sc.val = 1 ∧ sv.val = 1 ∧ s'.val = 1) ∨
  (sc.val = 1 ∧ sv.val = 3 ∧ s'.val = 1) ∨
  (sc.val = 0 ∧ sv.val = 3 ∧ s'.val = 1) ∨
  (sc.val = 2 ∧ sv.val = 0 ∧ s'.val = 2) ∨
  (sc.val = 2 ∧ sv.val = 1 ∧ s'.val = 2) ∨
  (sc.val = 3 ∧ sv.val = 0 ∧ s'.val = 3) ∨
  (sc.val = 3 ∧ sv.val = 1 ∧ s'.val = 3) ∨
  (sc.val = 3 ∧ sv.val = 2 ∧ s'.val = 3) ∨
  (sc.val = 3 ∧ sv.val = 3 ∧ s'.val = 3) ∨
  (sc.val = 2 ∧ sv.val = 2 ∧ s'.val = 3) ∨
  (sc.val = 2 ∧ sv.val = 3 ∧ s'.val = 3)

private theorem partialRealizes_cons {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r u v : Fin n} {cs : List (Fin n)} {sc sv s' : Fin 4} {tc tv : Int}
    (hch : isChild G hT r u v = true) (hnot : v ∉ cs)
    (hcs : ∀ c ∈ cs, isChild G hT r u c = true)
    (hcur : PartialRealizes G hT r u cs sc tc)
    (hv : Realizes G hT r v sv tv)
    (htr : ValidTrans sc sv s') :
    PartialRealizes G hT r u (v :: cs) s'
      (tc + tv - if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0) := by
  rcases hcur with ⟨Dc, hsup_c, hdom_c, hst_c, hcost_c⟩
  rcases hv with ⟨Dv, hsup_v, hdom_v, hst_v, hcost_v⟩
  have hsup_v' : ∀ w, Dv w = true → inSubtree G hT r v w = true := by
    intro w hw; rw [← inPartial_children_eq hT r v w]; exact hsup_v w hw
  have hdom_v' : ∀ w, inSubtree G hT r v w = true → w ≠ v →
      ∃ x, inSubtree G hT r v x = true ∧ Dv x = true ∧ G.adj w x = true := by
    intro w hw hne
    rw [← inPartial_children_eq hT r v w] at hw
    rcases hdom_v w hw hne with ⟨x, hx, hdx, hadj⟩
    rw [inPartial_children_eq hT r v x] at hx
    exact ⟨x, hx, hdx, hadj⟩
  have hu_not_sub_v : inSubtree G hT r v u = false := by
    apply Bool.eq_false_iff.mpr
    intro hin
    have hst := (inSubtree_strict_iff_child hT r u u).mpr ⟨v, hch, hin⟩
    exact hst.2 rfl
  have hvu : v ≠ u := by
    intro heq; subst heq
    have := inSubtree_self hT r v
    rw [hu_not_sub_v] at this; cases this
  have hdisj_sets : ∀ w, inPartial G hT r u cs w = true → inSubtree G hT r v w = true → False := by
    intro w hw1 hw2
    unfold inPartial at hw1
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hw1
    rcases hw1 with rfl | ⟨c, hc, hcw⟩
    · rw [hu_not_sub_v] at hw2; cases hw2
    · have hcv : c = v := inSubtree_children_disjoint hT (hcs c hc) hch hcw hw2
      subst hcv; exact hnot hc
  have hdisj_D : ∀ w, Dc w = true → Dv w = true → False :=
    fun w h1 h2 => hdisj_sets w (hsup_c w h1) (hsup_v' w h2)
  have hDv_u : Dv u = false := by
    apply Bool.eq_false_iff.mpr
    intro h; have := hsup_v' u h; rw [hu_not_sub_v] at this; cases this
  have hDc_v : Dc v = false := by
    apply Bool.eq_false_iff.mpr
    intro h; exact hdisj_sets v (hsup_c v h) (inSubtree_self hT r v)
  have hadj_uv : G.adj u v = true := by
    unfold isChild at hch; exact ((Bool.and_eq_true ..).mp hch).1
  have hadj_vu : G.adj v u = true := by rw [G.symm]; exact hadj_uv
  let D : Fin n → Bool := fun w => Dc w || Dv w
  have hin_c : ∀ w, inPartial G hT r u cs w = true → inPartial G hT r u (v :: cs) w = true := by
    intro w hw; unfold inPartial at hw ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_cons] at hw ⊢
    rcases hw with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr h)
  have hin_v : ∀ w, inSubtree G hT r v w = true → inPartial G hT r u (v :: cs) w = true := by
    intro w hw; unfold inPartial
    simp only [Bool.or_eq_true, List.any_cons]
    exact Or.inr (Or.inl hw)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · -- Support
    intro w hw
    simp only [D, Bool.or_eq_true] at hw
    rcases hw with h1 | h2
    · exact hin_c w (hsup_c w h1)
    · exact hin_v w (hsup_v' w h2)
  · -- Strict descendants of u dominated
    intro w hw hwu
    unfold inPartial at hw
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_cons] at hw
    rcases hw with rfl | hvw | hcs_w
    · exact False.elim (hwu rfl)
    · by_cases hwv : w = v
      · subst hwv
        -- Need a neighbor of v in D: either u ∈ D (when sc ∈ {2,3}) or x ∈ subtree v (when sv ∈ {1,3})
        have hdom_v_case : (Dc u = true) ∨ (∃ x, inSubtree G hT r w x = true ∧ Dv x = true ∧ G.adj w x = true) := by
          rcases htr with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
                          ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
                          ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · right; unfold StateCond at hst_v; rw [h2] at hst_v
            rcases hst_v.2 with ⟨x, hx, hdx, ha⟩; rw [inPartial_children_eq] at hx; exact ⟨x, hx, hdx, ha⟩
          · right; unfold StateCond at hst_v; rw [h2] at hst_v
            rcases hst_v.2 with ⟨x, hx, hdx, ha⟩; rw [inPartial_children_eq] at hx; exact ⟨x, hx, hdx, ha⟩
          · right; unfold StateCond at hst_v; rw [h2] at hst_v
            rcases hst_v.2 with ⟨x, hx, hdx, ha⟩; rw [inPartial_children_eq] at hx; exact ⟨x, hx, hdx, ha⟩
          · right; unfold StateCond at hst_v; rw [h2] at hst_v
            rcases hst_v.2 with ⟨x, hx, hdx, ha⟩; rw [inPartial_children_eq] at hx; exact ⟨x, hx, hdx, ha⟩
          · left; unfold StateCond at hst_c; rw [h1] at hst_c; exact hst_c
          · left; unfold StateCond at hst_c; rw [h1] at hst_c; exact hst_c
          · left; unfold StateCond at hst_c; rw [h1] at hst_c; exact hst_c.1
          · left; unfold StateCond at hst_c; rw [h1] at hst_c; exact hst_c.1
          · left; unfold StateCond at hst_c; rw [h1] at hst_c; exact hst_c.1
          · left; unfold StateCond at hst_c; rw [h1] at hst_c; exact hst_c.1
          · left; unfold StateCond at hst_c; rw [h1] at hst_c; exact hst_c
          · left; unfold StateCond at hst_c; rw [h1] at hst_c; exact hst_c
        rcases hdom_v_case with hcu | ⟨x, hx, hdx, ha⟩
        · exact ⟨u, by simp [inPartial], by simp [D, hcu], hadj_vu⟩
        · exact ⟨x, hin_v x hx, by simp [D, hdx], ha⟩
      · rcases hdom_v' w hvw hwv with ⟨x, hx, hdx, ha⟩
        exact ⟨x, hin_v x hx, by simp [D, hdx], ha⟩
    · have hw_c : inPartial G hT r u cs w = true := by
        unfold inPartial; simp [hcs_w]
      rcases hdom_c w hw_c hwu with ⟨x, hx, hdx, ha⟩
      exact ⟨x, hin_c x hx, by simp [D, hdx], ha⟩
  · -- StateCond at u
    unfold StateCond at hst_c hst_v ⊢
    rcases htr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rw [h1] at hst_c <;> rw [h2] at hst_v <;> rw [h3] <;> simp only at hst_c hst_v ⊢
    · simp [D, hst_c, hDv_u]
    · refine ⟨by simp [D, hst_c.1, hDv_u], ?_⟩
      rcases hst_c.2 with ⟨x, hx, hdx, ha⟩
      exact ⟨x, hin_c x hx, by simp [D, hdx], ha⟩
    · refine ⟨by simp [D, hst_c.1, hDv_u], ?_⟩
      rcases hst_c.2 with ⟨x, hx, hdx, ha⟩
      exact ⟨x, hin_c x hx, by simp [D, hdx], ha⟩
    · refine ⟨by simp [D, hst_c, hDv_u], ?_⟩
      exact ⟨v, hin_v v (inSubtree_self hT r v), by simp [D, hst_v.1], hadj_uv⟩
    · simp [D, hst_c]
    · simp [D, hst_c]
    · refine ⟨by simp [D, hst_c.1], ?_⟩
      rcases hst_c.2 with ⟨x, hx, hdx, ha⟩
      exact ⟨x, hin_c x hx, by simp [D, hdx], ha⟩
    · refine ⟨by simp [D, hst_c.1], ?_⟩
      rcases hst_c.2 with ⟨x, hx, hdx, ha⟩
      exact ⟨x, hin_c x hx, by simp [D, hdx], ha⟩
    · refine ⟨by simp [D, hst_c.1], ?_⟩
      rcases hst_c.2 with ⟨x, hx, hdx, ha⟩
      exact ⟨x, hin_c x hx, by simp [D, hdx], ha⟩
    · refine ⟨by simp [D, hst_c.1], ?_⟩
      rcases hst_c.2 with ⟨x, hx, hdx, ha⟩
      exact ⟨x, hin_c x hx, by simp [D, hdx], ha⟩
    · refine ⟨by simp [D, hst_c], ?_⟩
      exact ⟨v, hin_v v (inSubtree_self hT r v), by simp [D, hst_v], hadj_uv⟩
    · refine ⟨by simp [D, hst_c], ?_⟩
      exact ⟨v, hin_v v (inSubtree_self hT r v), by simp [D, hst_v.1], hadj_uv⟩
  · -- Cost bound
    have hcard : subsetCard D = subsetCard Dc + subsetCard Dv :=
      subsetCard_disjoint_or Dc Dv hdisj_D
    have hphi_v : PhiPartial G hT r v (children G hT r v) = Phi G hT r v :=
      (Phi_eq_one_add_sum_children hT r v).symm
    rw [hphi_v] at hcost_v
    have hphi_cons : PhiPartial G hT r u (v :: cs) =
        PhiPartial G hT r u cs + Phi G hT r v +
        if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0 := by
      unfold PhiPartial; simp only [List.map_cons, List.sum_cons]; omega
    rw [hcard, hphi_cons]
    split <;> omega

/-! #### Abstract 4-State Finite-Automaton Closure Lemmas -/

private def Combine (P Q R : Fin 4 → Int → Prop) : Prop :=
  ∀ (sc sv s' : Fin 4) (tc tv : Int), ValidTrans sc sv s' → P sc tc → Q sv tv → R s' (tc + tv)

private def Mono (R : Fin 4 → Int → Prop) : Prop :=
  ∀ (s : Fin 4) (t t' : Int), t ≤ t' → R s t → R s t'

private def IsS1 (P : Fin 4 → Int → Prop) : Prop :=
  P 0 (-1) ∧ P 2 1

private def IsS2 (P : Fin 4 → Int → Prop) : Prop :=
  (P 0 (-1) ∧ P 1 1 ∧ P 2 1 ∧ P 3 3) ∨
  (P 0 0 ∧ P 1 0 ∧ P 2 2 ∧ P 3 2) ∨
  (P 1 1 ∧ P 3 1) ∨
  (P 2 0 ∧ P 3 2)

private def IsS2Shift (P : Fin 4 → Int → Prop) : Prop :=
  (P 0 (-2) ∧ P 1 0 ∧ P 2 0 ∧ P 3 2) ∨
  (P 0 (-1) ∧ P 1 (-1) ∧ P 2 1 ∧ P 3 1) ∨
  (P 1 0 ∧ P 3 0) ∨
  (P 2 (-1) ∧ P 3 1)

private def IsS3 (P : Fin 4 → Int → Prop) : Prop :=
  (P 1 (-1) ∧ P 3 1) ∨
  (P 2 (-1) ∧ P 3 1) ∨
  P 3 0

private def IsM0 (P : Fin 4 → Int → Prop) : Prop :=
  P 2 0 ∧ P 3 2

private def IsA (Q : Fin 4 → Int → Prop) : Prop :=
  IsS1 Q ∨ IsS2Shift Q ∨ IsS3 Q

private theorem shift_IsS2 {Q : Fin 4 → Int → Prop} (h : IsS2 Q) :
    IsS2Shift (fun s t => Q s (t + 1)) := by
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact Or.inl ⟨h0, h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h3⟩))

private theorem step_S2 {P Q R : Fin 4 → Int → Prop}
    (hP : IsS1 P) (hQ : IsS1 Q ∨ IsS2 Q ∨ IsS3 Q) (hC : Combine P Q R) (hM : Mono R) :
    IsS2 R := by
  rcases hP with ⟨p0, p2⟩
  rcases hQ with ⟨q0, q2⟩ | hQ2 | hQ3
  · -- S1 + S1 -> T2_3 (2: 0, 3: 2)
    exact Or.inr (Or.inr (Or.inr ⟨hC 2 0 2 1 (-1) (by decide) p2 q0, hC 2 2 3 1 1 (by decide) p2 q2⟩))
  · rcases hQ2 with ⟨q0, q1, q2, q3⟩ | ⟨q0, q1, q2, q3⟩ | ⟨q1, q3⟩ | ⟨q2, q3⟩
    · -- S1 + T2_0 -> T2_3 (2: 0, 3: 2)
      exact Or.inr (Or.inr (Or.inr ⟨hC 2 0 2 1 (-1) (by decide) p2 q0, hC 2 2 3 1 1 (by decide) p2 q2⟩))
    · -- S1 + T2_1 -> T2_0 (-1, 1, 1, 3)
      exact Or.inl ⟨hC 0 1 0 (-1) 0 (by decide) p0 q1, hC 0 3 1 (-1) 2 (by decide) p0 q3,
        hC 2 0 2 1 0 (by decide) p2 q0, hC 2 2 3 1 2 (by decide) p2 q2⟩
    · -- S1 + T2_2 -> T2_1 (0, 0, 2, 2)
      exact Or.inr (Or.inl ⟨hC 0 1 0 (-1) 1 (by decide) p0 q1, hC 0 3 1 (-1) 1 (by decide) p0 q3,
        hC 2 1 2 1 1 (by decide) p2 q1, hC 2 3 3 1 1 (by decide) p2 q3⟩)
    · -- S1 + T2_3 -> T2_2 (1: 1, 3: 1)
      exact Or.inr (Or.inr (Or.inl ⟨hC 0 3 1 (-1) 2 (by decide) p0 q3, hC 2 2 3 1 0 (by decide) p2 q2⟩))
  · rcases hQ3 with ⟨q1, q3⟩ | ⟨q2, q3⟩ | q3
    · -- S1 + T3_0 -> T2_3 (2: 0, 3: 2)
      exact Or.inr (Or.inr (Or.inr ⟨hC 2 1 2 1 (-1) (by decide) p2 q1, hC 2 3 3 1 1 (by decide) p2 q3⟩))
    · -- S1 + T3_1 -> T2_2 (1: 0≤1, 3: 0≤1)
      exact Or.inr (Or.inr (Or.inl ⟨hM 1 0 1 (by omega) (hC 0 3 1 (-1) 1 (by decide) p0 q3),
        hM 3 0 1 (by omega) (hC 2 2 3 1 (-1) (by decide) p2 q2)⟩))
    · -- S1 + T3_2 -> T2_2 (1: -1≤1, 3: 1≤1)
      exact Or.inr (Or.inr (Or.inl ⟨hM 1 (-1) 1 (by omega) (hC 0 3 1 (-1) 0 (by decide) p0 q3),
        hC 2 3 3 1 0 (by decide) p2 q3⟩))

private theorem step_base_A {P Q R : Fin 4 → Int → Prop}
    (hP : IsS1 P) (hQ : IsA Q) (hC : Combine P Q R) (_hM : Mono R) :
    IsM0 R ∨ IsS3 R := by
  rcases hP with ⟨p0, p2⟩
  rcases hQ with ⟨q0, q2⟩ | hQ2 | hQ3
  · exact Or.inl ⟨hC 2 0 2 1 (-1) (by decide) p2 q0, hC 2 2 3 1 1 (by decide) p2 q2⟩
  · rcases hQ2 with ⟨q0, _, q2, _⟩ | ⟨q0, _, q2, _⟩ | ⟨_, q3⟩ | ⟨q2, _⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hC 2 0 2 1 (-2) (by decide) p2 q0, hC 2 2 3 1 0 (by decide) p2 q2⟩))
    · exact Or.inl ⟨hC 2 0 2 1 (-1) (by decide) p2 q0, hC 2 2 3 1 1 (by decide) p2 q2⟩
    · exact Or.inr (Or.inl ⟨hC 0 3 1 (-1) 0 (by decide) p0 q3, hC 2 3 3 1 0 (by decide) p2 q3⟩)
    · exact Or.inr (Or.inr (Or.inr (hC 2 2 3 1 (-1) (by decide) p2 q2)))
  · rcases hQ3 with ⟨q1, q3⟩ | ⟨q2, _⟩ | q3
    · exact Or.inl ⟨hC 2 1 2 1 (-1) (by decide) p2 q1, hC 2 3 3 1 1 (by decide) p2 q3⟩
    · exact Or.inr (Or.inr (Or.inr (hC 2 2 3 1 (-1) (by decide) p2 q2)))
    · exact Or.inr (Or.inl ⟨hC 0 3 1 (-1) 0 (by decide) p0 q3, hC 2 3 3 1 0 (by decide) p2 q3⟩)

private theorem step_M0_A {P Q R : Fin 4 → Int → Prop}
    (hP : IsM0 P) (hQ : IsA Q) (hC : Combine P Q R) (hM : Mono R) :
    IsS3 R := by
  rcases hP with ⟨p2, _⟩
  rcases hQ with ⟨q0, q2⟩ | hQ2 | hQ3
  · exact Or.inr (Or.inl ⟨hC 2 0 2 0 (-1) (by decide) p2 q0, hC 2 2 3 0 1 (by decide) p2 q2⟩)
  · rcases hQ2 with ⟨_, _, q2, _⟩ | ⟨q0, _, q2, _⟩ | ⟨_, q3⟩ | ⟨q2, _⟩
    · exact Or.inr (Or.inr (hC 2 2 3 0 0 (by decide) p2 q2))
    · exact Or.inr (Or.inl ⟨hC 2 0 2 0 (-1) (by decide) p2 q0, hC 2 2 3 0 1 (by decide) p2 q2⟩)
    · exact Or.inr (Or.inr (hC 2 3 3 0 0 (by decide) p2 q3))
    · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 2 2 3 0 (-1) (by decide) p2 q2)))
  · rcases hQ3 with ⟨q1, q3⟩ | ⟨q2, _⟩ | q3
    · exact Or.inr (Or.inl ⟨hC 2 1 2 0 (-1) (by decide) p2 q1, hC 2 3 3 0 1 (by decide) p2 q3⟩)
    · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 2 2 3 0 (-1) (by decide) p2 q2)))
    · exact Or.inr (Or.inr (hC 2 3 3 0 0 (by decide) p2 q3))

private theorem step_S3_A {P Q R : Fin 4 → Int → Prop}
    (hP : IsS3 P) (hQ : IsA Q) (hC : Combine P Q R) (hM : Mono R) :
    IsS3 R := by
  rcases hP with ⟨p1, p3⟩ | ⟨p2, _⟩ | p3
  · -- T3_0: (1: -1, 3: 1)
    rcases hQ with ⟨q0, _⟩ | hQ2 | hQ3
    · exact Or.inr (Or.inr (hC 3 0 3 1 (-1) (by decide) p3 q0))
    · rcases hQ2 with ⟨q0, _, _, _⟩ | ⟨q0, _, _, _⟩ | ⟨q1, q3⟩ | ⟨q2, _⟩
      · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 3 0 3 1 (-2) (by decide) p3 q0)))
      · exact Or.inr (Or.inr (hC 3 0 3 1 (-1) (by decide) p3 q0))
      · exact Or.inl ⟨hC 1 1 1 (-1) 0 (by decide) p1 q1, hC 3 3 3 1 0 (by decide) p3 q3⟩
      · exact Or.inr (Or.inr (hC 3 2 3 1 (-1) (by decide) p3 q2))
    · rcases hQ3 with ⟨q1, _⟩ | ⟨q2, _⟩ | q3
      · exact Or.inr (Or.inr (hC 3 1 3 1 (-1) (by decide) p3 q1))
      · exact Or.inr (Or.inr (hC 3 2 3 1 (-1) (by decide) p3 q2))
      · exact Or.inl ⟨hC 1 3 1 (-1) 0 (by decide) p1 q3, hC 3 3 3 1 0 (by decide) p3 q3⟩
  · -- T3_1: (2: -1, 3: 1)
    rcases hQ with ⟨_, q2⟩ | hQ2 | hQ3
    · exact Or.inr (Or.inr (hC 2 2 3 (-1) 1 (by decide) p2 q2))
    · rcases hQ2 with ⟨_, _, q2, _⟩ | ⟨_, _, q2, _⟩ | ⟨_, q3⟩ | ⟨q2, _⟩
      · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 2 2 3 (-1) 0 (by decide) p2 q2)))
      · exact Or.inr (Or.inr (hC 2 2 3 (-1) 1 (by decide) p2 q2))
      · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 2 3 3 (-1) 0 (by decide) p2 q3)))
      · exact Or.inr (Or.inr (hM 3 (-2) 0 (by omega) (hC 2 2 3 (-1) (-1) (by decide) p2 q2)))
    · rcases hQ3 with ⟨_, q3⟩ | ⟨q2, _⟩ | q3
      · exact Or.inr (Or.inr (hC 2 3 3 (-1) 1 (by decide) p2 q3))
      · exact Or.inr (Or.inr (hM 3 (-2) 0 (by omega) (hC 2 2 3 (-1) (-1) (by decide) p2 q2)))
      · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 2 3 3 (-1) 0 (by decide) p2 q3)))
  · -- T3_2: (3: 0)
    rcases hQ with ⟨q0, _⟩ | hQ2 | hQ3
    · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 3 0 3 0 (-1) (by decide) p3 q0)))
    · rcases hQ2 with ⟨q0, _, _, _⟩ | ⟨q0, _, _, _⟩ | ⟨q1, _⟩ | ⟨q2, _⟩
      · exact Or.inr (Or.inr (hM 3 (-2) 0 (by omega) (hC 3 0 3 0 (-2) (by decide) p3 q0)))
      · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 3 0 3 0 (-1) (by decide) p3 q0)))
      · exact Or.inr (Or.inr (hC 3 1 3 0 0 (by decide) p3 q1))
      · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 3 2 3 0 (-1) (by decide) p3 q2)))
    · rcases hQ3 with ⟨q1, _⟩ | ⟨q2, _⟩ | q3
      · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 3 1 3 0 (-1) (by decide) p3 q1)))
      · exact Or.inr (Or.inr (hM 3 (-1) 0 (by omega) (hC 3 2 3 0 (-1) (by decide) p3 q2)))
      · exact Or.inr (Or.inr (hC 3 3 3 0 0 (by decide) p3 q3))

private theorem step_root {P Q R : Fin 4 → Int → Prop}
    (hP : IsS3 P) (hQ : IsA Q) (hC : Combine P Q R) (hM : Mono R) :
    R 1 0 ∨ R 3 0 := by
  rcases hP with ⟨p1, p3⟩ | ⟨p2, _⟩ | p3
  · rcases hQ with ⟨q0, _⟩ | hQ2 | hQ3
    · exact Or.inr (hC 3 0 3 1 (-1) (by decide) p3 q0)
    · rcases hQ2 with ⟨q0, _, _, _⟩ | ⟨q0, _, _, _⟩ | ⟨q1, _⟩ | ⟨q2, _⟩
      · exact Or.inr (hM 3 (-1) 0 (by omega) (hC 3 0 3 1 (-2) (by decide) p3 q0))
      · exact Or.inr (hC 3 0 3 1 (-1) (by decide) p3 q0)
      · exact Or.inl (hM 1 (-1) 0 (by omega) (hC 1 1 1 (-1) 0 (by decide) p1 q1))
      · exact Or.inr (hC 3 2 3 1 (-1) (by decide) p3 q2)
    · rcases hQ3 with ⟨q1, _⟩ | ⟨q2, _⟩ | q3
      · exact Or.inr (hC 3 1 3 1 (-1) (by decide) p3 q1)
      · exact Or.inr (hC 3 2 3 1 (-1) (by decide) p3 q2)
      · exact Or.inl (hM 1 (-1) 0 (by omega) (hC 1 3 1 (-1) 0 (by decide) p1 q3))
  · rcases hQ with ⟨_, q2⟩ | hQ2 | hQ3
    · exact Or.inr (hC 2 2 3 (-1) 1 (by decide) p2 q2)
    · rcases hQ2 with ⟨_, _, q2, _⟩ | ⟨_, _, q2, _⟩ | ⟨_, q3⟩ | ⟨q2, _⟩
      · exact Or.inr (hM 3 (-1) 0 (by omega) (hC 2 2 3 (-1) 0 (by decide) p2 q2))
      · exact Or.inr (hC 2 2 3 (-1) 1 (by decide) p2 q2)
      · exact Or.inr (hM 3 (-1) 0 (by omega) (hC 2 3 3 (-1) 0 (by decide) p2 q3))
      · exact Or.inr (hM 3 (-2) 0 (by omega) (hC 2 2 3 (-1) (-1) (by decide) p2 q2))
    · rcases hQ3 with ⟨_, q3⟩ | ⟨q2, _⟩ | q3
      · exact Or.inr (hC 2 3 3 (-1) 1 (by decide) p2 q3)
      · exact Or.inr (hM 3 (-2) 0 (by omega) (hC 2 2 3 (-1) (-1) (by decide) p2 q2))
      · exact Or.inr (hM 3 (-1) 0 (by omega) (hC 2 3 3 (-1) 0 (by decide) p2 q3))
  · rcases step_S3_A (Or.inr (Or.inr p3)) hQ hC hM with ⟨r1, _⟩ | ⟨_, _⟩ | r3
    · exact Or.inl (hM 1 (-1) 0 (by omega) r1)
    · exact Or.inr (by
        rcases hQ with ⟨q0, _⟩ | hQ2 | hQ3
        · exact hM 3 (-1) 0 (by omega) (hC 3 0 3 0 (-1) (by decide) p3 q0)
        · rcases hQ2 with ⟨q0, _, _, _⟩ | ⟨q0, _, _, _⟩ | ⟨q1, _⟩ | ⟨q2, _⟩
          · exact hM 3 (-2) 0 (by omega) (hC 3 0 3 0 (-2) (by decide) p3 q0)
          · exact hM 3 (-1) 0 (by omega) (hC 3 0 3 0 (-1) (by decide) p3 q0)
          · exact hC 3 1 3 0 0 (by decide) p3 q1
          · exact hM 3 (-1) 0 (by omega) (hC 3 2 3 0 (-1) (by decide) p3 q2)
        · rcases hQ3 with ⟨q1, _⟩ | ⟨q2, _⟩ | q3
          · exact hM 3 (-1) 0 (by omega) (hC 3 1 3 0 (-1) (by decide) p3 q1)
          · exact hM 3 (-1) 0 (by omega) (hC 3 2 3 0 (-1) (by decide) p3 q2)
          · exact hC 3 3 3 0 0 (by decide) p3 q3)
    · exact Or.inr r3

private theorem fold_S3 {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r u : Fin n} (_hdu : degree G u ≠ 2)
    (cs : List (Fin n)) (hnd : cs.Nodup) (hlen : 2 ≤ cs.length)
    (hcs : ∀ v ∈ cs, isChild G hT r u v = true)
    (hA : ∀ v ∈ cs, IsA (fun s t => Realizes G hT r v s
      (t + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0))) :
    IsS3 (PartialRealizes G hT r u cs) := by
  induction cs with
  | nil => simp at hlen
  | cons v vs ih =>
    have hv_ch : isChild G hT r u v = true := hcs v (List.mem_cons_self ..)
    have hv_not : v ∉ vs := (List.nodup_cons.mp hnd).1
    have hvs_nd : vs.Nodup := (List.nodup_cons.mp hnd).2
    have hvs_ch : ∀ c ∈ vs, isChild G hT r u c = true := fun c hc => hcs c (List.mem_cons_of_mem v hc)
    have hvs_A : ∀ c ∈ vs, IsA (fun s t => Realizes G hT r c s
        (t + if degree G c = 2 ∧ degree G u ≠ 2 then 1 else 0)) :=
      fun c hc => hA c (List.mem_cons_of_mem v hc)
    have hv_A := hA v (List.mem_cons_self ..)
    have hComb : Combine (PartialRealizes G hT r u vs)
        (fun s t => Realizes G hT r v s (t + if degree G v = 2 ∧ degree G u ≠ 2 then 1 else 0))
        (PartialRealizes G hT r u (v :: vs)) := by
      intro sc sv s' tc tv htr hcur hvv
      have hres := partialRealizes_cons hT hv_ch hv_not hvs_ch hcur hvv htr
      have heq : tc + (tv + if degree G v = 2 ∧ degree G u ≠ 2 then (1 : Int) else 0) -
          (if degree G v = 2 ∧ degree G u ≠ 2 then (1 : Int) else 0) = tc + tv := by omega
      rw [heq] at hres
      exact hres
    have hMono : Mono (PartialRealizes G hT r u (v :: vs)) :=
      fun _ _ _ hle h => partialRealizes_mono hle h
    by_cases hvs2 : 2 ≤ vs.length
    · exact step_S3_A (ih hvs_nd hvs2 hvs_ch hvs_A) hv_A hComb hMono
    · cases vs with
      | nil => simp at hlen
      | cons w ws =>
        cases ws with
        | cons _ _ => simp at hvs2
        | nil =>
          have hw_ch : isChild G hT r u w = true := hvs_ch w (List.mem_cons_self ..)
          have hw_A := hvs_A w (List.mem_cons_self ..)
          have hComb1 : Combine (PartialRealizes G hT r u [])
              (fun s t => Realizes G hT r w s (t + if degree G w = 2 ∧ degree G u ≠ 2 then 1 else 0))
              (PartialRealizes G hT r u [w]) := by
            intro sc sv s' tc tv htr hcur hww
            have hres := partialRealizes_cons hT hw_ch (by simp) (by intro _ h; simp at h) hcur hww htr
            have heq : tc + (tv + if degree G w = 2 ∧ degree G u ≠ 2 then (1 : Int) else 0) -
                (if degree G w = 2 ∧ degree G u ≠ 2 then (1 : Int) else 0) = tc + tv := by omega
            rw [heq] at hres
            exact hres
          have hMono1 : Mono (PartialRealizes G hT r u [w]) :=
            fun _ _ _ hle h => partialRealizes_mono hle h
          have hbase : IsS1 (PartialRealizes G hT r u []) :=
            ⟨partialRealizes_nil_0 hT r u, partialRealizes_nil_2 hT r u⟩
          rcases step_base_A hbase hw_A hComb1 hMono1 with hm0 | hs3
          · exact step_M0_A hm0 hv_A hComb hMono
          · exact step_S3_A hs3 hv_A hComb hMono

private theorem nonroot_automaton {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r : Fin n) :
    ∀ k (u : Fin n), n - depth G hT r u ≤ k → u ≠ r →
      ((degree G u = 1 ∧ IsS1 (Realizes G hT r u)) ∨
       (degree G u = 2 ∧ IsS2 (Realizes G hT r u)) ∨
       (3 ≤ degree G u ∧ IsS3 (Realizes G hT r u))) := by
  intro k
  induction k with
  | zero =>
    intro u hle _
    have := depth_lt_n hT r u
    omega
  | succ k ih =>
    intro u hle hne
    have hdeg := degree_nonroot_eq_children_length_add_one hT hne
    have hchild_ih : ∀ v ∈ children G hT r u,
        (degree G v = 1 ∧ IsS1 (Realizes G hT r v)) ∨
        (degree G v = 2 ∧ IsS2 (Realizes G hT r v)) ∨
        (3 ≤ degree G v ∧ IsS3 (Realizes G hT r v)) := by
      intro v hv
      have hch : isChild G hT r u v = true := (List.mem_filter.mp hv).2
      have hdv : depth G hT r v = depth G hT r u + 1 := by
        unfold isChild at hch; exact of_decide_eq_true ((Bool.and_eq_true ..).mp hch).2
      have hvr : v ≠ r := by
        intro h; subst h
        have hdr : depth G hT v v = 0 := by unfold depth; rw [pathFrom_self]; rfl
        omega
      have hlt := depth_lt_n hT r v
      exact ih v (by omega) hvr
    cases hcs : children G hT r u with
    | nil =>
      left
      refine ⟨by rw [hdeg, hcs]; rfl, ?_⟩
      unfold Realizes; rw [hcs]
      exact ⟨partialRealizes_nil_0 hT r u, partialRealizes_nil_2 hT r u⟩
    | cons v vs =>
      cases vs with
      | nil =>
        right; left
        have hdu2 : degree G u = 2 := by rw [hdeg, hcs]; rfl
        refine ⟨hdu2, ?_⟩
        unfold Realizes; rw [hcs]
        have hv_mem : v ∈ children G hT r u := by rw [hcs]; exact List.mem_cons_self ..
        have hv_ch : isChild G hT r u v = true := (List.mem_filter.mp hv_mem).2
        have hQ : IsS1 (Realizes G hT r v) ∨ IsS2 (Realizes G hT r v) ∨ IsS3 (Realizes G hT r v) := by
          rcases hchild_ih v hv_mem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hComb : Combine (PartialRealizes G hT r u []) (Realizes G hT r v)
            (PartialRealizes G hT r u [v]) := by
          intro sc sv s' tc tv htr hcur hvv
          have hres := partialRealizes_cons hT hv_ch (by simp) (by intro _ h; simp at h) hcur hvv htr
          have hcond : ¬(degree G v = 2 ∧ degree G u ≠ 2) := fun h => h.2 hdu2
          rw [ite_eq_right_iff.mpr (fun hy => False.elim (hcond hy))] at hres
          simpa using hres
        exact step_S2 ⟨partialRealizes_nil_0 hT r u, partialRealizes_nil_2 hT r u⟩
          hQ hComb (fun _ _ _ hle' h => partialRealizes_mono hle' h)
      | cons w ws =>
        right; right
        have hdu3 : 3 ≤ degree G u := by rw [hdeg, hcs]; simp
        have hdu_ne2 : degree G u ≠ 2 := by omega
        refine ⟨hdu3, ?_⟩
        unfold Realizes
        apply fold_S3 hT hdu_ne2 (children G hT r u) ((List.nodup_finRange n).filter _)
          (by rw [hcs]; simp) (fun c hc => (List.mem_filter.mp hc).2)
        intro c hc
        rcases hchild_ih c hc with ⟨hd1, hs1⟩ | ⟨hd2, hs2⟩ | ⟨hd3, hs3⟩
        · left
          have hcond : ¬(degree G c = 2 ∧ degree G u ≠ 2) := fun h => by omega
          simpa [hcond] using hs1
        · right; left
          have hcond : degree G c = 2 ∧ degree G u ≠ 2 := ⟨hd2, hdu_ne2⟩
          have hsh := shift_IsS2 hs2
          simpa [hcond] using hsh
        · right; right
          have hcond : ¬(degree G c = 2 ∧ degree G u ≠ 2) := fun h => by omega
          simpa [hcond] using hs3

theorem nonpath_tree_two_mul_total_dom_le {n : Nat} (G : SimpleGraph n)
    (hT : IsTree G) (hn : 2 < n) (hbranch : ∃ r : Fin n, 3 ≤ degree G r) :
    2 * totalDominationNumber G ≤ n + deg2Components G := by
  rcases hbranch with ⟨r, hr3⟩
  have hr_ne2 : degree G r ≠ 2 := by omega
  have hcs_len : 3 ≤ (children G hT r r).length := by
    rw [← degree_root_eq_children_length hT r]; exact hr3
  have hcs_nd : (children G hT r r).Nodup := (List.nodup_finRange n).filter _
  have hchild_A : ∀ c ∈ children G hT r r, IsA (fun s t => Realizes G hT r c s
      (t + if degree G c = 2 ∧ degree G r ≠ 2 then 1 else 0)) := by
    intro c hc
    have hch : isChild G hT r r c = true := (List.mem_filter.mp hc).2
    have hcr : c ≠ r := by
      intro h; subst h
      have heq := (isChild_iff_pathFrom hT c c c).mp hch
      have hlen := congrArg List.length heq
      simp at hlen
    rcases nonroot_automaton hT r n c (by omega) hcr with ⟨hd1, hs1⟩ | ⟨hd2, hs2⟩ | ⟨hd3, hs3⟩
    · left; have hcond : ¬(degree G c = 2 ∧ degree G r ≠ 2) := fun h => by omega
      simpa [hcond] using hs1
    · right; left; have hcond : degree G c = 2 ∧ degree G r ≠ 2 := ⟨hd2, hr_ne2⟩
      simpa [hcond] using shift_IsS2 hs2
    · right; right; have hcond : ¬(degree G c = 2 ∧ degree G r ≠ 2) := fun h => by omega
      simpa [hcond] using hs3
  cases hcs : children G hT r r with
  | nil => rw [hcs] at hcs_len; simp at hcs_len
  | cons v vs =>
    have hvs_len : 2 ≤ vs.length := by rw [hcs] at hcs_len; simp at hcs_len; omega
    have hvs_nd : vs.Nodup := by rw [hcs] at hcs_nd; exact (List.nodup_cons.mp hcs_nd).2
    have hv_not : v ∉ vs := by rw [hcs] at hcs_nd; exact (List.nodup_cons.mp hcs_nd).1
    have hv_mem : v ∈ children G hT r r := by rw [hcs]; exact List.mem_cons_self ..
    have hv_ch : isChild G hT r r v = true := (List.mem_filter.mp hv_mem).2
    have hvs_ch : ∀ c ∈ vs, isChild G hT r r c = true := fun c hc =>
      (List.mem_filter.mp (show c ∈ children G hT r r by rw [hcs]; exact List.mem_cons_of_mem v hc)).2
    have hvs_A : ∀ c ∈ vs, IsA (fun s t => Realizes G hT r c s
        (t + if degree G c = 2 ∧ degree G r ≠ 2 then 1 else 0)) :=
      fun c hc => hchild_A c (by rw [hcs]; exact List.mem_cons_of_mem v hc)
    have hv_A := hchild_A v (by rw [hcs]; exact List.mem_cons_self ..)
    have hS3_vs : IsS3 (PartialRealizes G hT r r vs) :=
      fold_S3 hT hr_ne2 vs hvs_nd hvs_len hvs_ch hvs_A
    have hComb : Combine (PartialRealizes G hT r r vs)
        (fun s t => Realizes G hT r v s (t + if degree G v = 2 ∧ degree G r ≠ 2 then 1 else 0))
        (PartialRealizes G hT r r (v :: vs)) := by
      intro sc sv s' tc tv htr hcur hvv
      have hres := partialRealizes_cons hT hv_ch hv_not hvs_ch hcur hvv htr
      have heq : tc + (tv + if degree G v = 2 ∧ degree G r ≠ 2 then (1 : Int) else 0) -
          (if degree G v = 2 ∧ degree G r ≠ 2 then (1 : Int) else 0) = tc + tv := by omega
      rw [heq] at hres
      exact hres
    have hwin : PartialRealizes G hT r r (v :: vs) 1 0 ∨ PartialRealizes G hT r r (v :: vs) 3 0 :=
      step_root hS3_vs hv_A hComb (fun _ _ _ hle h => partialRealizes_mono hle h)
    have hphi_r : PhiPartial G hT r r (v :: vs) = n + deg2Components G := by
      rw [← hcs]
      have h1 : PhiPartial G hT r r (children G hT r r) = Phi G hT r r :=
        (Phi_eq_one_add_sum_children hT r r).symm
      rw [h1, Phi_root hT r, deg2Components_eq_topD2 hT hr_ne2]
    have hdom_all : ∀ (s : Fin 4), (s = 1 ∨ s = 3) → PartialRealizes G hT r r (v :: vs) s 0 →
        ∃ D : Fin n → Bool, IsTotalDominatingSet G D ∧ 2 * subsetCard D ≤ n + deg2Components G := by
      intro s hs hpr
      rcases hpr with ⟨D, _, hdom, hst, hcost⟩
      refine ⟨D, ?_, ?_⟩
      · intro w
        by_cases hwr : w = r
        · subst hwr
          rcases hs with rfl | rfl
          · rcases hst.2 with ⟨x, _, hdx, ha⟩; exact ⟨x, hdx, ha⟩
          · rcases hst.2 with ⟨x, _, hdx, ha⟩; exact ⟨x, hdx, ha⟩
        · have hw_in : inPartial G hT r r (v :: vs) w = true := by
            rw [← hcs, inPartial_children_eq, inSubtree_root]
          rcases hdom w hw_in hwr with ⟨x, _, hdx, ha⟩
          exact ⟨x, hdx, ha⟩
      · rw [hphi_r] at hcost; omega
    rcases hwin with h1 | h3
    · rcases hdom_all 1 (Or.inl rfl) h1 with ⟨D, hdom, hcard⟩
      have htd := totalDominationNumber_le_of_exists G D hdom (Nat.le_refl _)
      omega
    · rcases hdom_all 3 (Or.inr rfl) h3 with ⟨D, hdom, hcard⟩
      have htd := totalDominationNumber_le_of_exists G D hdom (Nat.le_refl _)
      omega

/-! ### Section 6: Path Case, Universal Tree Bound, and WOW-II Conjecture 343 -/

private theorem exists_max_on_list {α : Type} (f : α → Nat) {l : List α} (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      intro y hy; simp at hy; subst hy; exact Nat.le_refl _
    | cons b bs =>
      rcases ih (List.cons_ne_nil b bs) with ⟨m, hm, hmax⟩
      by_cases hfa : f m ≤ f a
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        intro y hy
        cases List.mem_cons.mp hy with
        | inl hya => subst hya; exact Nat.le_refl _
        | inr hys => exact Nat.le_trans (hmax y hys) hfa
      · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
        intro y hy
        cases List.mem_cons.mp hy with
        | inl hya => subst hya; omega
        | inr hys => exact hmax y hys

private theorem exists_leaf {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (hn : 2 < n) :
    ∃ l : Fin n, degree G l = 1 := by
  let r₀ : Fin n := ⟨0, by omega⟩
  have hne_fr : List.finRange n ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_finRange] at this; simp at this; omega
  rcases exists_max_on_list (depth G hT r₀) hne_fr with ⟨l, _, hmax⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hv₁_ne : v₁ ≠ r₀ := by
    intro h; have := congrArg Fin.val h; simp [v₁, r₀] at this
  have hd_v₁ : 1 ≤ depth G hT r₀ v₁ := by
    rcases exists_parent hT r₀ v₁ hv₁_ne with ⟨p, hp⟩
    unfold isChild at hp
    have := of_decide_eq_true ((Bool.and_eq_true ..).mp hp).2
    omega
  have hd_l : 1 ≤ depth G hT r₀ l := Nat.le_trans hd_v₁ (hmax v₁ (List.mem_finRange v₁))
  have hl_ne : l ≠ r₀ := by
    intro h; rw [h] at hd_l
    have hdr : depth G hT r₀ r₀ = 0 := by unfold depth; rw [pathFrom_self]; rfl
    omega
  have hcs_nil : children G hT r₀ l = [] := by
    unfold children
    rw [List.filter_eq_nil_iff]
    intro c _ hch
    unfold isChild at hch
    have hdc := of_decide_eq_true ((Bool.and_eq_true ..).mp hch).2
    have hle := hmax c (List.mem_finRange c)
    omega
  refine ⟨l, ?_⟩
  rw [degree_nonroot_eq_children_length_add_one hT hl_ne, hcs_nil]
  rfl

private theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro y
  by_cases hmem : y ∈ (List.finRange n).map f
  · rcases List.mem_map.mp hmem with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩
  · exfalso
    have hnd : ((List.finRange n).map f).Nodup :=
      map_nodup_of_inj_on (List.nodup_finRange n) (fun a _ b _ h => hinj a b h)
    have hsub : ∀ z ∈ (List.finRange n).map f, z ∈ (List.finRange n).erase y := by
      intro z hz
      have hzy : z ≠ y := fun h => hmem (h ▸ hz)
      exact (List.mem_erase_of_ne hzy).mpr (List.mem_finRange z)
    have hle := nodup_sub_length_le hnd hsub
    have hy_mem : y ∈ List.finRange n := List.mem_finRange y
    have herase := List.length_erase_of_mem hy_mem
    have hpos : 0 < (List.finRange n).length := List.length_pos_of_mem hy_mem
    rw [List.length_map, List.length_finRange] at hle
    rw [List.length_finRange] at herase hpos
    omega

private def inPathDom (n d : Nat) : Bool :=
  decide (d % 4 = 1 ∨ d % 4 = 2 ∨ d = n - 2)

private theorem count_mod4_12 (k : Nat) :
    ((List.range k).filter (fun d => decide (d % 4 = 1 ∨ d % 4 = 2))).length =
    2 * (k / 4) + (if k % 4 = 2 then 1 else if k % 4 = 3 then 2 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    by_cases h1 : k % 4 = 1 ∨ k % 4 = 2
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn (decide_eq_true h1)))]
      simp only [List.length_singleton]
      split <;> (try split) <;> (try split) <;> (try split) <;> omega
    · rw [ite_eq_right_iff.mpr (fun hy => False.elim (h1 (of_decide_eq_true hy)))]
      simp only [List.length_nil]
      split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem count_inPathDom_le (n : Nat) :
    ((List.finRange n).filter (fun x => inPathDom n x.val)).length ≤ n / 2 + 1 := by
  have heq : ((List.finRange n).filter (fun x => inPathDom n x.val)).length =
      ((List.range n).filter (fun d => inPathDom n d)).length := by
    have hmap : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [← hmap, List.filter_map, List.length_map]
    rfl
  rw [heq]
  have hsplit := filter_split_count (fun d => inPathDom n d)
    (fun d => decide (d % 4 = 1 ∨ d % 4 = 2)) (List.range n)
  have h1 : (List.range n).filter (fun d => inPathDom n d && decide (d % 4 = 1 ∨ d % 4 = 2)) =
      (List.range n).filter (fun d => decide (d % 4 = 1 ∨ d % 4 = 2)) := by
    apply List.filter_congr; intro d _
    unfold inPathDom
    by_cases h : d % 4 = 1 ∨ d % 4 = 2
    · rcases h with h | h <;> simp [h]
    · simp [h]
  have h2_le : ((List.range n).filter (fun d => inPathDom n d && !decide (d % 4 = 1 ∨ d % 4 = 2))).length ≤
      if (n - 2) % 4 = 1 ∨ (n - 2) % 4 = 2 then 0 else 1 := by
    by_cases hres : (n - 2) % 4 = 1 ∨ (n - 2) % 4 = 2
    · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hres))]
      have hnil : (List.range n).filter (fun d => inPathDom n d && !decide (d % 4 = 1 ∨ d % 4 = 2)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro d _
        unfold inPathDom
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        rintro ⟨(h | h | rfl), hnot⟩
        · exact hnot (Or.inl h)
        · exact hnot (Or.inr h)
        · exact hnot hres
      rw [hnil]; simp
    · rw [ite_eq_right_iff.mpr (fun hy => False.elim (hres hy))]
      have hsub : ∀ d ∈ (List.range n).filter (fun d => inPathDom n d && !decide (d % 4 = 1 ∨ d % 4 = 2)),
          d ∈ [n - 2] := by
        intro d hd
        have hcond := (List.mem_filter.mp hd).2
        unfold inPathDom at hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
        rcases hcond with ⟨(h | h | rfl), hnot⟩
        · exact False.elim (hnot (Or.inl h))
        · exact False.elim (hnot (Or.inr h))
        · exact List.mem_cons_self ..
      have hnd : ((List.range n).filter (fun d => inPathDom n d && !decide (d % 4 = 1 ∨ d % 4 = 2))).Nodup :=
        (List.nodup_range).filter _
      have := nodup_sub_length_le hnd hsub
      simpa using this
  rw [hsplit]
  rw [h1, count_mod4_12 n]
  split at h2_le <;> (split <;> try split) <;> omega

private theorem path_tree_bound {n : Nat} (G : SimpleGraph n)
    (hT : IsTree G) (hn : 2 < n) (hdeg2 : ∀ v : Fin n, degree G v ≤ 2) :
    totalDominationNumber G ≤ n / 2 + 1 ∧ 1 ≤ deg2Components G := by
  rcases exists_leaf hT hn with ⟨l, hdl⟩
  have hch_le1 : ∀ u : Fin n, (children G hT l u).length ≤ 1 := by
    intro u
    by_cases hul : u = l
    · subst hul; rw [← degree_root_eq_children_length hT u]; omega
    · have := degree_nonroot_eq_children_length_add_one hT hul
      have := hdeg2 u
      omega
  have hdepth_inj : ∀ u v : Fin n, depth G hT l u = depth G hT l v → u = v := by
    suffices ∀ k (u v : Fin n), depth G hT l u = k → depth G hT l v = k → u = v from
      fun u v h => this (depth G hT l u) u v rfl h.symm
    intro k
    induction k with
    | zero =>
      intro u v hu hv
      have hzero : ∀ x : Fin n, depth G hT l x = 0 → x = l := by
        intro x hx
        by_cases hxl : x = l
        · exact hxl
        · rcases exists_parent hT l x hxl with ⟨p, hp⟩
          unfold isChild at hp
          have := of_decide_eq_true ((Bool.and_eq_true ..).mp hp).2
          omega
      exact (hzero u hu).trans (hzero v hv).symm
    | succ k ih =>
      intro u v hu hv
      have hul : u ≠ l := by
        intro h; subst h; have : depth G hT u u = 0 := by unfold depth; rw [pathFrom_self]; rfl
        omega
      have hvl : v ≠ l := by
        intro h; subst h; have : depth G hT v v = 0 := by unfold depth; rw [pathFrom_self]; rfl
        omega
      rcases exists_parent hT l u hul with ⟨pu, hpu⟩
      rcases exists_parent hT l v hvl with ⟨pv, hpv⟩
      have hd_pu : depth G hT l pu = k := by
        unfold isChild at hpu; have := of_decide_eq_true ((Bool.and_eq_true ..).mp hpu).2; omega
      have hd_pv : depth G hT l pv = k := by
        unfold isChild at hpv; have := of_decide_eq_true ((Bool.and_eq_true ..).mp hpv).2; omega
      have hpeq : pu = pv := ih pu pv hd_pu hd_pv
      subst hpeq
      have hu_mem : u ∈ children G hT l pu := List.mem_filter.mpr ⟨List.mem_finRange u, hpu⟩
      have hv_mem : v ∈ children G hT l pu := List.mem_filter.mpr ⟨List.mem_finRange v, hpv⟩
      have hle1 := hch_le1 pu
      cases hcs : children G hT l pu with
      | nil => rw [hcs] at hu_mem; simp at hu_mem
      | cons a as =>
        cases as with
        | nil =>
          rw [hcs] at hu_mem hv_mem
          simp at hu_mem hv_mem
          exact hu_mem.trans hv_mem.symm
        | cons _ _ => rw [hcs] at hle1; simp at hle1
  let depthFin : Fin n → Fin n := fun v => ⟨depth G hT l v, depth_lt_n hT l v⟩
  have hdepthFin_inj : ∀ x y, depthFin x = depthFin y → x = y := by
    intro x y h
    exact hdepth_inj x y (congrArg Fin.val h)
  have hdepthFin_surj := fin_surj_of_inj depthFin hdepthFin_inj
  let invDepth : Fin n → Fin n := fun y => Classical.choose (hdepthFin_surj y)
  have hinv_spec : ∀ y : Fin n, depthFin (invDepth y) = y := fun y =>
    Classical.choose_spec (hdepthFin_surj y)
  have hadj_consec : ∀ (k : Nat) (hk : k + 1 < n),
      G.adj (invDepth ⟨k, by omega⟩) (invDepth ⟨k + 1, hk⟩) = true := by
    intro k hk
    let u := invDepth ⟨k, by omega⟩
    let v := invDepth ⟨k + 1, hk⟩
    have hdu : depth G hT l u = k := congrArg Fin.val (hinv_spec ⟨k, by omega⟩)
    have hdv : depth G hT l v = k + 1 := congrArg Fin.val (hinv_spec ⟨k + 1, hk⟩)
    have hvl : v ≠ l := by
      intro h; rw [h] at hdv; have : depth G hT l l = 0 := by unfold depth; rw [pathFrom_self]; rfl
      omega
    rcases exists_parent hT l v hvl with ⟨p, hp⟩
    have hdp : depth G hT l p = k := by
      unfold isChild at hp; have := of_decide_eq_true ((Bool.and_eq_true ..).mp hp).2; omega
    have hpu : p = u := hdepth_inj p u (hdp.trans hdu.symm)
    subst hpu
    unfold isChild at hp
    exact ((Bool.and_eq_true ..).mp hp).1
  -- 1. Total dominating set D
  let D : Fin n → Bool := fun v => inPathDom n (depth G hT l v)
  have hdom : IsTotalDominatingSet G D := by
    intro v
    let d := depth G hT l v
    have hd_lt : d < n := depth_lt_n hT l v
    have hv_eq : invDepth ⟨d, hd_lt⟩ = v :=
      hdepthFin_inj _ _ (hinv_spec ⟨d, hd_lt⟩)
    by_cases hlow : d % 4 = 0 ∨ d % 4 = 1
    · by_cases hnext : d + 1 < n
      · refine ⟨invDepth ⟨d + 1, hnext⟩, ?_, ?_⟩
        · simp only [D, inPathDom, decide_eq_true_eq]
          have hdw : depth G hT l (invDepth ⟨d + 1, hnext⟩) = d + 1 :=
            congrArg Fin.val (hinv_spec ⟨d + 1, hnext⟩)
          rw [hdw]; omega
        · rw [← hv_eq]; exact hadj_consec d hnext
      · have hprev : d - 1 + 1 < n := by omega
        refine ⟨invDepth ⟨d - 1, by omega⟩, ?_, ?_⟩
        · simp only [D, inPathDom, decide_eq_true_eq]
          have hdw : depth G hT l (invDepth ⟨d - 1, by omega⟩) = d - 1 :=
            congrArg Fin.val (hinv_spec ⟨d - 1, by omega⟩)
          rw [hdw]; omega
        · rw [G.symm]
          have h1 := hadj_consec (d - 1) hprev
          have heq : invDepth ⟨d - 1 + 1, hprev⟩ = v := by
            rw [← hv_eq]; congr 1; apply Fin.ext; dsimp only; omega
          rw [heq] at h1; exact h1
    · have hprev : d - 1 + 1 < n := by omega
      refine ⟨invDepth ⟨d - 1, by omega⟩, ?_, ?_⟩
      · simp only [D, inPathDom, decide_eq_true_eq]
        have hdw : depth G hT l (invDepth ⟨d - 1, by omega⟩) = d - 1 :=
          congrArg Fin.val (hinv_spec ⟨d - 1, by omega⟩)
        rw [hdw]; omega
      · rw [G.symm]
        have h1 := hadj_consec (d - 1) hprev
        have heq : invDepth ⟨d - 1 + 1, hprev⟩ = v := by
          rw [← hv_eq]; congr 1; apply Fin.ext; dsimp only; omega
        rw [heq] at h1; exact h1
  have hcard : subsetCard D ≤ n / 2 + 1 := by
    unfold subsetCard
    have hbij : ((List.finRange n).filter (fun v => D v)).length =
        ((List.finRange n).filter (fun x => inPathDom n x.val)).length := by
      apply filter_length_eq_of_bij (fun v => D v) (fun x => inPathDom n x.val) depthFin invDepth
      · intro x hx
        refine ⟨hx, hdepthFin_inj _ _ (hinv_spec (depthFin x))⟩
      · intro y hy
        have hdy : depth G hT l (invDepth y) = y.val := congrArg Fin.val (hinv_spec y)
        refine ⟨by simp only [D, hdy]; exact hy, hinv_spec y⟩
    rw [hbij]
    exact count_inPathDom_le n
  -- 2. At least one D₂ component (invDepth 1 has degree 2)
  have hdeg_u1 : degree G (invDepth ⟨1, by omega⟩) = 2 := by
    let u₁ := invDepth ⟨1, by omega⟩
    let u₂ := invDepth ⟨2, hn⟩
    have hdu1 : depth G hT l u₁ = 1 := congrArg Fin.val (hinv_spec ⟨1, by omega⟩)
    have hdu2 : depth G hT l u₂ = 2 := congrArg Fin.val (hinv_spec ⟨2, hn⟩)
    have hu1_ne : u₁ ≠ l := by
      intro h; rw [h] at hdu1; have : depth G hT l l = 0 := by unfold depth; rw [pathFrom_self]; rfl
      omega
    have hadj12 : G.adj u₁ u₂ = true := hadj_consec 1 hn
    have hch12 : isChild G hT l u₁ u₂ = true := by
      unfold isChild; rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hadj12, by omega⟩
    have hu2_mem : u₂ ∈ children G hT l u₁ := List.mem_filter.mpr ⟨List.mem_finRange u₂, hch12⟩
    have hpos : 1 ≤ (children G hT l u₁).length := List.length_pos_of_mem hu2_mem
    have hdeg := degree_nonroot_eq_children_length_add_one hT hu1_ne
    have hle := hdeg2 u₁
    change degree G u₁ = 2
    omega
  have hc_pos : 1 ≤ deg2Components G := by
    rcases exists_d2CompRep (invDepth ⟨1, by omega⟩) hdeg_u1 with ⟨c, hrep, _⟩
    unfold deg2Components
    letI := Classical.propDecidable
    have hc_mem : c ∈ (List.finRange n).filter (fun v => decide (IsD2CompRep G v)) :=
      List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hrep⟩
    exact List.length_pos_of_mem hc_mem
  exact ⟨totalDominationNumber_le_of_exists G D hdom hcard, hc_pos⟩

theorem tree_total_dom_le_half_add_deg2_components {n : Nat} (G : SimpleGraph n)
    (hT : IsTree G) (hn : 2 < n) :
    totalDominationNumber G ≤ n / 2 + (deg2Components G + 1) / 2 := by
  by_cases hbranch : ∃ r : Fin n, 3 ≤ degree G r
  · have hlin := nonpath_tree_two_mul_total_dom_le G hT hn hbranch
    omega
  · have hdeg2 : ∀ v : Fin n, degree G v ≤ 2 := by
      intro v
      by_cases h3 : 3 ≤ degree G v
      · exact False.elim (hbranch ⟨v, h3⟩)
      · omega
    have ⟨hdom, hpos⟩ := path_tree_bound G hT hn hdeg2
    omega

theorem wowii_343 {n : Nat} (G : SimpleGraph n)
    (hT : IsTree G) (hn : 2 < n) (hD2 : ∃ v : Fin n, degree G v = 2) :
    totalDominationNumber G ≤
      annihilationNumber (complement G) + (deg2Components G + 1) / 2 := by
  have _ := hD2
  have h1 := tree_total_dom_le_half_add_deg2_components G hT hn
  have h2 := annihilationNumber_ge_half (complement G)
  omega

end WOWII343
