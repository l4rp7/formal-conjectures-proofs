/-
  Prescribed Degree Parity in Graphs: Odd-Graph Reduction, Gallai–Sutner
  Complement Partition, Exact Clique Tightness, and Bipartite F_2-Rank Bounds
  for Conjecture 4.1 of Ai–Guo–Gutin–Hao–Yeo (arXiv:2509.01428v2)

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
  Pure Lean 4 (v4.33.1) — Zero Mathlib, Zero sorry, Standard Axioms Only.
-/

set_option autoImplicit false

namespace PrescribedDegreeParity

attribute [local instance] Classical.propDecidable

/-! ## Section 1: Finite Sets, Graphs, and Prescribed Degree Parity -/

/-- Prepend a head element to a vector `Fin n → α`. -/
def finCons {α : Type} {n : Nat} (a : α) (f : Fin n → α) (i : Fin (n + 1)) : α :=
  Fin.cases a f i

theorem finCons_zero {α : Type} {n : Nat} (a : α) (f : Fin n → α) :
    finCons a f 0 = a := rfl

theorem finCons_succ {α : Type} {n : Nat} (a : α) (f : Fin n → α) (j : Fin n) :
    finCons a f j.succ = f j := rfl

/-- A finite simple graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false

/-- Cardinality of a subset `S : Fin n → Bool`. -/
def sizeOfSet {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

/-- Degree of vertex `v` inside the induced subgraph `G[S]`. -/
def degIn {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) : Nat :=
  (List.finRange n).countP fun u => S u && G.adj v u

/-- `S` is `ell`-admissible in `G` iff every `v ∈ S` has `deg_{G[S]}(v) ≡ ell(v) (mod 2)`. -/
def IsAdmissible {n : Nat} (G : SimpleGraph n) (ell S : Fin n → Bool) : Prop :=
  ∀ v : Fin n, S v = true → degIn G S v % 2 = if ell v then 1 else 0

/-- Boolean decision procedure for `IsAdmissible`. -/
def isAdmissibleBool {n : Nat} (G : SimpleGraph n) (ell S : Fin n → Bool) : Bool :=
  (List.finRange n).all fun v =>
    !S v || (degIn G S v % 2 == if ell v then 1 else 0)

theorem isAdmissibleBool_eq_true {n : Nat} (G : SimpleGraph n) (ell S : Fin n → Bool) :
    isAdmissibleBool G ell S = true ↔ IsAdmissible G ell S := by
  unfold isAdmissibleBool IsAdmissible
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have hv' := h v (List.mem_finRange v)
    simp [hv] at hv'
    exact hv'
  · intro h v _
    cases hSv : S v
    · simp
    · simp [h v hSv]

/-- An odd graph: every vertex has odd degree in `G`. -/
def IsOddGraph {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ v : Fin n, degIn G (fun _ => true) v % 2 = 1

/-- `S` induces an all-even-degree subgraph of `G`. -/
def IsEvenInduced {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Prop :=
  ∀ v : Fin n, S v = true → degIn G S v % 2 = 0

/-- Empty set is always `ell`-admissible. -/
theorem empty_isAdmissible {n : Nat} (G : SimpleGraph n) (ell : Fin n → Bool) :
    IsAdmissible G ell (fun _ => false) := by
  intro v hv
  cases hv

/-- Enumeration of all `2^n` Boolean vectors `Fin n → Bool`. -/
def allBoolVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    (allBoolVecs n).flatMap fun f =>
      [finCons false f, finCons true f]

theorem mem_allBoolVecs : ∀ {n : Nat} (f : Fin n → Bool), f ∈ allBoolVecs n
  | 0, f => by
    simp only [allBoolVecs, List.mem_singleton]
    funext i
    exact i.elim0
  | n + 1, f => by
    simp only [allBoolVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun i => f i.succ, mem_allBoolVecs _, ?_⟩
    cases h0 : f 0
    · left
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [finCons_zero, h0]
      · intro j; simp [finCons_succ]
    · right
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [finCons_zero, h0]
      · intro j; simp [finCons_succ]

/-- Maximum order of an `ell`-admissible induced subgraph of `G`. -/
def h_ell {n : Nat} (G : SimpleGraph n) (ell : Fin n → Bool) : Nat :=
  (allBoolVecs n).foldl (fun acc S => if isAdmissibleBool G ell S then max acc (sizeOfSet S) else acc) 0

/-- Worst-case labeling parameter `f_oe(G) = min_ell h_ell(G)`. -/
def f_oe {n : Nat} (G : SimpleGraph n) : Nat :=
  (allBoolVecs n).foldl (fun acc ell => min acc (h_ell G ell)) n

/-- Maximum order of an all-odd-degree induced subgraph `f_o(G) = h_1(G)`. -/
def f_o {n : Nat} (G : SimpleGraph n) : Nat :=
  h_ell G (fun _ => true)

/-! ### Specification Lemmas for `h_ell`, `f_oe`, `f_o` -/

private theorem foldl_max_ge_init {α : Type} (l : List α) (f : α → Bool) (g : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => if f x then max acc (g x) else acc) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.foldl_cons]
    split
    · exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    · exact ih _

private theorem foldl_max_ge_mem {α : Type} (l : List α) (f : α → Bool) (g : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ l) (hfx : f x = true) :
    g x ≤ l.foldl (fun acc y => if f y then max acc (g y) else acc) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hx with
    | inl hxa =>
      subst hxa
      rw [hfx]; simp only [ite_true]
      exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init t f g _)
    | inr hxt =>
      exact ih _ hxt

private theorem foldl_max_exists {α : Type} (l : List α) (f : α → Bool) (g : α → Nat) (init : Nat) :
    l.foldl (fun acc y => if f y then max acc (g y) else acc) init = init ∨
    ∃ x ∈ l, f x = true ∧ g x = l.foldl (fun acc y => if f y then max acc (g y) else acc) init := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    split
    · rename_i hfa
      cases ih (max init (g a)) with
      | inl hEq =>
        by_cases hle : init ≤ g a
        · right
          refine ⟨a, List.mem_cons_self .., hfa, ?_⟩
          rw [hEq, Nat.max_eq_right hle]
        · left
          rw [hEq, Nat.max_eq_left (Nat.le_of_not_ge hle)]
      | inr hex =>
        rcases hex with ⟨x, hxt, hfx, hgx⟩
        right
        exact ⟨x, List.mem_cons_of_mem a hxt, hfx, hgx⟩
    · cases ih init with
      | inl hEq => left; exact hEq
      | inr hex =>
        rcases hex with ⟨x, hxt, hfx, hgx⟩
        right
        exact ⟨x, List.mem_cons_of_mem a hxt, hfx, hgx⟩

private theorem foldl_min_le_init {α : Type} (l : List α) (g : α → Nat) (init : Nat) :
    l.foldl (fun acc x => min acc (g x)) init ≤ init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem {α : Type} (l : List α) (g : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (g y)) init ≤ g x := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hx with
    | inl hxa =>
      subst hxa
      exact Nat.le_trans (foldl_min_le_init t g _) (Nat.min_le_right _ _)
    | inr hxt =>
      exact ih _ hxt

private theorem foldl_min_ge {α : Type} (l : List α) (g : α → Nat) (init k : Nat)
    (hinit : k ≤ init) (hall : ∀ x ∈ l, k ≤ g x) :
    k ≤ l.foldl (fun acc y => min acc (g y)) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.le_min.mpr ⟨hinit, hall a (List.mem_cons_self ..)⟩
    · intro x hx
      exact hall x (List.mem_cons_of_mem a hx)

private theorem foldl_min_exists {α : Type} (l : List α) (g : α → Nat) (init : Nat)
    (hle : ∃ x ∈ l, g x ≤ init) :
    ∃ x ∈ l, g x = l.foldl (fun acc y => min acc (g y)) init := by
  induction l generalizing init with
  | nil =>
    rcases hle with ⟨x, hx, _⟩
    cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    by_cases hta : ∃ x ∈ t, g x ≤ min init (g a)
    · rcases ih (min init (g a)) hta with ⟨x, hxt, hgx⟩
      exact ⟨x, List.mem_cons_of_mem a hxt, hgx⟩
    · have hall : ∀ x ∈ t, min init (g a) ≤ g x := by
        intro x hx
        exact Classical.byContradiction fun hlt => hta ⟨x, hx, Nat.le_of_not_ge hlt⟩
      have hfold : t.foldl (fun acc y => min acc (g y)) (min init (g a)) = min init (g a) :=
        Nat.le_antisymm (foldl_min_le_init t g _) (foldl_min_ge t g _ _ (Nat.le_refl _) hall)
      rw [hfold]
      by_cases hga : g a ≤ init
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        rw [Nat.min_eq_right hga]
      · rcases hle with ⟨x, hx, hgx⟩
        cases List.mem_cons.mp hx with
        | inl hxa =>
          subst hxa
          exact absurd hgx hga
        | inr hxt =>
          have h1 := hall x hxt
          have hmin : min init (g a) = init := Nat.min_eq_left (Nat.le_of_not_ge hga)
          rw [hmin] at h1 ⊢
          exact ⟨x, List.mem_cons_of_mem a hxt, Nat.le_antisymm hgx h1⟩

theorem sizeOfSet_le {n : Nat} (S : Fin n → Bool) : sizeOfSet S ≤ n := by
  unfold sizeOfSet
  calc (List.finRange n).countP S ≤ (List.finRange n).length := List.countP_le_length
    _ = n := List.length_finRange

theorem h_ell_le {n : Nat} (G : SimpleGraph n) (ell : Fin n → Bool) : h_ell G ell ≤ n := by
  unfold h_ell
  cases foldl_max_exists (allBoolVecs n) (isAdmissibleBool G ell) sizeOfSet 0 with
  | inl h0 => rw [h0]; exact Nat.zero_le _
  | inr hex =>
    rcases hex with ⟨S, _, _, hS⟩
    rw [← hS]
    exact sizeOfSet_le S

theorem h_ell_ge_of_admissible {n : Nat} (G : SimpleGraph n) (ell S : Fin n → Bool)
    (hS : IsAdmissible G ell S) : sizeOfSet S ≤ h_ell G ell := by
  unfold h_ell
  exact foldl_max_ge_mem (allBoolVecs n) (isAdmissibleBool G ell) sizeOfSet 0
    (mem_allBoolVecs S) ((isAdmissibleBool_eq_true G ell S).mpr hS)

theorem exists_admissible_eq_h_ell {n : Nat} (G : SimpleGraph n) (ell : Fin n → Bool) :
    ∃ S : Fin n → Bool, IsAdmissible G ell S ∧ sizeOfSet S = h_ell G ell := by
  unfold h_ell
  cases foldl_max_exists (allBoolVecs n) (isAdmissibleBool G ell) sizeOfSet 0 with
  | inl h0 =>
    refine ⟨fun _ => false, empty_isAdmissible G ell, ?_⟩
    rw [h0]
    unfold sizeOfSet
    simp
  | inr hex =>
    rcases hex with ⟨S, _, hSbool, hSsize⟩
    exact ⟨S, (isAdmissibleBool_eq_true G ell S).mp hSbool, hSsize⟩

theorem f_oe_le_h_ell {n : Nat} (G : SimpleGraph n) (ell : Fin n → Bool) :
    f_oe G ≤ h_ell G ell := by
  unfold f_oe
  exact foldl_min_le_mem (allBoolVecs n) (h_ell G) n (mem_allBoolVecs ell)

theorem le_f_oe_of_forall_h_ell {n : Nat} (G : SimpleGraph n) (k : Nat)
    (hk : ∀ ell : Fin n → Bool, k ≤ h_ell G ell) : k ≤ f_oe G := by
  unfold f_oe
  apply foldl_min_ge
  · exact Nat.le_trans (hk (fun _ => false)) (h_ell_le G _)
  · intro ell _
    exact hk ell

theorem exists_ell_eq_f_oe {n : Nat} (G : SimpleGraph n) :
    ∃ ell : Fin n → Bool, h_ell G ell = f_oe G := by
  unfold f_oe
  have hle : ∃ ell ∈ allBoolVecs n, h_ell G ell ≤ n :=
    ⟨fun _ => false, mem_allBoolVecs _, h_ell_le G _⟩
  rcases foldl_min_exists (allBoolVecs n) (h_ell G) n hle with ⟨ell, _, hell⟩
  exact ⟨ell, hell⟩

theorem f_o_eq_of_isOddGraph {n : Nat} (G : SimpleGraph n) (hG : IsOddGraph G) :
    f_o G = n := by
  apply Nat.le_antisymm (h_ell_le G _)
  have hadm : IsAdmissible G (fun _ => true) (fun _ => true) := by
    intro v _
    simpa using hG v
  have hge := h_ell_ge_of_admissible G (fun _ => true) (fun _ => true) hadm
  have hsz : sizeOfSet (fun _ : Fin n => true) = n := by
    unfold sizeOfSet
    simp
  rw [hsz] at hge
  exact hge

/-! ## Section 2: Theorem 1 — Exact Odd-Graph Reduction for Conjecture 4.1 -/

/-- The list of vertices in `S : Fin n → Bool`. -/
def subsetList {n : Nat} (S : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter S

theorem subsetList_length {n : Nat} (S : Fin n → Bool) :
    (subsetList S).length = sizeOfSet S := by
  unfold subsetList sizeOfSet
  rw [List.countP_eq_length_filter]

theorem subsetList_nodup {n : Nat} (S : Fin n → Bool) :
    (subsetList S).Nodup :=
  (List.nodup_finRange n).filter S

/-- Embedding `Fin (sizeOfSet U) → Fin n` via `subsetList U`. -/
def emb {n : Nat} (U : Fin n → Bool) (i : Fin (sizeOfSet U)) : Fin n :=
  (subsetList U)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (subsetList_length U).symm)

/-- Induced subgraph of `G` on the subset `U : Fin n → Bool`, indexed by `Fin (sizeOfSet U)`. -/
def inducedGraph {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) : SimpleGraph (sizeOfSet U) where
  adj i j := G.adj (emb U i) (emb U j)
  symm _ _ := G.symm _ _
  irrefl _ := G.irrefl _

theorem emb_mem {n : Nat} (U : Fin n → Bool) (i : Fin (sizeOfSet U)) :
    U (emb U i) = true := by
  have hmem : emb U i ∈ subsetList U := List.getElem_mem _
  exact (List.mem_filter.mp hmem).2

private theorem nodup_getElem_inj {α : Type} {L : List α} (hnd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (heq : L[i] = L[j]) : i = j := by
  induction L generalizing i j with
  | nil => cases hi
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hnd'.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hnd'.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd'.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
        omega

theorem emb_injective {n : Nat} (U : Fin n → Bool) {i j : Fin (sizeOfSet U)}
    (h : emb U i = emb U j) : i = j := by
  unfold emb at h
  exact Fin.ext (nodup_getElem_inj (subsetList_nodup U) _ _ h)

/-- Pushforward of a subset `S : Fin (sizeOfSet U) → Bool` to `Fin n`. -/
def pushSet {n : Nat} (U : Fin n → Bool) (S : Fin (sizeOfSet U) → Bool) (v : Fin n) : Bool :=
  (List.finRange (sizeOfSet U)).any fun i => S i && (emb U i == v)

theorem pushSet_emb {n : Nat} (U : Fin n → Bool) (S : Fin (sizeOfSet U) → Bool)
    (i : Fin (sizeOfSet U)) : pushSet U S (emb U i) = S i := by
  unfold pushSet
  cases hSi : S i
  · rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨j, _, hj⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    have hji := emb_injective U hj.2
    subst hji
    rw [hSi] at hj
    cases hj.1
  · rw [List.any_eq_true]
    exact ⟨i, List.mem_finRange i, by simp [hSi]⟩

theorem pushSet_eq_true_iff {n : Nat} (U : Fin n → Bool) (S : Fin (sizeOfSet U) → Bool)
    (v : Fin n) : pushSet U S v = true ↔ ∃ i, S i = true ∧ emb U i = v := by
  unfold pushSet
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact ⟨i, hi.1, hi.2⟩
  · rintro ⟨i, hSi, hvi⟩
    exact ⟨i, List.mem_finRange i, by simp [hSi, hvi]⟩

private theorem countP_erase_mem {β : Type} [DecidableEq β]
    (M : List β) (p : β → Bool) (y : β) (hy : y ∈ M) :
    M.countP p = (if p y then 1 else 0) + (M.erase y).countP p := by
  induction M with
  | nil => cases hy
  | cons b bs ih =>
    by_cases hby : b = y
    · subst hby
      simp only [List.erase_cons_head, List.countP_cons]
      cases p b <;> simp <;> omega
    · have hneq : (b == y) = false := beq_false_of_ne hby
      have hy_bs : y ∈ bs := (List.mem_cons.mp hy).resolve_left (Ne.symm hby)
      rw [List.erase_cons, hneq]
      simp only [Bool.false_eq_true, ite_false, List.countP_cons]
      have hrec := ih hy_bs
      cases p b <;> cases hpy : p y <;> simp [hpy] at hrec ⊢ <;> omega

private theorem countP_map_of_injective_aux {α β : Type} [DecidableEq β]
    (L : List α) (M : List β) (f : α → β) (p : β → Bool)
    (hL : L.Nodup) (hM : M.Nodup) (hf : ∀ x y, f x = f y → x = y)
    (hmem : ∀ x ∈ L, f x ∈ M)
    (hzero : ∀ y ∈ M, (∀ x ∈ L, f x ≠ y) → p y = false) :
    M.countP p = L.countP (fun x => p (f x)) := by
  induction L generalizing M with
  | nil =>
    simp only [List.countP_nil]
    rw [List.countP_eq_zero]
    intro y hy
    have h := hzero y hy (by intro x hx; cases hx)
    simp [h]
  | cons a t ih =>
    have hnd := List.nodup_cons.mp hL
    have hfa : f a ∈ M := hmem a (List.mem_cons_self ..)
    rw [countP_erase_mem M p (f a) hfa, List.countP_cons]
    have hih : (M.erase (f a)).countP p = t.countP (fun x => p (f x)) := by
      apply ih (M.erase (f a)) hnd.2 (hM.erase (f a))
      · intro x hx
        have hfxM := hmem x (List.mem_cons_of_mem a hx)
        have hne : f x ≠ f a := fun heq => hnd.1 (hf x a heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr hfxM
      · intro y hy hall
        have hyM : y ∈ M := List.mem_of_mem_erase hy
        have hne : y ≠ f a := ((List.Nodup.mem_erase_iff hM).mp hy).1
        exact hzero y hyM (fun x hx => by
          cases List.mem_cons.mp hx with
          | inl hxa => subst hxa; exact Ne.symm hne
          | inr hxt => exact hall x hxt)
    rw [hih]
    cases p (f a) <;> simp <;> omega

theorem sizeOfSet_pushSet {n : Nat} (U : Fin n → Bool) (S : Fin (sizeOfSet U) → Bool) :
    sizeOfSet (pushSet U S) = sizeOfSet S := by
  unfold sizeOfSet
  rw [countP_map_of_injective_aux (List.finRange (sizeOfSet U)) (List.finRange n) (emb U)
      (pushSet U S) (List.nodup_finRange _) (List.nodup_finRange _)
      (fun _ _ h => emb_injective U h)
      (fun _ _ => List.mem_finRange _)
      (fun y _ hall => by
        rw [Bool.eq_false_iff]
        intro htrue
        rcases (pushSet_eq_true_iff U S y).mp htrue with ⟨i, _, hi⟩
        exact hall i (List.mem_finRange i) hi)]
  congr 1
  funext i
  exact pushSet_emb U S i

theorem degIn_pushSet {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool)
    (S : Fin (sizeOfSet U) → Bool) (i : Fin (sizeOfSet U)) :
    degIn G (pushSet U S) (emb U i) = degIn (inducedGraph G U) S i := by
  unfold degIn
  rw [countP_map_of_injective_aux (List.finRange (sizeOfSet U)) (List.finRange n) (emb U)
      (fun u => pushSet U S u && G.adj (emb U i) u)
      (List.nodup_finRange _) (List.nodup_finRange _)
      (fun _ _ h => emb_injective U h)
      (fun _ _ => List.mem_finRange _)
      (fun y _ hall => by
        have hfalse : pushSet U S y = false := by
          rw [Bool.eq_false_iff]
          intro htrue
          rcases (pushSet_eq_true_iff U S y).mp htrue with ⟨j, _, hj⟩
          exact hall j (List.mem_finRange j) hj
        simp [hfalse])]
  congr 1
  funext j
  rw [pushSet_emb]
  rfl

theorem induced_odd_of_admissible {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool)
    (hU : IsAdmissible G (fun _ => true) U) : IsOddGraph (inducedGraph G U) := by
  intro i
  have h1 : degIn (inducedGraph G U) (fun _ => true) i = degIn G (pushSet U (fun _ => true)) (emb U i) :=
    (degIn_pushSet G U (fun _ => true) i).symm
  have hpush : pushSet U (fun _ => true) = U := by
    funext v
    cases hUv : U v
    · rw [Bool.eq_false_iff]
      intro htrue
      rcases (pushSet_eq_true_iff U (fun _ => true) v).mp htrue with ⟨j, _, hj⟩
      have hmem := emb_mem U j
      rw [hj] at hmem
      rw [hUv] at hmem
      cases hmem
    · rw [pushSet_eq_true_iff]
      have hmem : v ∈ subsetList U := List.mem_filter.mpr ⟨List.mem_finRange v, hUv⟩
      rcases List.getElem_of_mem hmem with ⟨k, hk, hkv⟩
      refine ⟨⟨k, Nat.lt_of_lt_of_eq hk (subsetList_length U)⟩, rfl, hkv⟩
  rw [h1, hpush]
  simpa using hU (emb U i) (emb_mem U i)

theorem pushSet_isAdmissible {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool)
    (ell : Fin n → Bool) (S : Fin (sizeOfSet U) → Bool)
    (hS : IsAdmissible (inducedGraph G U) (fun i => ell (emb U i)) S) :
    IsAdmissible G ell (pushSet U S) := by
  intro v hv
  rcases (pushSet_eq_true_iff U S v).mp hv with ⟨i, hSi, hvi⟩
  subst hvi
  rw [degIn_pushSet]
  exact hS i hSi

/-- **Theorem 1 (Exact Odd-Graph Reduction for Conjecture 4.1 of arXiv:2509.01428v2):**
    `2 * f_oe(G) ≥ f_o(G)` holds for all finite simple graphs `G` if and only if
    `2 * f_oe(H) ≥ m` holds for all odd graphs `H` on `m` vertices. -/
theorem conj_4_1_iff_odd_graphs :
    (∀ (n : Nat) (G : SimpleGraph n), 2 * f_oe G ≥ f_o G) ↔
    (∀ (m : Nat) (H : SimpleGraph m), IsOddGraph H → 2 * f_oe H ≥ m) := by
  constructor
  · intro hall m H hH
    have hfo := f_o_eq_of_isOddGraph H hH
    have h := hall m H
    rw [hfo] at h
    exact h
  · intro hodd n G
    rcases exists_admissible_eq_h_ell G (fun _ => true) with ⟨U, hUadm, hUsize⟩
    have hHodd : IsOddGraph (inducedGraph G U) := induced_odd_of_admissible G U hUadm
    have hbound : 2 * f_oe (inducedGraph G U) ≥ sizeOfSet U := hodd (sizeOfSet U) (inducedGraph G U) hHodd
    have hfoe_le : f_oe (inducedGraph G U) ≤ f_oe G := by
      apply le_f_oe_of_forall_h_ell
      intro ell
      let ell' : Fin (sizeOfSet U) → Bool := fun i => ell (emb U i)
      rcases exists_admissible_eq_h_ell (inducedGraph G U) ell' with ⟨S, hSadm, hSsize⟩
      have hpushAdm : IsAdmissible G ell (pushSet U S) := pushSet_isAdmissible G U ell S hSadm
      have hge := h_ell_ge_of_admissible G ell (pushSet U S) hpushAdm
      rw [sizeOfSet_pushSet, hSsize] at hge
      exact Nat.le_trans (f_oe_le_h_ell (inducedGraph G U) ell') hge
    unfold f_o
    rw [← hUsize]
    omega

/-! ## Section 3: Theorem 2 — Exact Tightness of Conjecture 4.1 on Complete Graphs `K_{2m}` -/

/-- Complete graph `K_n` on `Fin n`. -/
def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := u != v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u != v) = true := bne_iff_ne.mpr h
      have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
      rw [h1, h2]
  irrefl v := by simp

theorem degIn_completeGraph {n : Nat} (S : Fin n → Bool) (v : Fin n) (hv : S v = true) :
    degIn (completeGraph n) S v + 1 = sizeOfSet S := by
  unfold degIn sizeOfSet completeGraph
  dsimp only
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  generalize hL : List.finRange n = L at hmem hnd ⊢
  clear hL
  induction L with
  | nil => cases hmem
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    by_cases hav : a = v
    · subst hav
      have hnotmem : a ∉ t := hnd'.1
      have hsame : t.countP (fun u => S u && (a != u)) = t.countP S := by
        apply List.countP_congr
        intro u hu
        have hne : a ≠ u := fun heq => hnotmem (heq ▸ hu)
        simp [bne_iff_ne.mpr hne]
      rw [hsame, hv]
      simp
    · have hne : (v != a) = true := bne_iff_ne.mpr (Ne.symm hav)
      have hv_t : v ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm hav)
      have hrec := ih hv_t hnd'.2
      rw [hne]
      cases S a <;> simp <;> omega

theorem completeGraph_even_isOdd (m : Nat) : IsOddGraph (completeGraph (2 * m)) := by
  intro v
  have h := degIn_completeGraph (fun _ : Fin (2 * m) => true) v rfl
  have hsz : sizeOfSet (fun _ : Fin (2 * m) => true) = 2 * m := by
    unfold sizeOfSet; simp
  rw [hsz] at h
  omega

private theorem countP_compl_add {α : Type} (L : List α) (p : α → Bool) :
    L.countP (fun v => !p v) + L.countP p = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem sizeOfSet_compl {n : Nat} (ell : Fin n → Bool) :
    sizeOfSet (fun v => !ell v) + sizeOfSet ell = n := by
  unfold sizeOfSet
  rw [countP_compl_add, List.length_finRange]

theorem sizeOfSet_le_of_imp {n : Nat} (S T : Fin n → Bool) (h : ∀ v, S v = true → T v = true) :
    sizeOfSet S ≤ sizeOfSet T := by
  unfold sizeOfSet
  generalize List.finRange n = L
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hSa : S a
    · cases T a <;> simp <;> omega
    · rw [h a hSa]; simp; omega

/-- Helper: drop `d` elements from a subset `T` to obtain a subset `S ⊆ T` of exact size `k ≤ |T|`. -/
theorem exists_subset_of_size {n : Nat} (T : Fin n → Bool) (k : Nat) (hk : k ≤ sizeOfSet T) :
    ∃ S : Fin n → Bool, (∀ v, S v = true → T v = true) ∧ sizeOfSet S = k := by
  suffices ∀ d (T : Fin n → Bool), d + k = sizeOfSet T →
      ∃ S : Fin n → Bool, (∀ v, S v = true → T v = true) ∧ sizeOfSet S = k by
    exact this (sizeOfSet T - k) T (by omega)
  intro d
  induction d with
  | zero =>
    intro T h
    exact ⟨T, fun _ hv => hv, by omega⟩
  | succ d ih =>
    intro T h
    have hpos : 0 < (List.finRange n).countP T := by unfold sizeOfSet at h; omega
    have hex : ∃ v ∈ List.finRange n, T v = true :=
      Classical.byContradiction fun hnone => by
        have hzero : (List.finRange n).countP T = 0 := by
          rw [List.countP_eq_zero]
          intro v hv hTv
          exact hnone ⟨v, hv, hTv⟩
        omega
    rcases hex with ⟨v0, _, hv0⟩
    let T' : Fin n → Bool := fun v => if v == v0 then false else T v
    have hszT' : sizeOfSet T' + 1 = sizeOfSet T := by
      unfold sizeOfSet
      have hmem : v0 ∈ List.finRange n := List.mem_finRange v0
      have hnd : (List.finRange n).Nodup := List.nodup_finRange n
      generalize List.finRange n = L at hmem hnd
      induction L with
      | nil => cases hmem
      | cons a t ihL =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.countP_cons]
        by_cases ha : a = v0
        · subst ha
          have hsame : t.countP T' = t.countP T := by
            apply List.countP_congr
            intro u hu
            have hne : u ≠ a := fun heq => hnd'.1 (heq ▸ hu)
            have hbeq : (u == a) = false := beq_false_of_ne hne
            show (if (u == a) = true then false else T u) = true ↔ T u = true
            rw [hbeq]; simp
          have hTa : T' a = false := by
            change (if (a == a) = true then false else T a) = false
            simp
          rw [hsame, hTa, hv0]
          simp
        · have hbeq : (a == v0) = false := beq_false_of_ne ha
          have hTa : T' a = T a := by
            change (if (a == v0) = true then false else T a) = T a
            rw [hbeq]; rfl
          have hv0_t : v0 ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
          have hrec := ihL hv0_t hnd'.2
          rw [hTa]
          cases T a <;> simp <;> omega
    rcases ih T' (by omega) with ⟨S, hST', hSk⟩
    refine ⟨S, fun v hv => ?_, hSk⟩
    have h1 := hST' v hv
    simp only [T'] at h1
    split at h1
    · cases h1
    · exact h1

/-- **Theorem 2 (Exact Tightness on Complete Graphs `K_{2m}`):**
    For every `m ≥ 0`, `K_{2m}` is an odd graph with `f_o(K_{2m}) = 2m` and `f_oe(K_{2m}) = m`. -/
theorem completeGraph_exact_tightness (m : Nat) :
    IsOddGraph (completeGraph (2 * m)) ∧
    f_o (completeGraph (2 * m)) = 2 * m ∧
    f_oe (completeGraph (2 * m)) = m := by
  have hodd := completeGraph_even_isOdd m
  have hfo := f_o_eq_of_isOddGraph (completeGraph (2 * m)) hodd
  refine ⟨hodd, hfo, ?_⟩
  apply Nat.le_antisymm
  · let ell : Fin (2 * m) → Bool := fun i => decide (i.val < m)
    have hle : f_oe (completeGraph (2 * m)) ≤ h_ell (completeGraph (2 * m)) ell :=
      f_oe_le_h_ell _ ell
    rcases exists_admissible_eq_h_ell (completeGraph (2 * m)) ell with ⟨S, hSadm, hSsize⟩
    rw [← hSsize] at hle
    have hn1 : sizeOfSet ell = m := by
      unfold sizeOfSet ell
      have hcount : ∀ k (hk : k ≤ 2 * m),
          ((List.finRange (2 * m)).take k).countP (fun i => decide (i.val < m)) = min k m := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have htake : (List.finRange (2 * m)).take (k + 1) =
              (List.finRange (2 * m)).take k ++ [⟨k, by omega⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
            simp
          rw [htake, List.countP_append, ih (by omega)]
          simp only [List.countP_cons, List.countP_nil]
          by_cases hkm : k < m
          · simp [hkm]; omega
          · simp [hkm]; omega
      have hfull := hcount (2 * m) (Nat.le_refl _)
      rw [List.take_of_length_le (by simp)] at hfull
      rw [hfull]
      omega
    have hn0 : sizeOfSet (fun v => !ell v) = m := by
      have h := sizeOfSet_compl ell
      omega
    by_cases hzero : sizeOfSet S = 0
    · omega
    · have hS_le : sizeOfSet S ≤ m := by
        by_cases hpar : sizeOfSet S % 2 = 0
        · have hsub : ∀ v, S v = true → ell v = true := by
            intro v hv
            have hdeg := degIn_completeGraph S v hv
            have hadm := hSadm v hv
            cases hellv : ell v
            · simp [hellv] at hadm; omega
            · rfl
          exact Nat.le_trans (sizeOfSet_le_of_imp S ell hsub) (by omega)
        · have hsub : ∀ v, S v = true → (!ell v) = true := by
            intro v hv
            have hdeg := degIn_completeGraph S v hv
            have hadm := hSadm v hv
            cases hellv : ell v
            · rfl
            · simp [hellv] at hadm; omega
          exact Nat.le_trans (sizeOfSet_le_of_imp S (fun v => !ell v) hsub) (by omega)
      omega
  · apply le_f_oe_of_forall_h_ell
    intro ell
    have hsum := sizeOfSet_compl ell
    by_cases hmpar : m % 2 = 0
    · by_cases h1 : m ≤ sizeOfSet ell
      · rcases exists_subset_of_size ell m h1 with ⟨S, hSub, hSz⟩
        have hadm : IsAdmissible (completeGraph (2 * m)) ell S := by
          intro v hv
          have hdeg := degIn_completeGraph S v hv
          rw [hSub v hv]; simp; omega
        have hge := h_ell_ge_of_admissible (completeGraph (2 * m)) ell S hadm
        omega
      · have h0 : m + 1 ≤ sizeOfSet (fun v => !ell v) := by omega
        rcases exists_subset_of_size (fun v => !ell v) (m + 1) h0 with ⟨S, hSub, hSz⟩
        have hadm : IsAdmissible (completeGraph (2 * m)) ell S := by
          intro v hv
          have hdeg := degIn_completeGraph S v hv
          have hv0 := hSub v hv
          cases hellv : ell v
          · simp; omega
          · simp [hellv] at hv0
        have hge := h_ell_ge_of_admissible (completeGraph (2 * m)) ell S hadm
        omega
    · by_cases h0 : m ≤ sizeOfSet (fun v => !ell v)
      · rcases exists_subset_of_size (fun v => !ell v) m h0 with ⟨S, hSub, hSz⟩
        have hadm : IsAdmissible (completeGraph (2 * m)) ell S := by
          intro v hv
          have hdeg := degIn_completeGraph S v hv
          have hv0 := hSub v hv
          cases hellv : ell v
          · simp; omega
          · simp [hellv] at hv0
        have hge := h_ell_ge_of_admissible (completeGraph (2 * m)) ell S hadm
        omega
      · have h1 : m + 1 ≤ sizeOfSet ell := by omega
        rcases exists_subset_of_size ell (m + 1) h1 with ⟨S, hSub, hSz⟩
        have hadm : IsAdmissible (completeGraph (2 * m)) ell S := by
          intro v hv
          have hdeg := degIn_completeGraph S v hv
          rw [hSub v hv]; simp; omega
        have hge := h_ell_ge_of_admissible (completeGraph (2 * m)) ell S hadm
        omega

/-! ## Section 4: F_2 Linear Algebra Engine & Theorem 3 (Even–ℓ Gallai–Sutner Partition) -/

/-- Entrywise XOR of two `F_2` vectors. -/
def xorVec {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

/-- The zero vector over `F_2`. -/
def zeroVec {n : Nat} : Fin n → Bool :=
  fun _ => false

/-- XOR-sum of a Boolean function over a list. -/
def xorList {α : Type} (L : List α) (f : α → Bool) : Bool :=
  L.foldl (fun acc x => xor acc (f x)) false

private theorem foldl_xor_init {α : Type} (L : List α) (f : α → Bool) (b : Bool) :
    L.foldl (fun acc x => xor acc (f x)) b = xor b (xorList L f) := by
  unfold xorList
  induction L generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (xor b (f a)), ih (xor false (f a))]
    cases b <;> cases f a <;> cases t.foldl (fun acc x => xor acc (f x)) false <;> rfl

theorem xorList_nil {α : Type} (f : α → Bool) : xorList [] f = false := rfl

theorem xorList_cons {α : Type} (a : α) (t : List α) (f : α → Bool) :
    xorList (a :: t) f = xor (f a) (xorList t f) := by
  unfold xorList
  simp only [List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init t f (f a)

theorem xorList_congr {α : Type} (L : List α) (f g : α → Bool) (h : ∀ x ∈ L, f x = g x) :
    xorList L f = xorList L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [xorList_cons, xorList_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem xorList_false {α : Type} (L : List α) : xorList L (fun _ => false) = false := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [xorList_cons, ih]; rfl

theorem xorList_xor {α : Type} (L : List α) (f g : α → Bool) :
    xorList L (fun x => xor (f x) (g x)) = xor (xorList L f) (xorList L g) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [xorList_cons, xorList_cons, xorList_cons, ih]
    cases f a <;> cases g a <;> cases xorList t f <;> cases xorList t g <;> rfl

theorem xorList_and_left {α : Type} (L : List α) (c : Bool) (f : α → Bool) :
    xorList L (fun x => c && f x) = (c && xorList L f) := by
  cases c
  · simp [xorList_false]
  · simp

theorem xorList_swap {α β : Type} (L : List α) (M : List β) (f : α → β → Bool) :
    xorList L (fun a => xorList M (fun b => f a b)) =
    xorList M (fun b => xorList L (fun a => f a b)) := by
  induction L with
  | nil =>
    rw [xorList_nil]
    symm
    have h := xorList_congr M (fun b => xorList [] (fun a => f a b)) (fun _ => false) (fun _ _ => rfl)
    rw [h, xorList_false]
  | cons a t ih =>
    rw [xorList_cons, ih]
    have h := xorList_congr M (fun b => xorList (a :: t) (fun x => f x b))
      (fun b => xor (f a b) (xorList t (fun x => f x b))) (fun b _ => xorList_cons a t _)
    rw [h, xorList_xor]

theorem xorList_finRange_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    xorList (List.finRange (n + 1)) f = xor (f 0) (xorList (List.finRange n) (fun j => f j.succ)) := by
  rw [List.finRange_succ, xorList_cons]
  congr 1
  unfold xorList
  rw [List.foldl_map]

theorem countP_mod2_eq_xorList {α : Type} (L : List α) (f : α → Bool) :
    (L.countP f % 2 == 1) = xorList L f := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.countP_cons, xorList_cons]
    cases hfa : f a
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Bool.false_xor]
      exact ih
    · simp only [ite_true, Bool.true_xor]
      have h1 : ((t.countP f + 1) % 2 == 1) = !(t.countP f % 2 == 1) := by
        cases hmod : t.countP f % 2 with
        | zero =>
          have : (t.countP f + 1) % 2 = 1 := by omega
          simp [this]
        | succ k =>
          have hk : k = 0 := by omega
          subst hk
          have : (t.countP f + 1) % 2 = 0 := by omega
          simp [this]
      rw [h1, ih]

/-- `F_2` dot product on `Fin n → Bool`. -/
def dot {n : Nat} (u v : Fin n → Bool) : Bool :=
  xorList (List.finRange n) (fun i => u i && v i)

/-- Matrix-vector product `A x` over `F_2`. -/
def mulVec {m n : Nat} (A : Fin m → Fin n → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => dot (A i) x

/-- Matrix transpose over `F_2`. -/
def transpose {m n : Nat} (A : Fin m → Fin n → Bool) : Fin n → Fin m → Bool :=
  fun j i => A i j

theorem dot_comm {n : Nat} (u v : Fin n → Bool) : dot u v = dot v u := by
  unfold dot
  apply xorList_congr
  intro i _
  exact Bool.and_comm _ _

theorem dot_zero_right {n : Nat} (u : Fin n → Bool) : dot u zeroVec = false := by
  unfold dot zeroVec
  have h := xorList_congr (List.finRange n) (fun i => u i && false) (fun _ => false) (fun _ _ => by simp)
  rw [h, xorList_false]

theorem dot_zero_left {n : Nat} (v : Fin n → Bool) : dot zeroVec v = false := by
  rw [dot_comm, dot_zero_right]

theorem dot_xor_left {n : Nat} (u1 u2 v : Fin n → Bool) :
    dot (xorVec u1 u2) v = xor (dot u1 v) (dot u2 v) := by
  unfold dot xorVec
  rw [← xorList_xor]
  apply xorList_congr
  intro i _
  cases u1 i <;> cases u2 i <;> cases v i <;> rfl

theorem dot_xor_right {n : Nat} (u v1 v2 : Fin n → Bool) :
    dot u (xorVec v1 v2) = xor (dot u v1) (dot u v2) := by
  rw [dot_comm, dot_xor_left, dot_comm u v1, dot_comm u v2]

theorem dot_cons {n : Nat} (a b : Bool) (u v : Fin n → Bool) :
    dot (finCons a u) (finCons b v) = xor (a && b) (dot u v) := by
  unfold dot
  rw [xorList_finRange_succ]
  rfl

theorem mulVec_xor {m n : Nat} (A : Fin m → Fin n → Bool) (x y : Fin n → Bool) :
    mulVec A (xorVec x y) = xorVec (mulVec A x) (mulVec A y) := by
  funext i
  exact dot_xor_right (A i) x y

theorem mulVec_zero {m n : Nat} (A : Fin m → Fin n → Bool) :
    mulVec A zeroVec = zeroVec := by
  funext i
  exact dot_zero_right (A i)

theorem dot_mulVec_eq_dot_transpose {m n : Nat} (A : Fin m → Fin n → Bool)
    (u : Fin m → Bool) (v : Fin n → Bool) :
    dot u (mulVec A v) = dot (mulVec (transpose A) u) v := by
  unfold mulVec transpose dot
  dsimp only
  have h1 : xorList (List.finRange m) (fun i => u i && xorList (List.finRange n) (fun j => A i j && v j)) =
      xorList (List.finRange m) (fun i => xorList (List.finRange n) (fun j => u i && (A i j && v j))) := by
    apply xorList_congr
    intro i _
    exact (xorList_and_left (List.finRange n) (u i) _).symm
  rw [h1, xorList_swap]
  apply xorList_congr
  intro j _
  have h2 : (xorList (List.finRange m) (fun i => A i j && u i) && v j) =
      xorList (List.finRange m) (fun i => v j && (A i j && u i)) := by
    rw [Bool.and_comm, xorList_and_left]
  rw [h2]
  apply xorList_congr
  intro i _
  cases u i <;> cases A i j <;> cases v j <;> rfl

/-- Symmetric quadratic identity over `F_2`: for symmetric `M`, `y^T M y = diag(M)^T y`. -/
theorem dot_self_symm {n : Nat} (M : Fin n → Fin n → Bool) (hsym : ∀ i j, M i j = M j i)
    (y : Fin n → Bool) :
    dot y (mulVec M y) = dot (fun i => M i i) y := by
  -- Proof by induction on `n`
  induction n with
  | zero => rfl
  | succ n ih =>
    let M' : Fin n → Fin n → Bool := fun i j => M i.succ j.succ
    let y' : Fin n → Bool := fun i => y i.succ
    have hsym' : ∀ i j, M' i j = M' j i := fun i j => hsym i.succ j.succ
    have hih := ih M' hsym' y'
    -- Expand `dot y (mulVec M y)` via `xorList_finRange_succ`
    unfold mulVec dot at hih ⊢
    dsimp only at hih ⊢
    rw [xorList_finRange_succ]
    -- Split `i = 0` term and `i.succ` terms
    have h0 : xorList (List.finRange (n + 1)) (fun j => M 0 j && y j) =
        xor (M 0 0 && y 0) (xorList (List.finRange n) (fun j => M 0 j.succ && y j.succ)) :=
      xorList_finRange_succ _
    rw [h0]
    have hrest : xorList (List.finRange n) (fun i => y i.succ && xorList (List.finRange (n + 1)) (fun j => M i.succ j && y j)) =
        xor (xorList (List.finRange n) (fun i => y i.succ && (M i.succ 0 && y 0)))
            (xorList (List.finRange n) (fun i => y i.succ && xorList (List.finRange n) (fun j => M i.succ j.succ && y j.succ))) := by
      rw [← xorList_xor]
      apply xorList_congr
      intro i _
      rw [xorList_finRange_succ]
      cases y i.succ <;> cases (M i.succ 0 && y 0) <;>
        cases xorList (List.finRange n) (fun j => M i.succ j.succ && y j.succ) <;> rfl
    rw [hrest, hih]
    have hcancel : (y 0 && xorList (List.finRange n) (fun j => M 0 j.succ && y j.succ)) =
        xorList (List.finRange n) (fun i => y i.succ && (M i.succ 0 && y 0)) := by
      rw [← xorList_and_left]
      apply xorList_congr
      intro i _
      rw [hsym 0 i.succ]
      cases y 0 <;> cases M i.succ 0 <;> cases y i.succ <;> rfl
    rw [xorList_finRange_succ]
    have hsplit0 : (y 0 && xor (M 0 0 && y 0) (xorList (List.finRange n) (fun j => M 0 j.succ && y j.succ))) =
        xor (M 0 0 && y 0) (y 0 && xorList (List.finRange n) (fun j => M 0 j.succ && y j.succ)) := by
      cases y 0 <;> cases M 0 0 <;>
        cases xorList (List.finRange n) (fun j => M 0 j.succ && y j.succ) <;> rfl
    rw [hsplit0, hcancel]
    generalize xorList (List.finRange n) (fun i => y i.succ && (M i.succ 0 && y 0)) = c
    generalize xorList (List.finRange n) (fun i => M i.succ i.succ && y i.succ) = d
    cases (M 0 0 && y 0) <;> cases c <;> cases d <;> rfl

/-- Link between `degIn G S v % 2` and `dot (G.adj v) S`. -/
theorem degIn_mod2_eq_dot {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) :
    (degIn G S v % 2 == 1) = dot (G.adj v) S := by
  unfold degIn dot
  rw [countP_mod2_eq_xorList]
  apply xorList_congr
  intro u _
  exact Bool.and_comm _ _

/-- **Fundamental `F_2` Duality Lemma (`(ker A)^⊥ = im(A^T)`):**
    If `v ∈ F_2^n` is orthogonal to `ker(A)`, then `v = A^T w` for some `w ∈ F_2^m`.
    Proved constructively by induction on the number of columns `n`. -/
theorem ker_perp_eq_rowSpace : ∀ {m n : Nat} (A : Fin m → Fin n → Bool) (v : Fin n → Bool),
    (∀ u : Fin n → Bool, mulVec A u = zeroVec → dot v u = false) →
    ∃ w : Fin m → Bool, mulVec (transpose A) w = v
  | m, 0, A, v, _ => by
    refine ⟨zeroVec, ?_⟩
    funext i
    exact i.elim0
  | m, n + 1, A, v, hperp => by
    by_cases hcol0 : ∃ r : Fin m, A r 0 = true
    · rcases hcol0 with ⟨r, hr0⟩
      -- Eliminate column 0 using pivot row `r`
      let A' : Fin m → Fin n → Bool := fun i j => xor (A i j.succ) (A i 0 && A r j.succ)
      let v' : Fin n → Bool := fun j => xor (v j.succ) (v 0 && A r j.succ)
      have hperp' : ∀ u' : Fin n → Bool, mulVec A' u' = zeroVec → dot v' u' = false := by
        intro u' hu'
        let u0 : Bool := dot (fun j => A r j.succ) u'
        let u : Fin (n + 1) → Bool := finCons u0 u'
        have hAu : mulVec A u = zeroVec := by
          funext i
          change dot (A i) (finCons u0 u') = false
          have hdotA : dot (A i) (finCons u0 u') = xor (A i 0 && u0) (dot (fun j => A i j.succ) u') := by
            unfold dot
            rw [xorList_finRange_succ]
            rfl
          rw [hdotA]
          have hAi' : dot (A' i) u' = false := congrFun hu' i
          have hAi_expand : dot (A' i) u' = xor (dot (fun j => A i j.succ) u') (A i 0 && u0) := by
            unfold A' u0 dot
            dsimp only
            rw [← xorList_and_left, ← xorList_xor]
            apply xorList_congr
            intro j _
            cases A i j.succ <;> cases A i 0 <;> cases A r j.succ <;> cases u' j <;> rfl
          rw [hAi_expand] at hAi'
          rw [Bool.xor_comm]
          exact hAi'
        have hvu := hperp u hAu
        have hdotv : dot v u = xor (v 0 && u0) (dot (fun j => v j.succ) u') := by
          unfold dot u
          rw [xorList_finRange_succ]
          rfl
        have hv'_expand : dot v' u' = xor (dot (fun j => v j.succ) u') (v 0 && u0) := by
          unfold v' u0 dot
          dsimp only
          rw [← xorList_and_left, ← xorList_xor]
          apply xorList_congr
          intro j _
          cases v j.succ <;> cases v 0 <;> cases A r j.succ <;> cases u' j <;> rfl
        rw [hv'_expand, Bool.xor_comm, ← hdotv]
        exact hvu
      rcases ker_perp_eq_rowSpace A' v' hperp' with ⟨w', hw'⟩
      -- Note: `A' r` is all-zero, so `w' r` does not affect `A'^T w'`!
      -- Define `w` equal to `w'` off `r`, and chosen at `r` so `(A^T w) 0 = v 0`.
      let sumOffR : Bool := xorList (List.finRange m) (fun i => if i == r then false else A i 0 && w' i)
      let w : Fin m → Bool := fun i => if i == r then xor (v 0) sumOffR else w' i
      refine ⟨w, ?_⟩
      funext k
      refine Fin.cases ?_ ?_ k
      · -- Coordinate `0`: `(A^T w) 0 = v 0`
        change dot (fun i => A i 0) w = v 0
        unfold dot
        have hsplit : xorList (List.finRange m) (fun i => A i 0 && w i) =
            xor (A r 0 && w r) sumOffR := by
          -- Split `r` out of `List.finRange m`
          have hmem : r ∈ List.finRange m := List.mem_finRange r
          have hnd : (List.finRange m).Nodup := List.nodup_finRange m
          unfold sumOffR
          generalize List.finRange m = L at hmem hnd
          induction L with
          | nil => cases hmem
          | cons a t ihL =>
            have hnd' := List.nodup_cons.mp hnd
            rw [xorList_cons, xorList_cons]
            by_cases ha : a = r
            · subst ha
              have hsame : xorList t (fun i => A i 0 && w i) =
                  xorList t (fun i => if i == a then false else A i 0 && w' i) := by
                apply xorList_congr
                intro i hi
                have hne : i ≠ a := fun heq => hnd'.1 (heq ▸ hi)
                simp [w, hne]
              rw [hsame]
              simp
            · have hbeq : (a == r) = false := beq_false_of_ne ha
              have hr_t : r ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
              have hrec := ihL hr_t hnd'.2
              have hwa : w a = w' a := by simp [w, ha]
              rw [hwa, hrec]
              simp only [hbeq, Bool.false_eq_true, ite_false]
              cases (A a 0 && w' a) <;> cases (A r 0 && w r) <;>
                cases xorList t (fun i => if i == r then false else A i 0 && w' i) <;> rfl
        rw [hsplit, hr0]
        have hwr : w r = xor (v 0) sumOffR := by simp [w]
        rw [hwr]
        cases v 0 <;> cases sumOffR <;> rfl
      · -- Coordinate `j.succ`: `(A^T w) j.succ = v j.succ`
        intro j
        change dot (fun i => A i j.succ) w = v j.succ
        have hw'j : dot (fun i => A' i j) w' = v' j := congrFun hw' j
        -- Since `A' r j = false`, `dot (fun i => A' i j) w = dot (fun i => A' i j) w'`
        have hArj : A' r j = false := by
          unfold A'
          rw [hr0]
          cases A r j.succ <;> rfl
        have hw_eq : dot (fun i => A' i j) w = dot (fun i => A' i j) w' := by
          unfold dot
          apply xorList_congr
          intro i _
          by_cases hir : i = r
          · subst hir; simp [hArj]
          · simp [w, hir]
        rw [← hw_eq] at hw'j
        -- Now expand `dot (fun i => A' i j) w = xor (dot (fun i => A i j.succ) w) (dot (fun i => A i 0) w && A r j.succ)`
        have hexp : dot (fun i => A' i j) w =
            xor (dot (fun i => A i j.succ) w) (A r j.succ && dot (fun i => A i 0) w) := by
          unfold A' dot
          dsimp only
          rw [← xorList_and_left, ← xorList_xor]
          apply xorList_congr
          intro i _
          cases A i j.succ <;> cases A i 0 <;> cases A r j.succ <;> cases w i <;> rfl
        -- And we already know `dot (fun i => A i 0) w = v 0`!
        have hw0 : dot (fun i => A i 0) w = v 0 := by
          unfold dot
          have hsplit : xorList (List.finRange m) (fun i => A i 0 && w i) =
              xor (A r 0 && w r) sumOffR := by
            have hmem : r ∈ List.finRange m := List.mem_finRange r
            have hnd : (List.finRange m).Nodup := List.nodup_finRange m
            unfold sumOffR
            generalize List.finRange m = L at hmem hnd
            induction L with
            | nil => cases hmem
            | cons a t ihL =>
              have hnd' := List.nodup_cons.mp hnd
              rw [xorList_cons, xorList_cons]
              by_cases ha : a = r
              · subst ha
                have hsame : xorList t (fun i => A i 0 && w i) =
                    xorList t (fun i => if i == a then false else A i 0 && w' i) := by
                  apply xorList_congr
                  intro i hi
                  have hne_eq : i ≠ a := fun heq => hnd'.1 (heq ▸ hi)
                  have hne : (i == a) = false := beq_false_of_ne hne_eq
                  simp [w, hne, hne_eq]
                rw [hsame]; simp
              · have hbeq : (a == r) = false := beq_false_of_ne ha
                have hr_t : r ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
                have hrec := ihL hr_t hnd'.2
                have hwa : w a = w' a := by simp [w, ha]
                rw [hwa, hrec]
                simp only [hbeq, Bool.false_eq_true, ite_false]
                cases (A a 0 && w' a) <;> cases (A r 0 && w r) <;>
                  cases xorList t (fun i => if i == r then false else A i 0 && w' i) <;> rfl
          rw [hsplit, hr0]
          have hwr : w r = xor (v 0) sumOffR := by simp [w]
          rw [hwr]
          cases v 0 <;> cases sumOffR <;> rfl
        rw [hexp, hw0] at hw'j
        unfold v' at hw'j
        cases h1 : dot (fun i => A i j.succ) w <;> cases h2 : v j.succ <;> cases h3 : v 0 <;>
          cases h4 : A r j.succ <;> simp_all
    · -- Column 0 of `A` is all `false`
      have hcol0_false : ∀ i : Fin m, A i 0 = false := by
        intro i
        cases h : A i 0
        · rfl
        · exact absurd ⟨i, h⟩ hcol0
      -- `e_0 ∈ ker(A)`, so `v 0 = false`
      have hv0 : v 0 = false := by
        let e0 : Fin (n + 1) → Bool := finCons true zeroVec
        have hAe0 : mulVec A e0 = zeroVec := by
          funext i
          change dot (A i) (finCons true zeroVec) = false
          unfold dot
          rw [xorList_finRange_succ]
          simp only [hcol0_false i, finCons_zero, Bool.false_and, Bool.false_xor]
          exact dot_zero_right (fun j => A i j.succ)
        have hve0 := hperp e0 hAe0
        unfold dot e0 at hve0
        rw [xorList_finRange_succ] at hve0
        simp only [finCons_zero, Bool.and_true] at hve0
        have hz : xorList (List.finRange n) (fun j => v j.succ && finCons true zeroVec j.succ) = false :=
          dot_zero_right (fun j => v j.succ)
        rw [hz, Bool.xor_false] at hve0
        exact hve0
      let A' : Fin m → Fin n → Bool := fun i j => A i j.succ
      let v' : Fin n → Bool := fun j => v j.succ
      have hperp' : ∀ u' : Fin n → Bool, mulVec A' u' = zeroVec → dot v' u' = false := by
        intro u' hu'
        let u : Fin (n + 1) → Bool := finCons false u'
        have hAu : mulVec A u = zeroVec := by
          funext i
          change dot (A i) (finCons false u') = false
          unfold dot
          rw [xorList_finRange_succ]
          simp only [finCons_zero, Bool.and_false, Bool.false_xor]
          exact congrFun hu' i
        have hvu := hperp u hAu
        unfold dot u at hvu
        rw [xorList_finRange_succ] at hvu
        simp only [finCons_zero, Bool.and_false, Bool.false_xor] at hvu
        exact hvu
      rcases ker_perp_eq_rowSpace A' v' hperp' with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      funext k
      refine Fin.cases ?_ ?_ k
      · change dot (fun i => A i 0) w = v 0
        rw [hv0]
        unfold dot
        have h := xorList_congr (List.finRange m) (fun i => A i 0 && w i) (fun _ => false)
          (fun i _ => by simp [hcol0_false i])
        rw [h, xorList_false]
      · intro j
        exact congrFun hw j

/-- **Theorem 3 (Even–ℓ Gallai–Sutner Complement Partition for Odd Graphs):**
    For every odd graph `H` on `n` vertices and every parity prescription `ell : Fin n → Bool`,
    there exists a vertex partition `V(H) = S ⊔ (V \ S)` such that `H[S]` has all even degrees
    and `H[V \ S]` is `ell`-admissible. -/
theorem odd_graph_even_admissible_partition {n : Nat} (H : SimpleGraph n)
    (hH : IsOddGraph H) (ell : Fin n → Bool) :
    ∃ S : Fin n → Bool, IsEvenInduced H S ∧ IsAdmissible H ell (fun v => !S v) := by
  let d : Fin n → Bool := fun v => !ell v
  let M : Fin n → Fin n → Bool := fun i j =>
    if i == j then d i else H.adj i j
  have hMsym : ∀ i j, M i j = M j i := by
    intro i j
    unfold M
    by_cases hij : i = j
    · subst hij; simp
    · have h1 : (i == j) = false := beq_false_of_ne hij
      have h2 : (j == i) = false := beq_false_of_ne (Ne.symm hij)
      simp [h1, h2, H.symm i j]
  have hMdiag : ∀ i, M i i = d i := by
    intro i; unfold M; simp
  have hd_perp : ∀ y : Fin n → Bool, mulVec M y = zeroVec → dot d y = false := by
    intro y hy
    have hq := dot_self_symm M hMsym y
    rw [hy, dot_zero_right] at hq
    have hdiag_eq : dot (fun i => M i i) y = dot d y := by
      unfold dot
      apply xorList_congr
      intro i _
      dsimp only
      rw [hMdiag i]
    rw [hdiag_eq] at hq
    exact hq.symm
  rcases ker_perp_eq_rowSpace M d hd_perp with ⟨S, hMS⟩
  -- Since `M` is symmetric, `transpose M = M`, so `mulVec M S = d`
  have hMS' : mulVec M S = d := by
    funext i
    have h := congrFun hMS i
    have heq : mulVec (transpose M) S i = mulVec M S i := by
      unfold mulVec transpose dot
      apply xorList_congr
      intro j _
      dsimp only
      rw [hMsym j i]
    rw [← heq]
    exact h
  -- Relate `mulVec M S v` to `dot (H.adj v) S` and `d v && S v`
  have hM_split : ∀ v : Fin n, mulVec M S v = xor (dot (H.adj v) S) (d v && S v) := by
    intro v
    unfold mulVec dot
    -- Actually, split `i = v` out of `List.finRange n`
    have hmem : v ∈ List.finRange n := List.mem_finRange v
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    -- Wait: simpler — `M v j = xor (H.adj v j) (if v == j then d v else false)` since `H.adj v v = false`!
    have hMentry : ∀ j : Fin n, (M v j && S j) = xor (H.adj v j && S j) (if v == j then d v && S v else false) := by
      intro j
      unfold M
      by_cases hvj : v = j
      · subst hvj; simp [H.irrefl v]
      · have hbeq : (v == j) = false := beq_false_of_ne hvj
        simp [hbeq]
    have h1 := xorList_congr (List.finRange n) (fun j => M v j && S j)
      (fun j => xor (H.adj v j && S j) (if v == j then d v && S v else false))
      (fun j _ => hMentry j)
    rw [h1, xorList_xor]
    congr 1
    -- `xorList (List.finRange n) (fun j => if v == j then d v && S v else false) = d v && S v`
    generalize List.finRange n = L at hmem hnd
    induction L with
    | nil => cases hmem
    | cons a t ihL =>
      have hnd' := List.nodup_cons.mp hnd
      rw [xorList_cons]
      by_cases hav : v = a
      · subst hav
        have hzero : xorList t (fun j => if v == j then d v && S v else false) = false := by
          have h := xorList_congr t (fun j => if v == j then d v && S v else false) (fun _ => false)
            (fun j hj => by
              have hne : (v == j) = false := beq_false_of_ne (fun heq => hnd'.1 (heq ▸ hj))
              simp [hne])
          rw [h, xorList_false]
        rw [hzero]; simp
      · have hbeq : (v == a) = false := beq_false_of_ne hav
        have hv_t : v ∈ t := (List.mem_cons.mp hmem).resolve_left hav
        rw [ihL hv_t hnd'.2]
        simp [hbeq]
  refine ⟨S, ?_, ?_⟩
  · -- `H[S]` is all-even
    intro v hSv
    have hv := congrFun hMS' v
    rw [hM_split v, hSv, Bool.and_true] at hv
    have hdot0 : dot (H.adj v) S = false := by
      cases h1 : dot (H.adj v) S <;> cases h2 : d v <;> simp [h1, h2] at hv ⊢
    have hdeg := degIn_mod2_eq_dot H S v
    rw [hdot0] at hdeg
    cases hmod : degIn H S v % 2 with
    | zero => rfl
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp [hmod] at hdeg
  · -- `H[V \ S]` is `ell`-admissible
    intro v hnotSv
    have hSv : S v = false := by dsimp only at hnotSv; cases h : S v with | false => rfl | true => rw [h] at hnotSv; cases hnotSv
    have hv := congrFun hMS' v
    rw [hM_split v, hSv, Bool.and_false, Bool.xor_false] at hv
    -- `dot (H.adj v) S = d v = !ell v`
    -- Since `H` is odd, `dot (H.adj v) (fun _ => true) = true`
    have hodd_v : dot (H.adj v) (fun _ => true) = true := by
      have h1 := degIn_mod2_eq_dot H (fun _ => true) v
      rw [hH v] at h1
      simpa using h1.symm
    -- And `dot (H.adj v) (fun u => !S u) = xor (dot (H.adj v) (fun _ => true)) (dot (H.adj v) S)`
    have hcompl_dot : dot (H.adj v) (fun u => !S u) = xor (dot (H.adj v) (fun _ => true)) (dot (H.adj v) S) := by
      have hfun : (fun u => !S u) = xorVec (fun _ => true) S := by
        funext u; unfold xorVec; cases S u <;> rfl
      rw [hfun, dot_xor_right]
    rw [hodd_v, hv] at hcompl_dot
    have hdeg := degIn_mod2_eq_dot H (fun u => !S u) v
    rw [hcompl_dot] at hdeg
    unfold d at hdeg
    cases hellv : ell v
    · simp [hellv] at hdeg
      cases hmod : degIn H (fun u => !S u) v % 2 with
      | zero => rfl
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        simp [hmod] at hdeg
    · simp [hellv] at hdeg
      cases hmod : degIn H (fun u => !S u) v % 2 with
      | zero => simp [hmod] at hdeg
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        simp

/-!
===========================================================================
SECTION 5: BIPARTITE ONE-SIDED COMPLETION & F_2-RANK TRIPLE LOWER BOUND
===========================================================================
-/

/-! ### 5A. F_2-Rank via `pivotCount` and Affine Coset Weight Bounds -/

/-- Append an element `x` at the end of a `Fin m`-indexed vector. -/
def finSnoc {m : Nat} {α : Type} (f : Fin m → α) (x : α) : Fin (m + 1) → α :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else x

theorem finSnoc_castSucc {m : Nat} {α : Type} (f : Fin m → α) (x : α) (i : Fin m) :
    finSnoc f x i.castSucc = f i := by
  unfold finSnoc
  simp [i.isLt]

theorem finSnoc_last {m : Nat} {α : Type} (f : Fin m → α) (x : α) :
    finSnoc f x (Fin.last m) = x := by
  unfold finSnoc
  simp

/-- Stack a new row `row` at the bottom of an `m × n` Boolean matrix `A`. -/
def snocRow {m n : Nat} (A : Fin m → Fin n → Bool) (row : Fin n → Bool) :
    Fin (m + 1) → Fin n → Bool :=
  finSnoc A row

/-- Number of pivot columns (`F_2`-rank) of an `m × n` Boolean matrix `A`,
    computed by Gaussian elimination on columns. -/
def pivotCount {m : Nat} : {n : Nat} → (Fin m → Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, A =>
    match (List.finRange m).find? (fun i => A i 0) with
    | none => pivotCount (fun i (j : Fin n) => A i j.succ)
    | some r => 1 + pivotCount (fun i (j : Fin n) => xor (A i j.succ) (A i 0 && A r j.succ))

private theorem pivotCount_succ_none {m n : Nat} (A : Fin m → Fin (n + 1) → Bool)
    (h : (List.finRange m).find? (fun i => A i 0) = none) :
    pivotCount A = pivotCount (fun i (j : Fin n) => A i j.succ) := by
  rw [pivotCount, h]

private theorem pivotCount_succ_some {m n : Nat} (A : Fin m → Fin (n + 1) → Bool) (r : Fin m)
    (h : (List.finRange m).find? (fun i => A i 0) = some r) :
    pivotCount A = 1 + pivotCount (fun i (j : Fin n) => xor (A i j.succ) (A i 0 && A r j.succ)) := by
  rw [pivotCount, h]

private theorem xorList_map {α β : Type} (L : List α) (g : α → β) (f : β → Bool) :
    xorList (L.map g) f = xorList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [xorList_cons, ih]

private theorem list_finRange_succ_last (m : Nat) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_finRange] at h1
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simp [hi])]
      simp [List.getElem_finRange]
    · have him : i = m := by omega
      subst him
      rw [List.getElem_append_right (by simp)]
      simp [List.getElem_finRange, Fin.last]

private theorem find?_append_none {α : Type} (l1 l2 : List α) (p : α → Bool)
    (h1 : l1.find? p = none) :
    (l1 ++ l2).find? p = l2.find? p := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.find?_cons] at h1 ⊢
    cases hpa : p a
    · simp only [hpa] at h1
      exact ih h1
    · simp [hpa] at h1

private theorem find?_append_some {α : Type} (l1 l2 : List α) (p : α → Bool) (x : α)
    (h1 : l1.find? p = some x) :
    (l1 ++ l2).find? p = some x := by
  induction l1 with
  | nil => simp at h1
  | cons a t ih =>
    simp only [List.cons_append, List.find?_cons] at h1 ⊢
    cases hpa : p a
    · simp only [hpa] at h1
      exact ih h1
    · simp only [hpa] at h1
      exact h1

private theorem find?_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).find? p = (l.find? (fun x => p (f x))).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.find?_cons]
    cases p (f a) <;> simp [ih]

private theorem find?_snocRow_some {m n : Nat} (A : Fin m → Fin (n + 1) → Bool)
    (row : Fin (n + 1) → Bool) (r : Fin m)
    (hfind : (List.finRange m).find? (fun i => A i 0) = some r) :
    (List.finRange (m + 1)).find? (fun i => snocRow A row i 0) = some r.castSucc := by
  rw [list_finRange_succ_last]
  apply find?_append_some
  rw [find?_map]
  have heq : (fun x : Fin m => snocRow A row x.castSucc 0) = (fun x => A x 0) := by
    funext x; exact congrFun (finSnoc_castSucc A row x) 0
  rw [heq, hfind]
  rfl

private theorem find?_snocRow_none {m n : Nat} (A : Fin m → Fin (n + 1) → Bool)
    (row : Fin (n + 1) → Bool)
    (hfind : (List.finRange m).find? (fun i => A i 0) = none) :
    (List.finRange (m + 1)).find? (fun i => snocRow A row i 0) =
      if row 0 then some (Fin.last m) else none := by
  rw [list_finRange_succ_last]
  have hmap : ((List.finRange m).map Fin.castSucc).find? (fun i => snocRow A row i 0) = none := by
    rw [find?_map]
    have heq : (fun x : Fin m => snocRow A row x.castSucc 0) = (fun x => A x 0) := by
      funext x; exact congrFun (finSnoc_castSucc A row x) 0
    rw [heq, hfind]
    rfl
  rw [find?_append_none _ _ _ hmap]
  simp only [List.find?_cons, List.find?_nil]
  have hlast : snocRow A row (Fin.last m) 0 = row 0 := congrFun (finSnoc_last A row) 0
  rw [hlast]
  cases row 0 <;> rfl

theorem pivotCount_snoc_zero {m : Nat} : {n : Nat} → (A : Fin m → Fin n → Bool) →
    pivotCount (snocRow A zeroVec) = pivotCount A
  | 0, _ => rfl
  | n + 1, A => by
    cases hfind : (List.finRange m).find? (fun i => A i 0) with
    | none =>
      have h1 := find?_snocRow_none A zeroVec hfind
      have hz0 : zeroVec (0 : Fin (n + 1)) = false := rfl
      rw [hz0] at h1; simp only [Bool.false_eq_true, ite_false] at h1
      rw [pivotCount_succ_none _ h1, pivotCount_succ_none _ hfind]
      have heq : (fun i (j : Fin n) => snocRow A zeroVec i j.succ) =
          snocRow (fun i (j : Fin n) => A i j.succ) zeroVec := by
        funext i j; unfold snocRow finSnoc; split <;> rfl
      rw [heq]
      exact pivotCount_snoc_zero (fun i (j : Fin n) => A i j.succ)
    | some r =>
      have h1 := find?_snocRow_some A zeroVec r hfind
      rw [pivotCount_succ_some _ _ h1, pivotCount_succ_some _ _ hfind]
      congr 1
      have heq : (fun i (j : Fin n) =>
          xor (snocRow A zeroVec i j.succ) (snocRow A zeroVec i 0 && snocRow A zeroVec r.castSucc j.succ)) =
          snocRow (fun i (j : Fin n) => xor (A i j.succ) (A i 0 && A r j.succ)) zeroVec := by
        funext i j
        have hrc : snocRow A zeroVec r.castSucc j.succ = A r j.succ :=
          congrFun (finSnoc_castSucc A zeroVec r) j.succ
        rw [hrc]
        unfold snocRow finSnoc
        split
        · rfl
        · simp [zeroVec]
      rw [heq]
      exact pivotCount_snoc_zero (fun i (j : Fin n) => xor (A i j.succ) (A i 0 && A r j.succ))

theorem pivotCount_snoc_le {m : Nat} : {n : Nat} → (A : Fin m → Fin n → Bool) →
    (row : Fin n → Bool) → pivotCount (snocRow A row) ≤ pivotCount A + 1
  | 0, _, _ => Nat.le_succ 0
  | n + 1, A, row => by
    cases hfind : (List.finRange m).find? (fun i => A i 0) with
    | none =>
      have hall0 : ∀ i : Fin m, A i 0 = false := by
        intro i
        cases h : A i 0
        · rfl
        · exfalso
          exact List.find?_eq_none.mp hfind i (List.mem_finRange i) h
      have h1 := find?_snocRow_none A row hfind
      rw [pivotCount_succ_none _ hfind]
      cases hr0 : row 0
      · rw [hr0] at h1; simp only [Bool.false_eq_true, ite_false] at h1
        rw [pivotCount_succ_none _ h1]
        have heq : (fun i (j : Fin n) => snocRow A row i j.succ) =
            snocRow (fun i (j : Fin n) => A i j.succ) (fun j => row j.succ) := by
          funext i j; unfold snocRow finSnoc; split <;> rfl
        rw [heq]
        exact pivotCount_snoc_le (fun i (j : Fin n) => A i j.succ) (fun j => row j.succ)
      · rw [hr0] at h1; simp only [ite_true] at h1
        rw [pivotCount_succ_some _ _ h1]
        have heq : (fun i (j : Fin n) =>
            xor (snocRow A row i j.succ) (snocRow A row i 0 && snocRow A row (Fin.last m) j.succ)) =
            snocRow (fun i (j : Fin n) => A i j.succ) zeroVec := by
          funext i j
          have hlast : snocRow A row (Fin.last m) j.succ = row j.succ :=
            congrFun (finSnoc_last A row) j.succ
          rw [hlast]
          unfold snocRow finSnoc
          split
          · rename_i hlt
            rw [hall0 ⟨i.val, hlt⟩]; simp
          · rw [hr0]; simp [zeroVec]
        rw [heq, pivotCount_snoc_zero]
        omega
    | some r =>
      have h1 := find?_snocRow_some A row r hfind
      rw [pivotCount_succ_some _ _ h1, pivotCount_succ_some _ _ hfind]
      have heq : (fun i (j : Fin n) =>
          xor (snocRow A row i j.succ) (snocRow A row i 0 && snocRow A row r.castSucc j.succ)) =
          snocRow (fun i (j : Fin n) => xor (A i j.succ) (A i 0 && A r j.succ))
            (fun j => xor (row j.succ) (row 0 && A r j.succ)) := by
        funext i j
        have hrc : snocRow A row r.castSucc j.succ = A r j.succ :=
          congrFun (finSnoc_castSucc A row r) j.succ
        rw [hrc]
        unfold snocRow finSnoc
        split <;> rfl
      rw [heq]
      have ih := pivotCount_snoc_le
        (fun i (j : Fin n) => xor (A i j.succ) (A i 0 && A r j.succ))
        (fun j => xor (row j.succ) (row 0 && A r j.succ))
      omega

private theorem sizeOfSet_succ {n : Nat} (S : Fin (n + 1) → Bool) :
    sizeOfSet S = (if S 0 then 1 else 0) + sizeOfSet (fun j : Fin n => S j.succ) := by
  unfold sizeOfSet
  rw [List.finRange_succ, List.countP_cons, List.countP_map]
  have hcomp : S ∘ Fin.succ = (fun j : Fin n => S j.succ) := rfl
  rw [hcomp]
  cases S 0 <;> simp <;> omega

private theorem dot_succ {n : Nat} (u v : Fin (n + 1) → Bool) :
    dot u v = xor (u 0 && v 0) (dot (fun j : Fin n => u j.succ) (fun j : Fin n => v j.succ)) := by
  unfold dot
  rw [List.finRange_succ, xorList_cons, xorList_map]

/-- Affine coset weight lemma restricted to a support set `B`:
    for any matrix `A`, support `B`, and vector `t0` supported on `B`, there exists
    `u ∈ ker(A)` supported on `B` such that `|t0 ⊕ u| + pivotCount(A) ≥ |B|`. -/
theorem exists_large_weight_in_coset_on_subset :
    {n m : Nat} → (A : Fin m → Fin n → Bool) → (B : Fin n → Bool) → (t0 : Fin n → Bool) →
    (∀ j, B j = false → t0 j = false) →
    ∃ u : Fin n → Bool,
      mulVec A u = zeroVec ∧
      (∀ j, B j = false → u j = false) ∧
      sizeOfSet (xorVec t0 u) + pivotCount A ≥ sizeOfSet B
  | 0, _, _, _, _, _ => by
    refine ⟨zeroVec, ?_, ?_, ?_⟩
    · funext i; rfl
    · intro j; exact Fin.elim0 j
    · unfold sizeOfSet pivotCount; simp
  | n + 1, m, A, B, t0, ht0 => by
    let B' : Fin n → Bool := fun j => B j.succ
    let t0' : Fin n → Bool := fun j => t0 j.succ
    have ht0' : ∀ j, B' j = false → t0' j = false := fun j hj => ht0 j.succ hj
    cases hB0 : B 0
    · -- Case 1: `B 0 = false`, so `u 0` must be `false`
      cases hfind : (List.finRange m).find? (fun i => A i 0) with
      | none =>
        have hall0 : ∀ i : Fin m, A i 0 = false := by
          intro i
          cases h : A i 0
          · rfl
          · exfalso; exact List.find?_eq_none.mp hfind i (List.mem_finRange i) h
        let A' : Fin m → Fin n → Bool := fun i j => A i j.succ
        obtain ⟨u', hu'_ker, hu'_supp, hu'_wt⟩ :=
          exists_large_weight_in_coset_on_subset A' B' t0' ht0'
        let u : Fin (n + 1) → Bool := Fin.cases false u'
        refine ⟨u, ?_, ?_, ?_⟩
        · funext i
          unfold mulVec zeroVec
          rw [dot_succ]
          have hker_i := congrFun hu'_ker i
          unfold mulVec zeroVec at hker_i
          have hsu : (fun j : Fin n => u j.succ) = u' := by funext j; rfl
          rw [hsu, hall0 i]; simpa [A'] using hker_i
        · intro j
          refine Fin.cases ?_ ?_ j
          · intro _; rfl
          · intro j' hj; exact hu'_supp j' hj
        · have hpiv : pivotCount A = pivotCount A' := pivotCount_succ_none A hfind
          have hszB : sizeOfSet B = sizeOfSet B' := by
            rw [sizeOfSet_succ, hB0]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; rfl
          have hszU : sizeOfSet (xorVec t0 u) = sizeOfSet (xorVec t0' u') := by
            rw [sizeOfSet_succ]
            have h0 : xorVec t0 u 0 = false := by
              unfold xorVec; rw [ht0 0 hB0]; rfl
            rw [h0]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; rfl
          rw [hpiv, hszB, hszU]; exact hu'_wt
      | some r =>
        let A' : Fin m → Fin n → Bool := fun i j => xor (A i j.succ) (A i 0 && A r j.succ)
        let A_ext : Fin (m + 1) → Fin n → Bool := snocRow A' (fun j => A r j.succ)
        obtain ⟨u', hu'_ker, hu'_supp, hu'_wt⟩ :=
          exists_large_weight_in_coset_on_subset A_ext B' t0' ht0'
        let u : Fin (n + 1) → Bool := Fin.cases false u'
        have hdot_r : dot (fun j : Fin n => A r j.succ) u' = false := by
          have h := congrFun hu'_ker (Fin.last m)
          unfold mulVec zeroVec A_ext snocRow at h
          rwa [finSnoc_last] at h
        refine ⟨u, ?_, ?_, ?_⟩
        · funext i
          unfold mulVec zeroVec
          rw [dot_succ]
          have hsu : (fun j : Fin n => u j.succ) = u' := by funext j; rfl
          rw [hsu]
          have hu0 : u 0 = false := rfl
          rw [hu0, Bool.and_false, Bool.false_xor]
          have hi := congrFun hu'_ker i.castSucc
          unfold mulVec zeroVec A_ext snocRow at hi
          rw [finSnoc_castSucc] at hi
          have hexp : dot (A' i) u' = xor (dot (fun j : Fin n => A i j.succ) u') (A i 0 && dot (fun j : Fin n => A r j.succ) u') := by
            unfold dot A'
            rw [← xorList_and_left, ← xorList_xor]
            apply xorList_congr
            intro j _
            dsimp only
            cases A i j.succ <;> cases A i 0 <;> cases A r j.succ <;> cases u' j <;> rfl
          rw [hexp, hdot_r, Bool.and_false, Bool.xor_false] at hi
          exact hi
        · intro j
          refine Fin.cases ?_ ?_ j
          · intro _; rfl
          · intro j' hj; exact hu'_supp j' hj
        · have hpiv : pivotCount A = 1 + pivotCount A' := pivotCount_succ_some A r hfind
          have hle : pivotCount A_ext ≤ pivotCount A' + 1 :=
            pivotCount_snoc_le A' (fun j => A r j.succ)
          have hszB : sizeOfSet B = sizeOfSet B' := by
            rw [sizeOfSet_succ, hB0]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; rfl
          have hszU : sizeOfSet (xorVec t0 u) = sizeOfSet (xorVec t0' u') := by
            rw [sizeOfSet_succ]
            have h0 : xorVec t0 u 0 = false := by
              unfold xorVec; rw [ht0 0 hB0]; rfl
            rw [h0]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; rfl
          rw [hszB, hszU, hpiv]; omega
    · -- Case 2: `B 0 = true`, so `u 0` is unconstrained by `B`
      cases hfind : (List.finRange m).find? (fun i => A i 0) with
      | none =>
        have hall0 : ∀ i : Fin m, A i 0 = false := by
          intro i
          cases h : A i 0
          · rfl
          · exfalso; exact List.find?_eq_none.mp hfind i (List.mem_finRange i) h
        let A' : Fin m → Fin n → Bool := fun i j => A i j.succ
        obtain ⟨u', hu'_ker, hu'_supp, hu'_wt⟩ :=
          exists_large_weight_in_coset_on_subset A' B' t0' ht0'
        let u : Fin (n + 1) → Bool := Fin.cases (!t0 0) u'
        refine ⟨u, ?_, ?_, ?_⟩
        · funext i
          unfold mulVec zeroVec
          rw [dot_succ]
          have hker_i := congrFun hu'_ker i
          unfold mulVec zeroVec at hker_i
          have hsu : (fun j : Fin n => u j.succ) = u' := by funext j; rfl
          rw [hsu, hall0 i]; simpa [A'] using hker_i
        · intro j
          refine Fin.cases ?_ ?_ j
          · intro hj; rw [hB0] at hj; cases hj
          · intro j' hj; exact hu'_supp j' hj
        · have hpiv : pivotCount A = pivotCount A' := pivotCount_succ_none A hfind
          have hszB : sizeOfSet B = 1 + sizeOfSet B' := by
            rw [sizeOfSet_succ, hB0]; rfl
          have hszU : sizeOfSet (xorVec t0 u) = 1 + sizeOfSet (xorVec t0' u') := by
            rw [sizeOfSet_succ]
            have h0 : xorVec t0 u 0 = true := by
              unfold xorVec; dsimp [u]; cases t0 0 <;> rfl
            rw [h0]; rfl
          rw [hpiv, hszB, hszU]; omega
      | some r =>
        let A' : Fin m → Fin n → Bool := fun i j => xor (A i j.succ) (A i 0 && A r j.succ)
        obtain ⟨u', hu'_ker, hu'_supp, hu'_wt⟩ :=
          exists_large_weight_in_coset_on_subset A' B' t0' ht0'
        let u0 : Bool := dot (fun j : Fin n => A r j.succ) u'
        let u : Fin (n + 1) → Bool := Fin.cases u0 u'
        refine ⟨u, ?_, ?_, ?_⟩
        · funext i
          unfold mulVec zeroVec
          rw [dot_succ]
          have hsu : (fun j : Fin n => u j.succ) = u' := by funext j; rfl
          rw [hsu]
          have hi := congrFun hu'_ker i
          unfold mulVec zeroVec at hi
          have hexp : dot (A' i) u' = xor (dot (fun j : Fin n => A i j.succ) u') (A i 0 && u0) := by
            unfold u0
            unfold dot A'
            rw [← xorList_and_left, ← xorList_xor]
            apply xorList_congr
            intro j _
            dsimp only
            cases A i j.succ <;> cases A i 0 <;> cases A r j.succ <;> cases u' j <;> rfl
          rw [hexp] at hi
          have hcomm : xor (A i 0 && u 0) (dot (fun j : Fin n => A i j.succ) u') =
              xor (dot (fun j : Fin n => A i j.succ) u') (A i 0 && u0) := by
            dsimp [u]; exact Bool.xor_comm _ _
          rw [hcomm]; exact hi
        · intro j
          refine Fin.cases ?_ ?_ j
          · intro hj; rw [hB0] at hj; cases hj
          · intro j' hj; exact hu'_supp j' hj
        · have hpiv : pivotCount A = 1 + pivotCount A' := pivotCount_succ_some A r hfind
          have hszB : sizeOfSet B = 1 + sizeOfSet B' := by
            rw [sizeOfSet_succ, hB0]; rfl
          have hszU : sizeOfSet (xorVec t0 u) ≥ sizeOfSet (xorVec t0' u') := by
            rw [sizeOfSet_succ]
            have hrest : (fun j : Fin n => xorVec t0 u j.succ) = xorVec t0' u' := by
              funext j; rfl
            rw [hrest]; omega
          rw [hpiv, hszB]; omega

/-- Number of pivots is at most the number of nonzero rows (upper-bounded by any row support `R`). -/
theorem pivotCount_le_row_support {m : Nat} : {n : Nat} → (A : Fin m → Fin n → Bool) →
    (R : Fin m → Bool) → (∀ i, R i = false → ∀ j, A i j = false) →
    pivotCount A ≤ sizeOfSet R
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, A, R, hR => by
    cases hfind : (List.finRange m).find? (fun i => A i 0) with
    | none =>
      rw [pivotCount_succ_none A hfind]
      exact pivotCount_le_row_support (fun i j => A i j.succ) R (fun i hi j => hR i hi j.succ)
    | some r =>
      rw [pivotCount_succ_some A r hfind]
      have hr0 : A r 0 = true := @List.find?_some _ (fun i => A i 0) _ _ hfind
      have hRr : R r = true := by
        cases h : R r
        · exfalso; have := hR r h 0; rw [hr0] at this; cases this
        · rfl
      let R' : Fin m → Bool := fun i => R i && !(i == r)
      let A' : Fin m → Fin n → Bool := fun i j => xor (A i j.succ) (A i 0 && A r j.succ)
      have hR' : ∀ i, R' i = false → ∀ j, A' i j = false := by
        intro i hi j
        unfold A'
        by_cases hir : i = r
        · subst hir; rw [hr0]; simp
        · have hRi : R i = false := by
            have hbeq : (i == r) = false := beq_false_of_ne hir
            unfold R' at hi; rw [hbeq] at hi; simpa using hi
          rw [hR i hRi j.succ, hR i hRi 0]; simp
      have ih := pivotCount_le_row_support A' R' hR'
      have hsz : sizeOfSet R = 1 + sizeOfSet R' := by
        unfold sizeOfSet
        have hmem : r ∈ List.finRange m := List.mem_finRange r
        have hnd : (List.finRange m).Nodup := List.nodup_finRange m
        generalize List.finRange m = L at hmem hnd
        induction L with
        | nil => cases hmem
        | cons a t ihL =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.countP_cons]
          by_cases har : a = r
          · subst har
            have hRa : R a = true := hRr
            have hR'a : R' a = false := by simp [R']
            have hsame : List.countP R t = List.countP R' t := by
              have hnotmem : a ∉ t := hnd'.1
              clear ihL hnd hnd' hmem
              induction t with
              | nil => rfl
              | cons b bs ihb =>
                simp only [List.countP_cons]
                have hba : b ≠ a := fun h => hnotmem (h ▸ List.mem_cons_self)
                have hR'b : R' b = R b := by
                  unfold R'; rw [beq_false_of_ne hba]; simp
                rw [hR'b, ihb (fun h => hnotmem (List.mem_cons_of_mem b h))]
            rw [hRa, hR'a, hsame]; simp; omega
          · have hR'a : R' a = R a := by
              unfold R'; rw [beq_false_of_ne har]; simp
            have hr_t : r ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm har)
            have hrec := ihL hr_t hnd'.2
            rw [hR'a]; omega
      change 1 + pivotCount A' ≤ sizeOfSet R
      omega

/-- Surjectivity onto pivot rows: for any `M : Fin m → Fin n → Bool`, there exists a row
    subset `I` of size `pivotCount (transpose M)` on which `M` maps `F_2^n` surjectively. -/
theorem exists_surj_on_pivots :
    {m n : Nat} → (M : Fin m → Fin n → Bool) →
    ∃ I : Fin m → Bool,
      sizeOfSet I = pivotCount (transpose M) ∧
      ∀ b : Fin m → Bool, ∃ t : Fin n → Bool, ∀ i, I i = true → mulVec M t i = b i
  | 0, _, _ => by
    refine ⟨zeroVec, rfl, fun _ => ⟨zeroVec, fun i => Fin.elim0 i⟩⟩
  | m + 1, n, M => by
    cases hfind : (List.finRange n).find? (fun j => transpose M j 0) with
    | none =>
      let M' : Fin m → Fin n → Bool := fun i j => M i.succ j
      obtain ⟨I', hI'_sz, hI'_surj⟩ := exists_surj_on_pivots M'
      let I : Fin (m + 1) → Bool := Fin.cases false I'
      refine ⟨I, ?_, ?_⟩
      · have hpiv : pivotCount (transpose M) = pivotCount (transpose M') :=
          pivotCount_succ_none (transpose M) hfind
        rw [hpiv, sizeOfSet_succ]
        have h0 : I 0 = false := rfl
        rw [h0]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact hI'_sz
      · intro b
        obtain ⟨t, ht⟩ := hI'_surj (fun i => b i.succ)
        refine ⟨t, fun i => ?_⟩
        refine Fin.cases ?_ ?_ i
        · intro hi; cases hi
        · intro i' hi; exact ht i' hi
    | some r =>
      have hM0r : M 0 r = true := @List.find?_some _ (fun j => transpose M j 0) _ _ hfind
      let M' : Fin m → Fin n → Bool := fun i j => xor (M i.succ j) (M 0 j && M i.succ r)
      obtain ⟨I', hI'_sz, hI'_surj⟩ := exists_surj_on_pivots M'
      let I : Fin (m + 1) → Bool := Fin.cases true I'
      refine ⟨I, ?_, ?_⟩
      · have hpiv : pivotCount (transpose M) = 1 + pivotCount (transpose M') :=
          pivotCount_succ_some (transpose M) r hfind
        rw [hpiv, sizeOfSet_succ]
        have h0 : I 0 = true := rfl
        rw [h0]; simp [I, hI'_sz]
      · intro b
        let b' : Fin m → Bool := fun i => xor (b i.succ) (M i.succ r && b 0)
        obtain ⟨t', ht'⟩ := hI'_surj b'
        let c : Bool := xor (b 0) (mulVec M t' 0)
        let er : Fin n → Bool := fun j => c && (j == r)
        let t : Fin n → Bool := xorVec t' er
        have hdot_er : ∀ (row : Fin n → Bool), dot row er = (c && row r) := by
          intro row
          unfold dot er
          have hmem : r ∈ List.finRange n := List.mem_finRange r
          have hnd : (List.finRange n).Nodup := List.nodup_finRange n
          generalize List.finRange n = L at hmem hnd
          induction L with
          | nil => cases hmem
          | cons a rest ihL =>
            have hnd' := List.nodup_cons.mp hnd
            rw [xorList_cons]
            by_cases har : a = r
            · subst har
              have hzero : xorList rest (fun j => row j && (c && (j == a))) = false := by
                have h := xorList_congr rest (fun j => row j && (c && (j == a))) (fun _ => false)
                  (fun j hj => by
                    have hne : (j == a) = false := beq_false_of_ne (fun heq => hnd'.1 (heq ▸ hj))
                    simp [hne])
                rw [h, xorList_false]
              rw [hzero]; simp [Bool.and_comm]
            · have hbeq : (a == r) = false := beq_false_of_ne har
              have hr_rest : r ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm har)
              rw [ihL hr_rest hnd'.2]
              simp [hbeq]
        have hMt0 : mulVec M t 0 = b 0 := by
          unfold mulVec t
          rw [dot_xor_right, hdot_er, hM0r, Bool.and_true]
          unfold c mulVec
          cases b 0 <;> cases dot (M 0) t' <;> rfl
        refine ⟨t, fun i => ?_⟩
        refine Fin.cases ?_ ?_ i
        · intro _; exact hMt0
        · intro i' hi
          have hM'r : M' i' r = false := by
            unfold M'; rw [hM0r]; simp
          have hM't : mulVec M' t i' = b' i' := by
            unfold mulVec t
            rw [dot_xor_right, hdot_er, hM'r, Bool.and_false, Bool.xor_false]
            exact ht' i' hi
          have hM'exp : mulVec M' t i' = xor (mulVec M t i'.succ) (M i'.succ r && mulVec M t 0) := by
            unfold mulVec dot M'
            rw [← xorList_and_left, ← xorList_xor]
            apply xorList_congr
            intro j _
            cases M i'.succ j <;> cases M 0 j <;> cases M i'.succ r <;> cases t j <;> rfl
          rw [hM'exp, hMt0] at hM't
          unfold b' at hM't
          cases h1 : mulVec M t i'.succ <;> cases h2 : b i'.succ <;>
            cases h3 : (M i'.succ r && b 0) <;> simp [h1, h2, h3] at hM't ⊢

/-! ### 5B. Bipartite Graphs, One-Sided Completion, and Triple F_2-Rank Lower Bound -/

/-- A finite simple bipartite graph with parts `X = Fin mX` and `Y = Fin mY`,
    represented by its bipartite adjacency matrix `adj : Fin mX → Fin mY → Bool`. -/
structure BipartiteGraph (mX mY : Nat) where
  adj : Fin mX → Fin mY → Bool

/-- Minimum degree at least 1 in a bipartite graph: every vertex on each side has at least one neighbor. -/
def BipartiteGraph.MinDegGeOne {mX mY : Nat} (B : BipartiteGraph mX mY) : Prop :=
  (∀ x : Fin mX, ∃ y : Fin mY, B.adj x y = true) ∧
  (∀ y : Fin mY, ∃ x : Fin mX, B.adj x y = true)

/-- Swap the two sides of a bipartite graph. -/
def BipartiteGraph.swap {mX mY : Nat} (B : BipartiteGraph mX mY) : BipartiteGraph mY mX where
  adj := transpose B.adj

theorem BipartiteGraph.swap_minDegGeOne {mX mY : Nat} (B : BipartiteGraph mX mY)
    (h : B.MinDegGeOne) : B.swap.MinDegGeOne :=
  ⟨h.2, h.1⟩

/-- Combine a vector on `Fin mX` and a vector on `Fin mY` into a vector on `Fin (mX + mY)`. -/
def splitVec {mX mY : Nat} (S : Fin mX → Bool) (T : Fin mY → Bool) : Fin (mX + mY) → Bool :=
  fun v => if h : v.val < mX then S ⟨v.val, h⟩ else T ⟨v.val - mX, by omega⟩

/-- Restrict a vector on `Fin (mX + mY)` to the left part `Fin mX`. -/
def leftPart {mX mY : Nat} (v : Fin (mX + mY) → Bool) : Fin mX → Bool :=
  fun x => v ⟨x.val, by omega⟩

/-- Restrict a vector on `Fin (mX + mY)` to the right part `Fin mY`. -/
def rightPart {mX mY : Nat} (v : Fin (mX + mY) → Bool) : Fin mY → Bool :=
  fun y => v ⟨mX + y.val, by omega⟩

/-- Embed a `BipartiteGraph mX mY` as a `SimpleGraph (mX + mY)`. -/
def BipartiteGraph.toSimpleGraph {mX mY : Nat} (B : BipartiteGraph mX mY) :
    SimpleGraph (mX + mY) where
  adj u v :=
    if hu : u.val < mX then
      if hv : v.val < mX then false else B.adj ⟨u.val, hu⟩ ⟨v.val - mX, by omega⟩
    else
      if hv : v.val < mX then B.adj ⟨v.val, hv⟩ ⟨u.val - mX, by omega⟩ else false
  symm := by
    intro u v
    by_cases hu : u.val < mX <;> by_cases hv : v.val < mX <;> simp [hu, hv]
  irrefl := by
    intro u
    by_cases hu : u.val < mX <;> simp [hu]

private theorem list_finRange_add (mX mY : Nat) :
    List.finRange (mX + mY) =
      (List.finRange mX).map (fun x : Fin mX => (⟨x.val, by omega⟩ : Fin (mX + mY))) ++
      (List.finRange mY).map (fun y : Fin mY => (⟨mX + y.val, by omega⟩ : Fin (mX + mY))) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_finRange] at h1
    by_cases hi : i < mX
    · rw [List.getElem_append_left (by simp [hi])]
      simp [List.getElem_finRange]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
      apply Fin.ext
      simp only [Fin.val_cast]
      omega

private theorem xorList_append {α : Type} (l1 l2 : List α) (f : α → Bool) :
    xorList (l1 ++ l2) f = xor (xorList l1 f) (xorList l2 f) := by
  induction l1 with
  | nil => simp [xorList]
  | cons a t ih =>
    rw [List.cons_append, xorList_cons, xorList_cons, ih]
    cases f a <;> cases xorList t f <;> cases xorList l2 f <;> rfl

theorem sizeOfSet_splitVec {mX mY : Nat} (S : Fin mX → Bool) (T : Fin mY → Bool) :
    sizeOfSet (splitVec S T) = sizeOfSet S + sizeOfSet T := by
  unfold sizeOfSet
  rw [list_finRange_add, List.countP_append, List.countP_map, List.countP_map]
  have h1 : (splitVec S T ∘ fun x : Fin mX => (⟨x.val, by omega⟩ : Fin (mX + mY))) = S := by
    funext x; unfold splitVec; simp [x.isLt]
  have h2 : (splitVec S T ∘ fun y : Fin mY => (⟨mX + y.val, by omega⟩ : Fin (mX + mY))) = T := by
    funext y; unfold splitVec
    have hge : ¬(mX + y.val < mX) := by omega
    simp only [Function.comp_apply, dif_neg hge]
    congr 1; apply Fin.ext; dsimp only; omega
  rw [h1, h2]

theorem dot_splitVec {mX mY : Nat} (u1 v1 : Fin mX → Bool) (u2 v2 : Fin mY → Bool) :
    dot (splitVec u1 u2) (splitVec v1 v2) = xor (dot u1 v1) (dot u2 v2) := by
  unfold dot
  rw [list_finRange_add, xorList_append, xorList_map, xorList_map]
  congr 1
  · apply xorList_congr
    intro x _
    unfold splitVec; simp [x.isLt]
  · apply xorList_congr
    intro y _
    unfold splitVec
    have hge : ¬(mX + y.val < mX) := by omega
    simp only [dif_neg hge]
    have hy : (⟨mX + y.val - mX, by omega⟩ : Fin mY) = y := by apply Fin.ext; dsimp only; omega
    rw [hy]

theorem bipartite_dot_left {mX mY : Nat} (B : BipartiteGraph mX mY)
    (S : Fin mX → Bool) (T : Fin mY → Bool) (x : Fin mX) :
    dot (B.toSimpleGraph.adj ⟨x.val, by omega⟩) (splitVec S T) = mulVec B.adj T x := by
  have hadj : B.toSimpleGraph.adj ⟨x.val, by omega⟩ = splitVec zeroVec (B.adj x) := by
    funext v
    unfold BipartiteGraph.toSimpleGraph splitVec zeroVec
    dsimp only
    by_cases hv : v.val < mX
    · simp [x.isLt, hv]
    · simp [x.isLt, hv]
  rw [hadj, dot_splitVec]
  have hz : dot zeroVec S = false := by
    unfold dot zeroVec
    have h := xorList_congr (List.finRange mX) (fun i => false && S i) (fun _ => false)
      (fun _ _ => rfl)
    rw [h, xorList_false]
  rw [hz, Bool.false_xor]
  rfl

theorem bipartite_dot_right {mX mY : Nat} (B : BipartiteGraph mX mY)
    (S : Fin mX → Bool) (T : Fin mY → Bool) (y : Fin mY) :
    dot (B.toSimpleGraph.adj ⟨mX + y.val, by omega⟩) (splitVec S T) = mulVec (transpose B.adj) S y := by
  have hadj : B.toSimpleGraph.adj ⟨mX + y.val, by omega⟩ = splitVec (transpose B.adj y) zeroVec := by
    funext v
    unfold BipartiteGraph.toSimpleGraph splitVec zeroVec transpose
    dsimp only
    have hge : ¬(mX + y.val < mX) := by omega
    by_cases hv : v.val < mX
    · simp only [dif_neg hge, dif_pos hv]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp [hge, hv]
  rw [hadj, dot_splitVec]
  have hz : dot zeroVec T = false := by
    unfold dot zeroVec
    have h := xorList_congr (List.finRange mY) (fun i => false && T i) (fun _ => false)
      (fun _ _ => rfl)
    rw [h, xorList_false]
  rw [hz, Bool.xor_false]
  rfl

theorem isAdmissible_bipartite_of_mulVec {mX mY : Nat} (B : BipartiteGraph mX mY)
    (ell : Fin (mX + mY) → Bool) (S : Fin mX → Bool) (T : Fin mY → Bool)
    (hX : ∀ x : Fin mX, S x = true → mulVec B.adj T x = leftPart ell x)
    (hY : ∀ y : Fin mY, T y = true → mulVec (transpose B.adj) S y = rightPart ell y) :
    IsAdmissible B.toSimpleGraph ell (splitVec S T) := by
  intro v hv
  have hdeg := degIn_mod2_eq_dot B.toSimpleGraph (splitVec S T) v
  by_cases hlt : v.val < mX
  · let x : Fin mX := ⟨v.val, hlt⟩
    have hvx : v = ⟨x.val, by omega⟩ := by apply Fin.ext; rfl
    have hSx : S x = true := by unfold splitVec at hv; simpa [hlt] using hv
    have hdot : dot (B.toSimpleGraph.adj v) (splitVec S T) = ell v := by
      rw [hvx, bipartite_dot_left, hX x hSx]; rfl
    rw [hdot] at hdeg
    cases hell : ell v
    · simp [hell] at hdeg ⊢; exact hdeg
    · simp [hell] at hdeg ⊢; exact hdeg
  · let y : Fin mY := ⟨v.val - mX, by omega⟩
    have hvy : v = ⟨mX + y.val, by omega⟩ := by apply Fin.ext; dsimp [y]; omega
    have hTy : T y = true := by unfold splitVec at hv; simpa [hlt] using hv
    have hdot : dot (B.toSimpleGraph.adj v) (splitVec S T) = ell v := by
      rw [hvy, bipartite_dot_right, hY y hTy]
      unfold rightPart; congr 1
    rw [hdot] at hdeg
    cases hell : ell v
    · simp [hell] at hdeg ⊢; exact hdeg
    · simp [hell] at hdeg ⊢; exact hdeg

/-- Helper: any admissible pair `(S', T')` in `B.swap` for swapped `ell` yields an admissible
    pair `(T', S')` in `B` of the exact same order. -/
theorem h_ell_bipartite_ge_swap {mX mY : Nat} (B : BipartiteGraph mX mY)
    (ell : Fin (mX + mY) → Bool) :
    h_ell B.toSimpleGraph ell ≥ h_ell B.swap.toSimpleGraph (splitVec (rightPart ell) (leftPart ell)) := by
  let ell' := splitVec (rightPart ell) (leftPart ell)
  obtain ⟨U, hU_adm, hU_sz⟩ := exists_admissible_eq_h_ell B.swap.toSimpleGraph ell'
  let S : Fin mX → Bool := rightPart U
  let T : Fin mY → Bool := leftPart U
  have hUeq : U = splitVec T S := by
    funext v
    unfold splitVec T S leftPart rightPart
    by_cases hv : v.val < mY
    · simp [hv]
    · simp only [dif_neg hv]; congr 1; apply Fin.ext; dsimp only; omega
  have hAdm : IsAdmissible B.toSimpleGraph ell (splitVec S T) := by
    apply isAdmissible_bipartite_of_mulVec
    · intro x hSx
      have hv : U ⟨mY + x.val, by omega⟩ = true := hSx
      have hadm_v := hU_adm ⟨mY + x.val, by omega⟩ hv
      have hdeg := degIn_mod2_eq_dot B.swap.toSimpleGraph U ⟨mY + x.val, by omega⟩
      rw [hUeq, bipartite_dot_right] at hdeg
      have htr : transpose B.swap.adj = B.adj := rfl
      rw [htr] at hdeg
      have hell'_v : ell' ⟨mY + x.val, by omega⟩ = leftPart ell x := by
        unfold ell' splitVec
        have hge : ¬(mY + x.val < mY) := by omega
        simp only [dif_neg hge]
        congr 1; apply Fin.ext; dsimp only; omega
      rw [hell'_v, hUeq] at hadm_v
      rw [hadm_v] at hdeg
      cases hx : leftPart ell x <;> simp [hx] at hdeg ⊢ <;> exact hdeg
    · intro y hTy
      have hv : U ⟨y.val, by omega⟩ = true := hTy
      have hadm_v := hU_adm ⟨y.val, by omega⟩ hv
      have hdeg := degIn_mod2_eq_dot B.swap.toSimpleGraph U ⟨y.val, by omega⟩
      rw [hUeq, bipartite_dot_left] at hdeg
      have hell'_v : ell' ⟨y.val, by omega⟩ = rightPart ell y := by
        unfold ell' splitVec; simp [y.isLt]
      rw [hell'_v, hUeq] at hadm_v
      rw [hadm_v] at hdeg
      cases hy : rightPart ell y <;> simp [hy] at hdeg ⊢ <;> exact hdeg
  have hle := h_ell_ge_of_admissible B.toSimpleGraph ell (splitVec S T) hAdm
  rw [sizeOfSet_splitVec] at hle
  rw [hUeq, sizeOfSet_splitVec] at hU_sz
  dsimp only [ell'] at hU_sz
  omega

/-- Well-ordering helper on `Nat`: if a predicate `P : Nat → Prop` holds for some `k`,
    there exists a smallest `m` satisfying `P`. -/
private theorem exists_min_nat (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ j, j < n ∧ P j
    · obtain ⟨j, hjlt, hjP⟩ := hlt
      exact ih j hjlt hjP
    · refine ⟨n, hk, fun j hjP => ?_⟩
      by_cases hjn : j < n
      · exact absurd ⟨j, hjn, hjP⟩ hlt
      · omega

/--
**Lemma 4.1 (Bipartite One-Sided Completion):**
For every bipartite graph `B = (X, Y; M)`, every parity assignment `ell`, and every subset
`T ⊆ Y`, letting `Q(T) = {x ∈ X : (M T)_x = ell_X(x)}`, there exists an `ell`-admissible
induced subgraph of order at least `|Q(T)|`.
-/
theorem bipartite_one_sided_completion {mX mY : Nat} (B : BipartiteGraph mX mY)
    (ell : Fin (mX + mY) → Bool) (T : Fin mY → Bool) :
    h_ell B.toSimpleGraph ell ≥ sizeOfSet (fun x => mulVec B.adj T x == leftPart ell x) := by
  let ellX : Fin mX → Bool := leftPart ell
  let ellY : Fin mY → Bool := rightPart ell
  let Q : Fin mX → Bool := fun x => mulVec B.adj T x == ellX x
  have hQ_T : ∀ x, Q x = true → mulVec B.adj T x = ellX x := by
    intro x hx; exact eq_of_beq hx
  -- Choose `T'` minimizing `sizeOfSet T'` subject to `∀ x, Q x = true → mulVec B.adj T' x = ellX x`.
  obtain ⟨m_min, ⟨T', hT'_sat, hT'_sz⟩, hmin⟩ :=
    exists_min_nat (fun k => ∃ T' : Fin mY → Bool, (∀ x, Q x = true → mulVec B.adj T' x = ellX x) ∧ sizeOfSet T' = k)
      ⟨sizeOfSet T, T, hQ_T, rfl⟩
  -- Define restricted matrix `M_QT x y := Q x && T' y && B.adj x y`.
  let M_QT : Fin mX → Fin mY → Bool := fun x y => Q x && T' y && B.adj x y
  -- Claim: any `u ∈ ker(M_QT)` vanishes on `T'` (by minimality of `sizeOfSet T'`).
  have hker_vanish : ∀ u : Fin mY → Bool, mulVec M_QT u = zeroVec → ∀ y, T' y = true → u y = false := by
    intro u hu y0 hT'y0
    cases huy0 : u y0
    · rfl
    · exfalso
      let T'' : Fin mY → Bool := fun y => xor (T' y) (T' y && u y)
      have hT''_sat : ∀ x, Q x = true → mulVec B.adj T'' x = ellX x := by
        intro x hQx
        have h1 : mulVec B.adj T'' x = xor (mulVec B.adj T' x) (mulVec M_QT u x) := by
          unfold mulVec dot M_QT T''
          rw [← xorList_xor]
          apply xorList_congr
          intro y _
          rw [hQx]
          cases T' y <;> cases u y <;> cases B.adj x y <;> rfl
        have h2 := congrFun hu x
        unfold zeroVec at h2
        rw [h1, h2, Bool.xor_false, hT'_sat x hQx]
      have hT''_lt : sizeOfSet T'' < sizeOfSet T' := by
        unfold sizeOfSet
        have hmem : y0 ∈ List.finRange mY := List.mem_finRange y0
        have hnd : (List.finRange mY).Nodup := List.nodup_finRange mY
        have hsub : ∀ y, T'' y = true → T' y = true := by
          intro y hy; unfold T'' at hy; cases hTy : T' y <;> simp [hTy] at hy ⊢
        have hdrop : T'' y0 = false := by unfold T''; rw [hT'y0, huy0]; rfl
        generalize List.finRange mY = L at hmem hnd
        induction L with
        | nil => cases hmem
        | cons a rest ihL =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.countP_cons]
          by_cases hay : a = y0
          · subst hay
            rw [hT'y0, hdrop]
            have hle : List.countP T'' rest ≤ List.countP T' rest := by
              clear ihL hmem hnd hnd'
              induction rest with
              | nil => exact Nat.le_refl 0
              | cons b bs ihb =>
                simp only [List.countP_cons]
                cases h1 : T'' b
                · cases T' b <;> simp <;> omega
                · rw [hsub b h1]; simp; omega
            simp; omega
          · have hy_rest : y0 ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hay)
            have hrec := ihL hy_rest hnd'.2
            cases h1 : T'' a
            · cases T' a <;> simp <;> omega
            · rw [hsub a h1]; simp; omega
      have hle_min := hmin (sizeOfSet T'') ⟨T'', hT''_sat, rfl⟩
      omega
  -- By `ker_perp_eq_rowSpace`, `ellY_T'` is in the row space of `M_QT`.
  let ellY_T' : Fin mY → Bool := fun y => T' y && ellY y
  have hperp : ∀ u : Fin mY → Bool, mulVec M_QT u = zeroVec → dot ellY_T' u = false := by
    intro u hu
    unfold dot ellY_T'
    have h := xorList_congr (List.finRange mY) (fun y => (T' y && ellY y) && u y) (fun _ => false)
      (fun y _ => by
        cases hTy : T' y
        · rfl
        · rw [hker_vanish u hu y hTy]; simp)
    rw [h, xorList_false]
  obtain ⟨s0, hs0⟩ := ker_perp_eq_rowSpace M_QT ellY_T' hperp
  -- Project `s0` onto `Q`: `s1 x := Q x && s0 x`.
  let s1 : Fin mX → Bool := fun x => Q x && s0 x
  have hs1_eq : mulVec (transpose M_QT) s1 = ellY_T' := by
    rw [← hs0]
    funext y
    unfold mulVec dot transpose M_QT s1
    apply xorList_congr
    intro x _
    cases Q x <;> cases T' y <;> cases B.adj x y <;> cases s0 x <;> rfl
  have hs1_supp : ∀ x, Q x = false → s1 x = false := by
    intro x hx; unfold s1; rw [hx]; rfl
  -- Apply `exists_large_weight_in_coset_on_subset` to `transpose M_QT` on support `Q`.
  obtain ⟨u, hu_ker, hu_supp, hu_wt⟩ :=
    exists_large_weight_in_coset_on_subset (transpose M_QT) Q s1 hs1_supp
  let S : Fin mX → Bool := xorVec s1 u
  -- Bound `pivotCount (transpose M_QT) ≤ sizeOfSet T'`.
  have hpiv_le : pivotCount (transpose M_QT) ≤ sizeOfSet T' := by
    apply pivotCount_le_row_support (transpose M_QT) T'
    intro y hy x
    unfold transpose M_QT; rw [hy]; simp
  -- Verify `splitVec S T'` is `ell`-admissible in `B.toSimpleGraph`.
  have hAdm : IsAdmissible B.toSimpleGraph ell (splitVec S T') := by
    apply isAdmissible_bipartite_of_mulVec
    · intro x hSx
      have hQx : Q x = true := by
        cases hq : Q x
        · exfalso
          unfold S xorVec at hSx
          rw [hs1_supp x hq, hu_supp x hq] at hSx
          cases hSx
        · rfl
      exact hT'_sat x hQx
    · intro y hT'y
      have h1 : mulVec (transpose M_QT) S y = ellY_T' y := by
        unfold S
        have hl := congrFun (mulVec_xor (transpose M_QT) s1 u) y
        rw [hl]
        unfold xorVec
        rw [congrFun hs1_eq y, congrFun hu_ker y]
        unfold zeroVec; simp
      have h2 : mulVec (transpose M_QT) S y = mulVec (transpose B.adj) S y := by
        unfold mulVec dot transpose M_QT
        apply xorList_congr
        intro x _
        rw [hT'y]
        cases hqx : Q x
        · have hSxf : S x = false := by
            unfold S xorVec; rw [hs1_supp x hqx, hu_supp x hqx]; rfl
          rw [hSxf]; simp
        · simp
      rw [← h2, h1]
      unfold ellY_T'
      rw [hT'y]; rfl
  have hle := h_ell_ge_of_admissible B.toSimpleGraph ell (splitVec S T') hAdm
  rw [sizeOfSet_splitVec] at hle
  change sizeOfSet Q ≤ h_ell B.toSimpleGraph ell
  change sizeOfSet S + pivotCount (transpose M_QT) ≥ sizeOfSet Q at hu_wt
  omega

/-! ### 5C. Averaging over `F_2^m` and Theorem 4(a), 4(b), 4(c) -/

/-- Flip a single bit `y0` of a Boolean vector `T`. -/
def flipBit {n : Nat} (y0 : Fin n) (T : Fin n → Bool) : Fin n → Bool :=
  fun j => if j == y0 then !T j else T j

private theorem flipBit_invol {n : Nat} (y0 : Fin n) (T : Fin n → Bool) :
    flipBit y0 (flipBit y0 T) = T := by
  funext j
  unfold flipBit
  by_cases hj : j = y0
  · subst hj; simp
  · have hbeq : (j == y0) = false := beq_false_of_ne hj
    simp [hbeq]

private theorem mulVec_flipBit {m n : Nat} (M : Fin m → Fin n → Bool) (y0 : Fin n)
    (T : Fin n → Bool) (x : Fin m) (hM : M x y0 = true) :
    mulVec M (flipBit y0 T) x = !(mulVec M T x) := by
  have heq : flipBit y0 T = xorVec T (fun j => j == y0) := by
    funext j; unfold flipBit xorVec
    by_cases hj : j = y0
    · subst hj; simp
    · have hbeq : (j == y0) = false := beq_false_of_ne hj
      simp [hbeq]
  rw [heq]
  have hlin := congrFun (mulVec_xor M T (fun j => j == y0)) x
  rw [hlin]
  have he : mulVec M (fun j => j == y0) x = true := by
    unfold mulVec dot
    have hmem : y0 ∈ List.finRange n := List.mem_finRange y0
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    generalize List.finRange n = L at hmem hnd
    induction L with
    | nil => cases hmem
    | cons a rest ihL =>
      have hnd' := List.nodup_cons.mp hnd
      rw [xorList_cons]
      by_cases hay : a = y0
      · subst hay
        have hzero : xorList rest (fun j => M x j && (j == a)) = false := by
          have h := xorList_congr rest (fun j => M x j && (j == a)) (fun _ => false)
            (fun j hj => by
              have hne : (j == a) = false := beq_false_of_ne (fun heq => hnd'.1 (heq ▸ hj))
              simp [hne])
          rw [h, xorList_false]
        rw [hzero, hM]; simp
      · have hbeq : (a == y0) = false := beq_false_of_ne hay
        have hy_rest : y0 ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hay)
        rw [ihL hy_rest hnd'.2]; simp [hbeq]
  unfold xorVec
  rw [he]
  cases mulVec M T x <;> rfl

private theorem list_sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem list_sum_map_const {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem list_sum_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    (L1.map (fun a => (L2.map (fun b => f a b)).sum)).sum =
      (L2.map (fun b => (L1.map (fun a => f a b)).sum)).sum := by
  induction L1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction L2 with
    | nil => rfl
    | cons b t2 ih2 => rw [List.map_cons, List.sum_cons, ← ih2]; rfl
  | cons a t1 ih1 =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih1, ← list_sum_map_add]

private theorem nodup_allBoolVecs : (n : Nat) → (allBoolVecs n).Nodup
  | 0 => by simp [allBoolVecs]
  | n + 1 => by
    have ih := nodup_allBoolVecs n
    unfold allBoolVecs
    generalize allBoolVecs n = L at ih
    induction L with
    | nil => simp
    | cons f fs ihL =>
      have hnd := List.nodup_cons.mp ih
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, ?_, ihL hnd.2⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | hmem2
        · have := congrFun heq 0; simp [finCons_zero] at this
        · obtain ⟨g, hg, hfg⟩ := List.mem_flatMap.mp hmem2
          have htail : g = f := by
            funext i
            rcases List.mem_cons.mp hfg with h1 | h2
            · have := congrFun h1 i.succ; simp [finCons_succ] at this; exact this.symm
            · have h2' : finCons false f = finCons true g := (List.mem_cons.mp h2).resolve_right (by simp)
              have := congrFun h2' i.succ; simp [finCons_succ] at this; exact this.symm
          exact hnd.1 (htail ▸ hg)
      · intro hmem
        obtain ⟨g, hg, hfg⟩ := List.mem_flatMap.mp hmem
        have htail : g = f := by
          funext i
          rcases List.mem_cons.mp hfg with h1 | h2
          · have := congrFun h1 i.succ; simp [finCons_succ] at this; exact this.symm
          · have h2' : finCons true f = finCons true g := (List.mem_cons.mp h2).resolve_right (by simp)
            have := congrFun h2' i.succ; simp [finCons_succ] at this; exact this.symm
        exact hnd.1 (htail ▸ hg)

private theorem list_sum_perm_of_invol {n : Nat} (y0 : Fin n) (f : (Fin n → Bool) → Nat) :
    ((allBoolVecs n).map (fun T => f (flipBit y0 T))).sum = ((allBoolVecs n).map f).sum := by
  -- Use `countP`-style induction: actually, any bijection on a `Nodup` complete list preserves `sum`!
  -- Prove a 10-line helper for any `L` and `M` with `L.Nodup`, `M.Nodup`, `∀ x ∈ L, x ∈ M`, `∀ x ∈ M, x ∈ L`.
  suffices h : ∀ (L M : List (Fin n → Bool)), L.Nodup → M.Nodup →
      (∀ x, x ∈ L ↔ x ∈ M) → (L.map f).sum = (M.map f).sum by
    have hmap_nd : ((allBoolVecs n).map (flipBit y0)).Nodup := by
      have hnd := nodup_allBoolVecs n
      generalize allBoolVecs n = L at hnd
      induction L with
      | nil => simp
      | cons a t ih =>
        have hnd' := List.nodup_cons.mp hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd'.2⟩
        intro hmem
        obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
        have hab : b = a := by
          have := congrArg (flipBit y0) heq
          rwa [flipBit_invol, flipBit_invol] at this
        exact hnd'.1 (hab ▸ hb)
    have hiff : ∀ x, x ∈ (allBoolVecs n).map (flipBit y0) ↔ x ∈ allBoolVecs n := by
      intro x
      constructor
      · intro _; exact mem_allBoolVecs x
      · intro _
        exact List.mem_map.mpr ⟨flipBit y0 x, mem_allBoolVecs _, flipBit_invol y0 x⟩
    have hcomp : ((allBoolVecs n).map (fun T => f (flipBit y0 T))) =
        (((allBoolVecs n).map (flipBit y0)).map f) := by
      rw [List.map_map]; rfl
    rw [hcomp]
    exact h ((allBoolVecs n).map (flipBit y0)) (allBoolVecs n) hmap_nd (nodup_allBoolVecs n) hiff
  intro L
  induction L with
  | nil =>
    intro M _ _ hiff
    cases M with
    | nil => rfl
    | cons b bs =>
      have := (hiff b).mpr List.mem_cons_self
      cases this
  | cons a t ih =>
    intro M hL hM hiff
    have hL' := List.nodup_cons.mp hL
    have haM : a ∈ M := (hiff a).mp List.mem_cons_self
    -- Split `M` around `a` via `M.erase a`
    have hsum_erase : ∀ (K : List (Fin n → Bool)), a ∈ K → K.Nodup →
        (K.map f).sum = f a + ((K.erase a).map f).sum := by
      intro K haK hK
      induction K with
      | nil => cases haK
      | cons b bs ihK =>
        have hK' := List.nodup_cons.mp hK
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head]
        · have hbeq : (b == a) = false := beq_false_of_ne hba
          have ha_bs : a ∈ bs := (List.mem_cons.mp haK).resolve_left (Ne.symm hba)
          rw [List.erase_cons, hbeq]
          simp only [Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
          have hrec := ihK ha_bs hK'.2
          omega
    rw [hsum_erase M haM hM]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    apply ih (M.erase a) hL'.2 (hM.erase a)
    intro x
    constructor
    · intro hx
      have hxa : x ≠ a := fun h => hL'.1 (h ▸ hx)
      have hxM : x ∈ M := (hiff x).mp (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hxa).mpr hxM
    · intro hx
      have hxa : x ≠ a := by
        intro heq; subst heq
        exact (List.Nodup.not_mem_erase hM) hx
      have hxM : x ∈ M := List.mem_of_mem_erase hx
      exact (List.mem_cons.mp ((hiff x).mpr hxM)).resolve_left hxa

private theorem list_exists_ge_avg {α : Type} (L : List α) (hL : L ≠ []) (f : α → Nat) (c : Nat)
    (hsum : 2 * (L.map f).sum ≥ c * L.length) :
    ∃ x ∈ L, 2 * f x ≥ c := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hsum
      exact ⟨a, List.mem_cons_self, by omega⟩
    | cons b bs =>
      by_cases ha : 2 * f a ≥ c
      · exact ⟨a, List.mem_cons_self, ha⟩
      · simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
        have hsum' : 2 * ((b :: bs).map f).sum ≥ c * (b :: bs).length := by
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum ⊢
          have hmul : c * (bs.length + 1 + 1) = c * (bs.length + 1) + c := Nat.mul_succ c (bs.length + 1)
          omega
        obtain ⟨x, hx, hfx⟩ := ih (by simp) hsum'
        exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- Averaging lemma over `F_2^{mY}`: if every row of `M` is nonzero, then some `T` satisfies
    `2 * |{x : (M T)_x = ellX(x)}| ≥ mX`. -/
theorem exists_vec_ge_half {mX mY : Nat} (M : Fin mX → Fin mY → Bool) (ellX : Fin mX → Bool)
    (hdeg : ∀ x : Fin mX, ∃ y : Fin mY, M x y = true) :
    ∃ T : Fin mY → Bool, 2 * sizeOfSet (fun x => mulVec M T x == ellX x) ≥ mX := by
  let ind (x : Fin mX) (T : Fin mY → Bool) : Nat :=
    if mulVec M T x == ellX x then 1 else 0
  have hsize : ∀ T : Fin mY → Bool,
      sizeOfSet (fun x => mulVec M T x == ellX x) = ((List.finRange mX).map (fun x => ind x T)).sum := by
    intro T
    unfold sizeOfSet ind
    generalize List.finRange mX = L
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      cases (mulVec M T a == ellX a) <;> simp [ih] <;> omega
  have hrow : ∀ x : Fin mX, 2 * ((allBoolVecs mY).map (fun T => ind x T)).sum = (allBoolVecs mY).length := by
    intro x
    obtain ⟨y0, hy0⟩ := hdeg x
    have hflip := list_sum_perm_of_invol y0 (fun T => ind x T)
    have hpair : ∀ T : Fin mY → Bool, ind x T + ind x (flipBit y0 T) = 1 := by
      intro T
      unfold ind
      rw [mulVec_flipBit M y0 T x hy0]
      cases mulVec M T x <;> cases ellX x <;> rfl
    have hadd := list_sum_map_add (allBoolVecs mY) (fun T => ind x T) (fun T => ind x (flipBit y0 T))
    have hconst : ((allBoolVecs mY).map (fun T => ind x T + ind x (flipBit y0 T))).sum =
        (allBoolVecs mY).length := by
      have heq : (allBoolVecs mY).map (fun T => ind x T + ind x (flipBit y0 T)) =
          (allBoolVecs mY).map (fun _ => 1) := by
        apply List.map_congr_left
        intro T _; exact hpair T
      rw [heq, list_sum_map_const, Nat.mul_one]
    omega
  have htotal : 2 * ((allBoolVecs mY).map (fun T => sizeOfSet (fun x => mulVec M T x == ellX x))).sum =
      mX * (allBoolVecs mY).length := by
    have h1 : ((allBoolVecs mY).map (fun T => sizeOfSet (fun x => mulVec M T x == ellX x))).sum =
        ((List.finRange mX).map (fun x => ((allBoolVecs mY).map (fun T => ind x T)).sum)).sum := by
      rw [← list_sum_swap]
      congr 1
      apply List.map_congr_left
      intro T _; exact hsize T
    rw [h1]
    have h2 : 2 * ((List.finRange mX).map (fun x => ((allBoolVecs mY).map (fun T => ind x T)).sum)).sum =
        ((List.finRange mX).map (fun x => 2 * ((allBoolVecs mY).map (fun T => ind x T)).sum)).sum := by
      generalize List.finRange mX = L
      induction L with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; omega
    rw [h2]
    have h3 : (List.finRange mX).map (fun x => 2 * ((allBoolVecs mY).map (fun T => ind x T)).sum) =
        (List.finRange mX).map (fun _ => (allBoolVecs mY).length) := by
      apply List.map_congr_left
      intro x _; exact hrow x
    rw [h3, list_sum_map_const, List.length_finRange]
  have hne : allBoolVecs mY ≠ [] := by
    intro h
    have hmem := mem_allBoolVecs (zeroVec : Fin mY → Bool)
    rw [h] at hmem; cases hmem
  obtain ⟨T, _, hT⟩ := list_exists_ge_avg (allBoolVecs mY) hne
    (fun T => sizeOfSet (fun x => mulVec M T x == ellX x)) mX (by omega)
  exact ⟨T, hT⟩

/--
**Theorem 4(a) (Bipartite `n/4` & Half-Side Lower Bound — beats `2n/11` and `n/5`):**
For every bipartite graph `B = (X, Y; M)` with minimum degree `δ(B) ≥ 1`:
`2 * f_oe(B) ≥ |X|`, `2 * f_oe(B) ≥ |Y|`, and hence `4 * f_oe(B) ≥ |X| + |Y|`.
-/
theorem bipartite_f_oe_ge_half_sides {mX mY : Nat} (B : BipartiteGraph mX mY)
    (hdeg : B.MinDegGeOne) :
    2 * f_oe B.toSimpleGraph ≥ mX ∧
    2 * f_oe B.toSimpleGraph ≥ mY ∧
    4 * f_oe B.toSimpleGraph ≥ mX + mY := by
  have hX : 2 * f_oe B.toSimpleGraph ≥ mX := by
    obtain ⟨ell, hell⟩ := exists_ell_eq_f_oe B.toSimpleGraph
    rw [← hell]
    obtain ⟨T, hT⟩ := exists_vec_ge_half B.adj (leftPart ell) hdeg.1
    have hcomp := bipartite_one_sided_completion B ell T
    omega
  have hY : 2 * f_oe B.toSimpleGraph ≥ mY := by
    obtain ⟨ell, hell⟩ := exists_ell_eq_f_oe B.toSimpleGraph
    rw [← hell]
    have hswap := h_ell_bipartite_ge_swap B ell
    let ell' := splitVec (rightPart ell) (leftPart ell)
    obtain ⟨S, hS⟩ := exists_vec_ge_half B.swap.adj (leftPart ell') hdeg.2
    have hcomp := bipartite_one_sided_completion B.swap ell' S
    dsimp only [ell'] at hcomp hS
    omega
  exact ⟨hX, hY, by omega⟩

/--
**Theorem 4(b) (Bipartite `F_2`-Rank Lower Bound):**
For every bipartite graph `B = (X, Y; M)` (even without `δ(B) ≥ 1`),
`f_oe(B) ≥ pivotCount (transpose M)` and `f_oe(B) ≥ pivotCount M`.
-/
theorem bipartite_f_oe_ge_rank {mX mY : Nat} (B : BipartiteGraph mX mY) :
    f_oe B.toSimpleGraph ≥ pivotCount (transpose B.adj) ∧
    f_oe B.toSimpleGraph ≥ pivotCount B.adj := by
  have h1 : f_oe B.toSimpleGraph ≥ pivotCount (transpose B.adj) := by
    obtain ⟨ell, hell⟩ := exists_ell_eq_f_oe B.toSimpleGraph
    rw [← hell]
    obtain ⟨I, hI_sz, hI_surj⟩ := exists_surj_on_pivots B.adj
    obtain ⟨T, hT⟩ := hI_surj (leftPart ell)
    have hcomp := bipartite_one_sided_completion B ell T
    have hsub : sizeOfSet I ≤ sizeOfSet (fun x => mulVec B.adj T x == leftPart ell x) := by
      unfold sizeOfSet
      generalize List.finRange mX = L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons a t ih =>
        simp only [List.countP_cons]
        cases hIa : I a
        · cases (mulVec B.adj T a == leftPart ell a) <;> simp <;> omega
        · have heq := hT a hIa
          rw [heq]; simp; omega
    omega
  have h2 : f_oe B.toSimpleGraph ≥ pivotCount B.adj := by
    obtain ⟨ell, hell⟩ := exists_ell_eq_f_oe B.toSimpleGraph
    rw [← hell]
    have hswap := h_ell_bipartite_ge_swap B ell
    let ell' := splitVec (rightPart ell) (leftPart ell)
    obtain ⟨I, hI_sz, hI_surj⟩ := exists_surj_on_pivots B.swap.adj
    obtain ⟨S, hS⟩ := hI_surj (leftPart ell')
    have hcomp := bipartite_one_sided_completion B.swap ell' S
    have hsub : sizeOfSet I ≤ sizeOfSet (fun y => mulVec B.swap.adj S y == leftPart ell' y) := by
      unfold sizeOfSet
      generalize List.finRange mY = L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons a t ih =>
        simp only [List.countP_cons]
        cases hIa : I a
        · cases (mulVec B.swap.adj S a == leftPart ell' a) <;> simp <;> omega
        · have heq := hS a hIa
          rw [heq]; simp; omega
    have htr : transpose B.swap.adj = B.adj := rfl
    rw [htr] at hI_sz
    dsimp only [ell'] at hcomp hsub
    omega
  exact ⟨h1, h2⟩

/--
**Corollary (Full Conjecture 4.1 for High-Rank / Invertible Bipartite Graphs):**
If `2 * pivotCount (transpose M) ≥ mX + mY` or `2 * pivotCount M ≥ mX + mY`
(e.g., any invertible square bipartite graph or half-graph), then `2 * f_oe(B) ≥ f_o(B)`.
-/
theorem bipartite_full_rank_proves_conj_4_1 {mX mY : Nat} (B : BipartiteGraph mX mY)
    (hrank : 2 * pivotCount (transpose B.adj) ≥ mX + mY ∨ 2 * pivotCount B.adj ≥ mX + mY) :
    2 * f_oe B.toSimpleGraph ≥ f_o B.toSimpleGraph := by
  have hfo : f_o B.toSimpleGraph ≤ mX + mY := by
    obtain ⟨S, _, hS⟩ := exists_admissible_eq_h_ell B.toSimpleGraph (fun _ => true)
    have hle : sizeOfSet S ≤ mX + mY := by
      unfold sizeOfSet
      exact Nat.le_trans (List.countP_le_length) (by simp)
    unfold f_o; omega
  have hr := bipartite_f_oe_ge_rank B
  rcases hrank with h1 | h2 <;> omega

/-- Helper for Theorem 4(c): given `M : Fin mX → Fin mY → Bool`, `t1 : Fin mY → Bool`, and
    `s1 : Fin mX → Bool` maximizing `|B|` where `B = {y : (M^T s1)_y = ellY y}`,
    there exists `t : Fin mY → Bool` supported on `B` with `M t = M t1` and
    `|t| + pivotCount M ≥ |B|`. -/
private theorem exists_supported_coset_vec {mX mY : Nat} (M : Fin mX → Fin mY → Bool)
    (ellY : Fin mY → Bool) (t1 : Fin mY → Bool) (s1 : Fin mX → Bool)
    (hmax : ∀ s : Fin mX → Bool,
      sizeOfSet (fun y => mulVec (transpose M) s y == ellY y) ≤
      sizeOfSet (fun y => mulVec (transpose M) s1 y == ellY y)) :
    ∃ t : Fin mY → Bool,
      mulVec M t = mulVec M t1 ∧
      (∀ y, (mulVec (transpose M) s1 y == ellY y) = false → t y = false) ∧
      sizeOfSet t + pivotCount M ≥ sizeOfSet (fun y => mulVec (transpose M) s1 y == ellY y) := by
  let B : Fin mY → Bool := fun y => mulVec (transpose M) s1 y == ellY y
  -- Step 1: any `v_hat = M^T w1` vanishing on `B` must be identically zero (by maximality of `|B|`).
  have hvanish : ∀ w1 : Fin mX → Bool,
      (∀ y, B y = true → mulVec (transpose M) w1 y = false) →
      ∀ y, mulVec (transpose M) w1 y = false := by
    intro w1 hB0 y0
    cases hv0 : mulVec (transpose M) w1 y0
    · rfl
    · exfalso
      let s2 : Fin mX → Bool := xorVec s1 w1
      have hgt : sizeOfSet B < sizeOfSet (fun y => mulVec (transpose M) s2 y == ellY y) := by
        unfold sizeOfSet
        have hmem : y0 ∈ List.finRange mY := List.mem_finRange y0
        have hnd : (List.finRange mY).Nodup := List.nodup_finRange mY
        have hBy0 : B y0 = false := by
          cases hb : B y0
          · rfl
          · have := hB0 y0 hb; rw [hv0] at this; cases this
        have hB2_y0 : (mulVec (transpose M) s2 y0 == ellY y0) = true := by
          have hl := congrFun (mulVec_xor (transpose M) s1 w1) y0
          dsimp only [s2]
          rw [hl]
          unfold xorVec
          rw [hv0]
          unfold B at hBy0
          cases h1 : mulVec (transpose M) s1 y0 <;> cases h2 : ellY y0 <;> simp [h1, h2] at hBy0 ⊢
        have hsub : ∀ y, B y = true → (mulVec (transpose M) s2 y == ellY y) = true := by
          intro y hBy
          have hl := congrFun (mulVec_xor (transpose M) s1 w1) y
          dsimp only [s2]
          rw [hl]
          unfold xorVec
          rw [hB0 y hBy, Bool.xor_false]
          exact hBy
        generalize List.finRange mY = L at hmem hnd
        induction L with
        | nil => cases hmem
        | cons a rest ihL =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.countP_cons]
          by_cases hay : a = y0
          · subst hay
            rw [hBy0, hB2_y0]
            have hle : List.countP B rest ≤ List.countP (fun y => mulVec (transpose M) s2 y == ellY y) rest := by
              clear ihL hmem hnd hnd'
              induction rest with
              | nil => exact Nat.le_refl 0
              | cons b bs ihb =>
                simp only [List.countP_cons]
                cases h1 : B b
                · cases (mulVec (transpose M) s2 b == ellY b) <;> simp <;> omega
                · rw [hsub b h1]; simp; omega
            simp; omega
          · have hy_rest : y0 ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hay)
            have hrec := ihL hy_rest hnd'.2
            cases h1 : B a
            · cases (mulVec (transpose M) s2 a == ellY a) <;> simp <;> omega
            · rw [hsub a h1]; simp; omega
      have hle_max := hmax s2
      change sizeOfSet (fun y => mulVec (transpose M) s2 y == ellY y) ≤ sizeOfSet B at hle_max
      omega
  -- Step 2: construct `P : Fin mY → Fin (mX + mY) → Bool` with `P y = splitVec (M · y) (D_notB y)`
  -- and `target = splitVec zeroVec (fun y => !B y && t1 y)`.
  let P : Fin mY → Fin (mX + mY) → Bool := fun y =>
    splitVec (transpose M y) (fun j => (!B j) && (j == y))
  let target : Fin (mX + mY) → Bool := splitVec zeroVec (fun j => (!B j) && t1 j)
  have hperp : ∀ w : Fin (mX + mY) → Bool, mulVec P w = zeroVec → dot target w = false := by
    intro w hw
    let w1 : Fin mX → Bool := leftPart w
    let w2 : Fin mY → Bool := rightPart w
    have hw_split : w = splitVec w1 w2 := by
      funext v; unfold splitVec w1 w2 leftPart rightPart
      by_cases hv : v.val < mX
      · simp [hv]
      · simp only [dif_neg hv]; congr 1; apply Fin.ext; dsimp only; omega
    have hdiag_dot : ∀ y : Fin mY,
        dot (fun j => (!B j) && (j == y)) w2 = ((!B y) && w2 y) := by
      intro y
      unfold dot
      have hmem : y ∈ List.finRange mY := List.mem_finRange y
      have hnd : (List.finRange mY).Nodup := List.nodup_finRange mY
      generalize List.finRange mY = L at hmem hnd
      induction L with
      | nil => cases hmem
      | cons a rest ihL =>
        have hnd' := List.nodup_cons.mp hnd
        rw [xorList_cons]
        by_cases hay : a = y
        · subst hay
          have hzero : xorList rest (fun j => ((!B j) && (j == a)) && w2 j) = false := by
            have h := xorList_congr rest (fun j => ((!B j) && (j == a)) && w2 j) (fun _ => false)
              (fun j hj => by
                have hne : (j == a) = false := beq_false_of_ne (fun heq => hnd'.1 (heq ▸ hj))
                simp [hne])
            rw [h, xorList_false]
          rw [hzero]; simp
        · have hbeq : (a == y) = false := beq_false_of_ne hay
          have hy_rest : y ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hay)
          rw [ihL hy_rest hnd'.2]; simp [hbeq]
    have hMtw1 : ∀ y : Fin mY, mulVec (transpose M) w1 y = ((!B y) && w2 y) := by
      intro y
      have hy := congrFun hw y
      unfold mulVec zeroVec P at hy
      rw [hw_split, dot_splitVec, hdiag_dot y] at hy
      unfold mulVec
      cases h1 : dot (transpose M y) w1 <;> cases h2 : ((!B y) && w2 y) <;> simp [h1, h2] at hy ⊢
    have hB0 : ∀ y, B y = true → mulVec (transpose M) w1 y = false := by
      intro y hBy; rw [hMtw1 y, hBy]; rfl
    have hall0 : ∀ y, ((!B y) && w2 y) = false := by
      intro y; rw [← hMtw1 y]; exact hvanish w1 hB0 y
    rw [hw_split]
    unfold target
    rw [dot_splitVec]
    have hz1 : dot zeroVec w1 = false := by
      unfold dot zeroVec
      have h := xorList_congr (List.finRange mX) (fun i => false && w1 i) (fun _ => false)
        (fun _ _ => rfl)
      rw [h, xorList_false]
    have hz2 : dot (fun j => (!B j) && t1 j) w2 = false := by
      unfold dot
      have h := xorList_congr (List.finRange mY) (fun j => ((!B j) && t1 j) && w2 j) (fun _ => false)
        (fun j _ => by
          have hj := hall0 j
          cases hBj : B j <;> cases hw2j : w2 j <;> simp [hBj, hw2j] at hj ⊢)
      rw [h, xorList_false]
    rw [hz1, hz2]; rfl
  obtain ⟨u0, hu0⟩ := ker_perp_eq_rowSpace P target hperp
  -- Unpack `u0`: `mulVec M u0 = zeroVec` and `∀ j, B j = false → u0 j = t1 j`.
  have hu0_ker : mulVec M u0 = zeroVec := by
    funext x
    have hx := congrFun hu0 ⟨x.val, by omega⟩
    unfold mulVec dot zeroVec
    unfold mulVec dot transpose P target splitVec at hx
    simp only [x.isLt, dif_pos] at hx
    exact hx
  have hu0_offB : ∀ j : Fin mY, B j = false → u0 j = t1 j := by
    intro j hBj
    have hj := congrFun hu0 ⟨mX + j.val, by omega⟩
    unfold mulVec dot transpose P target splitVec at hj
    have hge : ¬(mX + j.val < mX) := by omega
    simp only [dif_neg hge] at hj
    have hsub : (⟨mX + j.val - mX, by omega⟩ : Fin mY) = j := by apply Fin.ext; dsimp only; omega
    rw [hsub] at hj
    -- Evaluate LHS: `xorList (List.finRange mY) (fun y => ((!B j) && (j == y)) && u0 y) = (!B j) && u0 j`
    have hlhs : xorList (List.finRange mY) (fun y => ((!B j) && (j == y)) && u0 y) = ((!B j) && u0 j) := by
      have hmem : j ∈ List.finRange mY := List.mem_finRange j
      have hnd : (List.finRange mY).Nodup := List.nodup_finRange mY
      generalize List.finRange mY = L at hmem hnd
      induction L with
      | nil => cases hmem
      | cons a rest ihL =>
        have hnd' := List.nodup_cons.mp hnd
        rw [xorList_cons]
        by_cases haj : a = j
        · subst haj
          have hzero : xorList rest (fun y => ((!B a) && (a == y)) && u0 y) = false := by
            have h := xorList_congr rest (fun y => ((!B a) && (a == y)) && u0 y) (fun _ => false)
              (fun y hy => by
                have hne : (a == y) = false := beq_false_of_ne (fun heq => hnd'.1 (heq ▸ hy))
                simp [hne])
            rw [h, xorList_false]
          rw [hzero]; simp
        · have hbeq : (j == a) = false := beq_false_of_ne (Ne.symm haj)
          have hj_rest : j ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm haj)
          rw [ihL hj_rest hnd'.2]; simp [hbeq]
    rw [hlhs, hBj] at hj
    simpa using hj
  -- Set `t0 := xorVec t1 u0`, supported on `B` with `mulVec M t0 = mulVec M t1`.
  let t0 : Fin mY → Bool := xorVec t1 u0
  have ht0_supp : ∀ y, B y = false → t0 y = false := by
    intro y hBy; unfold t0 xorVec; rw [hu0_offB y hBy]; simp
  have ht0_eq : mulVec M t0 = mulVec M t1 := by
    unfold t0; rw [mulVec_xor, hu0_ker]; funext x; unfold xorVec zeroVec; simp
  -- Step 3: apply `exists_large_weight_in_coset_on_subset M B t0 ht0_supp`.
  obtain ⟨u, hu_ker, hu_supp, hu_wt⟩ :=
    exists_large_weight_in_coset_on_subset M B t0 ht0_supp
  refine ⟨xorVec t0 u, ?_, ?_, hu_wt⟩
  · rw [mulVec_xor, ht0_eq, hu_ker]; funext x; unfold xorVec zeroVec; simp
  · intro y hBy; unfold xorVec; rw [ht0_supp y hBy, hu_supp y hBy]; rfl

private theorem list_exists_max {α : Type} (L : List α) (hL : L ≠ []) (f : α → Nat) :
    ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      have hya : y = a := (List.mem_cons.mp hy).resolve_right (by simp)
      subst hya; exact Nat.le_refl _
    | cons b bs =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (by simp)
      by_cases hfa : f a ≥ f m
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hm_max y hy') hfa
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hm_max y hy'

/--
**Theorem 4(c) (Low-Rank Bipartite Sharp Lower Bound):**
For every bipartite graph `B = (X, Y; M)` with minimum degree `δ(B) ≥ 1`:
`f_oe(B) + pivotCount M + pivotCount (transpose M) ≥ (|X| + 1) / 2 + (|Y| + 1) / 2`.
In particular, since `rank_{F_2}(M) = pivotCount M = pivotCount (transpose M)`,
`f_oe(B) ≥ ⌈|X|/2⌉ + ⌈|Y|/2⌉ - 2 * rank_{F_2}(M) ≥ ⌈n/2⌉ - 2 * rank_{F_2}(M)`.
-/
theorem bipartite_f_oe_ge_half_sub_two_rank {mX mY : Nat} (B : BipartiteGraph mX mY)
    (hdeg : B.MinDegGeOne) :
    f_oe B.toSimpleGraph + pivotCount B.adj + pivotCount (transpose B.adj) ≥
      (mX + 1) / 2 + (mY + 1) / 2 := by
  obtain ⟨ell, hell⟩ := exists_ell_eq_f_oe B.toSimpleGraph
  rw [← hell]
  let ellX : Fin mX → Bool := leftPart ell
  let ellY : Fin mY → Bool := rightPart ell
  have hneX : allBoolVecs mX ≠ [] := by
    intro h; have := mem_allBoolVecs (zeroVec : Fin mX → Bool); rw [h] at this; cases this
  have hneY : allBoolVecs mY ≠ [] := by
    intro h; have := mem_allBoolVecs (zeroVec : Fin mY → Bool); rw [h] at this; cases this
  -- Choose `t1` maximizing `|A|` and `s1` maximizing `|B|`.
  obtain ⟨t1, _, ht1_max⟩ := list_exists_max (allBoolVecs mY) hneY
    (fun t => sizeOfSet (fun x => mulVec B.adj t x == ellX x))
  obtain ⟨s1, _, hs1_max⟩ := list_exists_max (allBoolVecs mX) hneX
    (fun s => sizeOfSet (fun y => mulVec (transpose B.adj) s y == ellY y))
  have ht1_all : ∀ t : Fin mY → Bool,
      sizeOfSet (fun x => mulVec B.adj t x == ellX x) ≤
      sizeOfSet (fun x => mulVec B.adj t1 x == ellX x) :=
    fun t => ht1_max t (mem_allBoolVecs t)
  have hs1_all : ∀ s : Fin mX → Bool,
      sizeOfSet (fun y => mulVec (transpose B.adj) s y == ellY y) ≤
      sizeOfSet (fun y => mulVec (transpose B.adj) s1 y == ellY y) :=
    fun s => hs1_max s (mem_allBoolVecs s)
  -- By averaging (`exists_vec_ge_half`), `2 * |A| ≥ mX` and `2 * |B| ≥ mY`.
  obtain ⟨t_avg, ht_avg⟩ := exists_vec_ge_half B.adj ellX hdeg.1
  obtain ⟨s_avg, hs_avg⟩ := exists_vec_ge_half (transpose B.adj) ellY hdeg.2
  have hA_ge : 2 * sizeOfSet (fun x => mulVec B.adj t1 x == ellX x) ≥ mX := by
    have := ht1_all t_avg; omega
  have hB_ge : 2 * sizeOfSet (fun y => mulVec (transpose B.adj) s1 y == ellY y) ≥ mY := by
    have := hs1_all s_avg; omega
  -- Apply `exists_supported_coset_vec` to `B.adj` (getting `t`) and to `transpose B.adj` (getting `s`).
  obtain ⟨t, ht_eq, ht_supp, ht_wt⟩ :=
    exists_supported_coset_vec B.adj ellY t1 s1 hs1_all
  have htr : transpose (transpose B.adj) = B.adj := rfl
  obtain ⟨s, hs_eq, hs_supp, hs_wt⟩ :=
    exists_supported_coset_vec (transpose B.adj) ellX s1 t1 (by simpa [htr] using ht1_all)
  -- Verify `splitVec s t` is `ell`-admissible in `B.toSimpleGraph`!
  have hAdm : IsAdmissible B.toSimpleGraph ell (splitVec s t) := by
    apply isAdmissible_bipartite_of_mulVec
    · intro x hsx
      rw [ht_eq]
      cases hAx : (mulVec B.adj t1 x == ellX x)
      · exfalso
        have := hs_supp x (by simpa [htr] using hAx)
        rw [this] at hsx; cases hsx
      · exact eq_of_beq hAx
    · intro y hty
      rw [hs_eq]
      cases hBy : (mulVec (transpose B.adj) s1 y == ellY y)
      · exfalso
        have := ht_supp y hBy
        rw [this] at hty; cases hty
      · exact eq_of_beq hBy
  have hle := h_ell_ge_of_admissible B.toSimpleGraph ell (splitVec s t) hAdm
  rw [sizeOfSet_splitVec] at hle
  rw [htr] at hs_wt
  omega

end PrescribedDegreeParity

/-!
===========================================================================
SECTION 6: AXIOM VERIFICATION RECEIPTS
===========================================================================
-/

#print axioms PrescribedDegreeParity.conj_4_1_iff_odd_graphs
#print axioms PrescribedDegreeParity.completeGraph_exact_tightness
#print axioms PrescribedDegreeParity.odd_graph_even_admissible_partition
#print axioms PrescribedDegreeParity.bipartite_one_sided_completion
#print axioms PrescribedDegreeParity.bipartite_f_oe_ge_half_sides
#print axioms PrescribedDegreeParity.bipartite_f_oe_ge_rank
#print axioms PrescribedDegreeParity.bipartite_full_rank_proves_conj_4_1
#print axioms PrescribedDegreeParity.bipartite_f_oe_ge_half_sub_two_rank
