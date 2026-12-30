/-
  Disproof of Graffiti.pc Conjecture 174 (Written on the Wall II #174 /
  DeLaViña & Waller, Electron. J. Combin. 15 (2008), #R33, Conjecture 3)

  Conjecture (Graffiti.pc 174, Aug 8, 2005):
    For every finite simple connected graph G of order n >= 2,
      L(G) + b(G) >= n + mu(G) - 1,
    where:
      - L(G) is the maximum number of leaves in a spanning tree of G,
      - b(G) is the maximum order of an induced bipartite subgraph of G,
      - mu(G) = max_{v in V(G)} alpha(G[N(v)]) is the local independence number.

  Disproof (Unbounded Infinite Family):
    For every k >= 2, we construct an explicit finite simple connected graph G_k
    on n = 6*k + 1 vertices (vertex 0 is the central hub; for each j in 0..k-1,
    petal j consists of 3 independent hub-neighbors s_{j,0}, s_{j,1}, s_{j,2}
    at indices 6*j+1..6*j+3 and a triangle K_3 {t_{j,0}, t_{j,1}, t_{j,2}} at
    indices 6*j+4..6*j+6, with s_{j,r} adjacent to t_{j,t} iff r != t) and prove:
      1. G_k is connected,
      2. mu(G_k) >= 3*k (explicit independent neighborhood of hub of size 3*k),
      3. Every spanning tree T of G_k has at most 4*k leaves (since the internal
         vertices of T form a connected dominating set of G_k, and every
         connected dominating set of G_k has size at least 2*k + 1),
      4. Every induced bipartite subgraph (A, B) of G_k has order at most 4*k + 1
         (each petal contributes at most 4 vertices and the hub at most 1).
    Hence for every k >= 2:
      leafCount(T) + (|A| + |B|) + (k - 1) <= (6*k + 1) + 3*k - 1,
    giving an unbounded deficit of at least k - 1 -> infinity.
    In particular, for k = 2 (n = 13), L(G_2) + b(G_2) <= 17 < 18 = 13 + 6 - 1,
    refuting the universal conjecture statement directly.

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Toolchain: Pure Lean 4 v4.33.1 (zero external dependencies, standard axioms only)
-/

namespace GraffitiPC174Disproof

/-! ## 1. Core Finite Simple Graph Definitions -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

inductive Walk {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Type where
  | nil {u : Fin n} : Walk G u u
  | cons {u v w : Fin n} (h : G.adj u v) (p : Walk G v w) : Walk G u w

def Walk.length {n : Nat} {G : SimpleGraph n} : {u v : Fin n} → Walk G u v → Nat
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

def Walk.append {n : Nat} {G : SimpleGraph n} :
    {u v w : Fin n} → Walk G u v → Walk G v w → Walk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

def Walk.reverse {n : Nat} {G : SimpleGraph n} :
    {u v : Fin n} → Walk G u v → Walk G v u
  | _, _, .nil => .nil
  | _, _, .cons h p => p.reverse.append (.cons (G.symm _ _ h) .nil)

def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Nonempty (Walk G u v)

inductive InducedWalk {n : Nat} (G : SimpleGraph n) (P : Fin n → Prop) :
    Fin n → Fin n → Type where
  | nil {u : Fin n} (hu : P u) : InducedWalk G P u u
  | cons {u v w : Fin n} (hu : P u) (h : G.adj u v)
      (p : InducedWalk G P v w) : InducedWalk G P u w

def InducedConnected {n : Nat} (G : SimpleGraph n) (P : Fin n → Prop) : Prop :=
  ∀ u v : Fin n, P u → P v → Nonempty (InducedWalk G P u v)

/-- Degree `<= 1` in `T`. -/
def IsLeafOrIso {n : Nat} (T : SimpleGraph n) (v : Fin n) : Prop :=
  ∀ w₁ w₂ : Fin n, T.adj v w₁ → T.adj v w₂ → w₁ = w₂

/-- Leaf of `T` (degree exactly `1`). -/
def IsLeaf {n : Nat} (T : SimpleGraph n) (v : Fin n) : Prop :=
  (∃ w : Fin n, T.adj v w) ∧ IsLeafOrIso T v

/-- Internal vertex of `T` (degree `>= 2`). -/
def IsInternal {n : Nat} (T : SimpleGraph n) (v : Fin n) : Prop :=
  ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧ T.adj v w₁ ∧ T.adj v w₂

/-- Spanning tree of `G` (connected acyclic spanning subgraph of `G`). -/
structure SpanningTree {n : Nat} (G : SimpleGraph n) where
  sub : SimpleGraph n
  le : ∀ u v, sub.adj u v → G.adj u v
  connected : Connected sub
  acyclic : ∀ (u v : Fin n), sub.adj u v →
    ¬ Nonempty (Walk {
      adj := fun x y => sub.adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
      symm := fun x y ⟨h, hne⟩ => ⟨sub.symm x y h, by
        intro hc; apply hne; cases hc with
        | inl h1 => exact Or.inr ⟨h1.2, h1.1⟩
        | inr h2 => exact Or.inl ⟨h2.2, h2.1⟩⟩
      loopless := fun x ⟨h, _⟩ => sub.loopless x h
    } u v)

/-- Connected dominating set (CDS) of `G`. -/
def IsCDS {n : Nat} (G : SimpleGraph n) (S : Fin n → Prop) : Prop :=
  (∀ v : Fin n, S v ∨ ∃ u : Fin n, S u ∧ G.adj v u) ∧
  InducedConnected G S

/-- Local independence witness: `I` is a duplicate-free independent subset of `N_G(v)`. -/
def IsLocalIndepWitness {n : Nat} (G : SimpleGraph n) (v : Fin n)
    (I : List (Fin n)) : Prop :=
  I.Nodup ∧
  (∀ u ∈ I, G.adj v u) ∧
  (∀ u ∈ I, ∀ w ∈ I, ¬ G.adj u w)

/-- Induced bipartite subgraph witness: disjoint duplicate-free independent sets `A` and `B`. -/
def IsBipartiteSubgraph {n : Nat} (G : SimpleGraph n)
    (A B : List (Fin n)) : Prop :=
  A.Nodup ∧ B.Nodup ∧
  (∀ u ∈ A, u ∉ B) ∧
  (∀ u ∈ A, ∀ w ∈ A, ¬ G.adj u w) ∧
  (∀ u ∈ B, ∀ w ∈ B, ¬ G.adj u w)

/-- Classical boolean indicator of a proposition. -/
noncomputable def cdec (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

theorem cdec_eq_true {P : Prop} (h : P) : cdec P = true :=
  @decide_eq_true P (Classical.propDecidable P) h

theorem cdec_eq_false {P : Prop} (h : ¬ P) : cdec P = false :=
  @decide_eq_false P (Classical.propDecidable P) h

/-- Count of elements in a list satisfying a predicate `P`. -/
noncomputable def countInList {α : Type} (l : List α) (P : α → Prop) : Nat :=
  (l.filter (fun v => cdec (P v))).length

/-- Exact count of vertices in `Fin n` satisfying `P`. -/
noncomputable def countPred {n : Nat} (P : Fin n → Prop) : Nat :=
  countInList (List.finRange n) P

/-- Number of leaves of a spanning tree `T`. -/
noncomputable def leafCount {n : Nat} {G : SimpleGraph n} (T : SpanningTree G) : Nat :=
  countPred (IsLeaf T.sub)

/-! ## 2. Pure Lean 4 Counting Lemmas -/

theorem countInList_nil {α : Type} (P : α → Prop) :
    countInList ([] : List α) P = 0 := rfl

theorem countInList_cons {α : Type} (x : α) (xs : List α) (P : α → Prop) :
    countInList (x :: xs) P = (if cdec (P x) then 1 else 0) + countInList xs P := by
  unfold countInList
  simp only [List.filter]
  cases cdec (P x) <;> simp [Nat.add_comm]

theorem countInList_cons_true {α : Type} {x : α} (xs : List α) {P : α → Prop} (hx : P x) :
    countInList (x :: xs) P = countInList xs P + 1 := by
  unfold countInList
  simp only [List.filter, cdec_eq_true hx, List.length_cons]

theorem countInList_cons_false {α : Type} {x : α} (xs : List α) {P : α → Prop} (hx : ¬ P x) :
    countInList (x :: xs) P = countInList xs P := by
  unfold countInList
  simp only [List.filter, cdec_eq_false hx]

theorem countInList_add_compl {α : Type} (l : List α) (P : α → Prop) :
    countInList l P + countInList l (fun v => ¬ P v) = l.length := by
  induction l with
  | nil => simp [countInList]
  | cons x xs ih =>
    cases Classical.em (P x) with
    | inl hp =>
      rw [countInList_cons_true xs hp, countInList_cons_false xs (fun h => h hp)]
      simp only [List.length_cons]
      omega
    | inr hnp =>
      rw [countInList_cons_false xs hnp, countInList_cons_true xs hnp]
      simp only [List.length_cons]
      omega

theorem countPred_add_compl {n : Nat} (P : Fin n → Prop) :
    countPred P + countPred (fun v => ¬ P v) = n := by
  unfold countPred
  have h := countInList_add_compl (List.finRange n) P
  rw [List.length_finRange] at h
  exact h

theorem countInList_mono {α : Type} (l : List α) {P Q : α → Prop} (h : ∀ v, P v → Q v) :
    countInList l P ≤ countInList l Q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases Classical.em (P x) with
    | inl hp =>
      rw [countInList_cons_true xs hp, countInList_cons_true xs (h x hp)]
      omega
    | inr hnp =>
      rw [countInList_cons_false xs hnp]
      cases Classical.em (Q x) with
      | inl hq => rw [countInList_cons_true xs hq]; omega
      | inr hnq => rw [countInList_cons_false xs hnq]; exact ih

theorem countPred_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ v, P v → Q v) :
    countPred P ≤ countPred Q :=
  countInList_mono (List.finRange n) h

theorem countInList_append {α : Type} (l₁ l₂ : List α) (P : α → Prop) :
    countInList (l₁ ++ l₂) P = countInList l₁ P + countInList l₂ P := by
  induction l₁ with
  | nil => simp [countInList]
  | cons x xs ih =>
    cases Classical.em (P x) with
    | inl hp =>
      simp only [List.cons_append]
      rw [countInList_cons_true (xs ++ l₂) hp, countInList_cons_true xs hp, ih]
      omega
    | inr hnp =>
      simp only [List.cons_append]
      rw [countInList_cons_false (xs ++ l₂) hnp, countInList_cons_false xs hnp, ih]

theorem countInList_disj_union {α : Type} (l : List α) (P Q : α → Prop)
    (hdisj : ∀ x, P x → ¬ Q x) :
    countInList l (fun x => P x ∨ Q x) = countInList l P + countInList l Q := by
  induction l with
  | nil => simp [countInList]
  | cons x xs ih =>
    cases Classical.em (P x) with
    | inl hp =>
      have hnq : ¬ Q x := hdisj x hp
      rw [countInList_cons_true xs (Or.inl hp), countInList_cons_true xs hp,
          countInList_cons_false xs hnq, ih]
      omega
    | inr hnp =>
      cases Classical.em (Q x) with
      | inl hq =>
        rw [countInList_cons_true xs (Or.inr hq), countInList_cons_false xs hnp,
            countInList_cons_true xs hq, ih]
        omega
      | inr hnq =>
        have hnor : ¬ (P x ∨ Q x) := fun h => h.elim hnp hnq
        rw [countInList_cons_false xs hnor, countInList_cons_false xs hnp,
            countInList_cons_false xs hnq, ih]

theorem erase_mem_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} {l : List α}
    (hne : x ≠ y) (hx : x ∈ l) : x ∈ l.erase y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.erase]
    cases hzy : (z == y) with
    | true =>
      have hzeq : z = y := eq_of_beq hzy
      cases hx with
      | head => exact absurd hzeq hne
      | tail _ hxs => exact hxs
    | false =>
      cases hx with
      | head => exact List.mem_cons_self ..
      | tail _ hxs => exact List.mem_cons_of_mem z (ih hxs)

theorem length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {y : α} {l : List α}
    (hy : y ∈ l) : (l.erase y).length + 1 = l.length := by
  induction l with
  | nil => cases hy
  | cons z zs ih =>
    simp only [List.erase]
    cases hzy : (z == y) with
    | true => simp
    | false =>
      have hzne : z ≠ y := fun h => by subst h; simp at hzy
      cases hy with
      | head => exact absurd rfl hzne
      | tail _ hys =>
        simp only [List.length_cons]
        have := ih hys
        omega

theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α]
    {L M : List α} (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ M) :
    L.length ≤ M.length := by
  induction L generalizing M with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxM : x ∈ M := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ M.erase x := fun y hy =>
      erase_mem_of_ne (fun h => hnd.1 (h ▸ hy)) (hsub y (List.mem_cons_of_mem x hy))
    have hle := ih hnd.2 hsub'
    have hlen := length_erase_of_mem hxM
    simp only [List.length_cons]
    omega

theorem nodup_length_le_countPred {n : Nat} {P : Fin n → Prop}
    {L : List (Fin n)} (hnd : L.Nodup) (hsub : ∀ x ∈ L, P x) :
    L.length ≤ countPred P := by
  unfold countPred countInList
  apply nodup_length_le_of_subset hnd
  intro x hx
  rw [List.mem_filter]
  exact ⟨List.mem_finRange x, cdec_eq_true (hsub x hx)⟩

theorem countInList_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (P : α → Prop) :
    countInList l₁ P ≤ countInList l₂ P := by
  unfold countInList
  apply nodup_length_le_of_subset
  · exact hnd₁.filter _
  · intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩

/-! ## 3. Fundamental Theorem: Non-Leaves of Any Spanning Tree Form a CDS -/

theorem exists_adj_of_walk_ne {n : Nat} {T : SimpleGraph n} {u v : Fin n}
    (p : Walk T u v) (hne : u ≠ v) : ∃ w : Fin n, T.adj u w := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h _ => exact ⟨_, h⟩

/-- If `n >= 3` and `T` is connected, every non-internal vertex has an internal neighbor. -/
theorem non_internal_dominated {n : Nat} (hn : n ≥ 3) {T : SimpleGraph n}
    (hconn : Connected T) (v : Fin n) (hni : ¬ IsInternal T v) :
    ∃ u : Fin n, IsInternal T u ∧ T.adj v u := by
  have hv_nb : ∃ u : Fin n, T.adj v u := by
    let z : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hzv : v ≠ z := by
      intro heq
      have : v.val = (v.val + 1) % n := congrArg Fin.val heq
      by_cases hlt : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have hveq : v.val + 1 = n := by omega
        rw [hveq, Nat.mod_self] at this; omega
    obtain ⟨p⟩ := hconn v z
    exact exists_adj_of_walk_ne p hzv
  obtain ⟨u, hvu⟩ := hv_nb
  refine ⟨u, ?_, hvu⟩
  cases Classical.em (IsInternal T u) with
  | inl hu => exact hu
  | inr hnu =>
    have hz_ex : ∃ z : Fin n, z ≠ v ∧ z ≠ u := by
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨2, by omega⟩
      have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
      have hac : a ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
      have hbc : b ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [b, c] at hv; omega
      by_cases h1 : a = v
      · by_cases h2 : b = u
        · exact ⟨c, fun h => hac (h1 ▸ h.symm), fun h => hbc (h2 ▸ h.symm)⟩
        · exact ⟨b, fun h => hab (h1 ▸ h.symm), h2⟩
      · by_cases h2 : a = u
        · by_cases h3 : b = v
          · exact ⟨c, fun h => hbc (h3 ▸ h.symm), fun h => hac (h2 ▸ h.symm)⟩
          · exact ⟨b, h3, fun h => hab (h2 ▸ h.symm)⟩
        · exact ⟨a, h1, h2⟩
    obtain ⟨z, hzv, hzu⟩ := hz_ex
    have hv_only : ∀ w, T.adj v w → w = u := by
      intro w hvw
      cases Classical.em (w = u) with
      | inl h => exact h
      | inr hne => exact absurd ⟨w, u, hne, hvw, hvu⟩ hni
    have hu_only : ∀ w, T.adj u w → w = v := by
      intro w huw
      cases Classical.em (w = v) with
      | inl h => exact h
      | inr hne => exact absurd ⟨w, v, hne, huw, T.symm v u hvu⟩ hnu
    have hstay : ∀ {x y : Fin n} (p : Walk T x y), (x = v ∨ x = u) → (y = v ∨ y = u) := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h _ ih =>
        intro hx
        apply ih
        cases hx with
        | inl hxv => subst hxv; exact Or.inr (hv_only _ h)
        | inr hxu => subst hxu; exact Or.inl (hu_only _ h)
    obtain ⟨p⟩ := hconn v z
    cases hstay p (Or.inl rfl) with
    | inl h => exact absurd h hzv
    | inr h => exact absurd h hzu

/-- A walk of minimal length from `u` to `v` has all internal vertices of degree `>= 2`. -/
theorem inducedWalk_of_min_walk {n : Nat} {T : SimpleGraph n} :
    ∀ (m : Nat) {u v : Fin n} (p : Walk T u v),
      p.length = m →
      (∀ (q : Walk T u v), p.length ≤ q.length) →
      IsInternal T u → IsInternal T v →
      Nonempty (InducedWalk T (IsInternal T) u v) := by
  intro m
  induction m with
  | zero =>
    intro u v p hlen _ hu _
    cases p with
    | nil => exact ⟨.nil hu⟩
    | cons _ _ => simp [Walk.length] at hlen
  | succ m ih =>
    intro u v p hlen hmin hu hv
    cases p with
    | nil => simp [Walk.length] at hlen
    | cons h p' =>
      rename_i w
      cases p' with
      | nil => exact ⟨.cons hu h (.nil hv)⟩
      | cons h2 p'' =>
        rename_i x
        have hux : u ≠ x := by
          intro heq
          subst heq
          have hle := hmin p''
          simp [Walk.length] at hle
          omega
        have hw_int : IsInternal T w := ⟨u, x, hux, T.symm u w h, h2⟩
        have hmin' : ∀ (q : Walk T w v), (Walk.cons h2 p'').length ≤ q.length := by
          intro q
          have hle := hmin (Walk.cons h q)
          simp [Walk.length] at hle ⊢
          omega
        have hlen' : (Walk.cons h2 p'').length = m := by
          simp [Walk.length] at hlen ⊢
          omega
        obtain ⟨iw⟩ := ih (Walk.cons h2 p'') hlen' hmin' hw_int hv
        exact ⟨.cons hu h iw⟩

/-- Well-ordering on `Nat` to pick a minimum-length walk. -/
theorem exists_min_walk {n : Nat} {T : SimpleGraph n} {u v : Fin n}
    (h : Nonempty (Walk T u v)) :
    ∃ (m : Nat) (p : Walk T u v), p.length = m ∧ ∀ (q : Walk T u v), p.length ≤ q.length := by
  suffices ∀ (k : Nat), (∃ p : Walk T u v, p.length ≤ k) →
      ∃ (m : Nat) (p : Walk T u v), p.length = m ∧ ∀ (q : Walk T u v), p.length ≤ q.length by
    obtain ⟨p⟩ := h
    exact this p.length ⟨p, Nat.le_refl _⟩
  intro k
  induction k with
  | zero =>
    intro ⟨p, hp⟩
    exact ⟨0, p, by omega, fun q => by omega⟩
  | succ k ih =>
    intro ⟨p, hp⟩
    cases Classical.em (∃ q : Walk T u v, q.length ≤ k) with
    | inl hex => exact ih hex
    | inr hnex =>
      refine ⟨p.length, p, rfl, fun q => ?_⟩
      cases Classical.em (q.length ≤ k) with
      | inl hq => exact absurd ⟨q, hq⟩ hnex
      | inr hnq => omega

/-- Lift an `InducedWalk` from a subgraph `T.sub` to `G`. -/
def InducedWalk.lift {n : Nat} {G : SimpleGraph n} (T : SpanningTree G)
    {P : Fin n → Prop} : {u v : Fin n} →
    InducedWalk T.sub P u v → InducedWalk G P u v
  | _, _, .nil hu => .nil hu
  | _, _, .cons hu h p => .cons hu (T.le _ _ h) (p.lift T)

/-- For any spanning tree `T` of `G` (with `n >= 3`), the internal vertices of `T` form a CDS of `G`. -/
theorem internal_isCDS {n : Nat} (hn : n ≥ 3) {G : SimpleGraph n} (T : SpanningTree G) :
    IsCDS G (IsInternal T.sub) := by
  constructor
  · intro v
    cases Classical.em (IsInternal T.sub v) with
    | inl hi => exact Or.inl hi
    | inr hni =>
      obtain ⟨u, hu, hvu⟩ := non_internal_dominated hn T.connected v hni
      exact Or.inr ⟨u, hu, T.le v u hvu⟩
  · intro u v hu hv
    obtain ⟨m, p, hlen, hmin⟩ := exists_min_walk (T.connected u v)
    obtain ⟨iw⟩ := inducedWalk_of_min_walk m p hlen hmin hu hv
    exact ⟨iw.lift T⟩

/-- Every leaf is not an internal vertex, so `leafCount T + countPred (IsInternal T.sub) <= n`. -/
theorem leafCount_add_internal_le {n : Nat} {G : SimpleGraph n} (T : SpanningTree G) :
    leafCount T + countPred (IsInternal T.sub) ≤ n := by
  have hsub : ∀ v : Fin n, IsLeaf T.sub v → ¬ IsInternal T.sub v := by
    intro v ⟨_, hdeg⟩ ⟨w₁, w₂, hne, h1, h2⟩
    exact hne (hdeg w₁ w₂ h1 h2)
  have hmono : leafCount T ≤ countPred (fun v => ¬ IsInternal T.sub v) :=
    countPred_mono hsub
  have hsum := countPred_add_compl (IsInternal T.sub)
  omega

/-! ## 4. The Unbounded Counterexample Family `G_k` (`n = 6*k + 1`, `k >= 2`) -/

def petalOf (v : Nat) : Nat := (v - 1) / 6
def slotOf (v : Nat) : Nat := (v - 1) % 6

/-- Adjacency relation for `G_k`. -/
def gkAdj (k : Nat) (u v : Fin (6 * k + 1)) : Prop :=
  (u.val = 0 ∧ v.val ≥ 1 ∧ slotOf v.val < 3) ∨
  (v.val = 0 ∧ u.val ≥ 1 ∧ slotOf u.val < 3) ∨
  (u.val ≥ 1 ∧ v.val ≥ 1 ∧ petalOf u.val = petalOf v.val ∧
    ( (slotOf u.val < 3 ∧ slotOf v.val ≥ 3 ∧ slotOf u.val + 3 ≠ slotOf v.val) ∨
      (slotOf v.val < 3 ∧ slotOf u.val ≥ 3 ∧ slotOf v.val + 3 ≠ slotOf u.val) ∨
      (slotOf u.val ≥ 3 ∧ slotOf v.val ≥ 3 ∧ slotOf u.val ≠ slotOf v.val) ))

def Gk (k : Nat) : SimpleGraph (6 * k + 1) where
  adj := gkAdj k
  symm := by
    intro u v h
    rcases h with h1 | h2 | ⟨hu, hv, hp, hbody⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · right; right
      refine ⟨hv, hu, hp.symm, ?_⟩
      rcases hbody with ha | hb | hc
      · exact Or.inr (Or.inl ha)
      · exact Or.inl hb
      · exact Or.inr (Or.inr ⟨hc.2.1, hc.1, Ne.symm hc.2.2⟩)
  loopless := by
    intro v h
    rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨_, _, _, hbody⟩
    · omega
    · omega
    · rcases hbody with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, hne⟩
      · omega
      · omega
      · exact hne rfl

def hubV (k : Nat) : Fin (6 * k + 1) := ⟨0, by omega⟩

def spokeV (k : Nat) (j : Nat) (hj : j < k) (r : Nat) (hr : r < 3) : Fin (6 * k + 1) :=
  ⟨6 * j + 1 + r, by omega⟩

def triV (k : Nat) (j : Nat) (hj : j < k) (t : Nat) (ht : t < 3) : Fin (6 * k + 1) :=
  ⟨6 * j + 4 + t, by omega⟩

theorem petalOf_spokeV (k j : Nat) (hj : j < k) (r : Nat) (hr : r < 3) :
    petalOf (spokeV k j hj r hr).val = j := by
  simp only [petalOf, spokeV]; omega

theorem slotOf_spokeV (k j : Nat) (hj : j < k) (r : Nat) (hr : r < 3) :
    slotOf (spokeV k j hj r hr).val = r := by
  simp only [slotOf, spokeV]; omega

theorem petalOf_triV (k j : Nat) (hj : j < k) (t : Nat) (ht : t < 3) :
    petalOf (triV k j hj t ht).val = j := by
  simp only [petalOf, triV]; omega

theorem slotOf_triV (k j : Nat) (hj : j < k) (t : Nat) (ht : t < 3) :
    slotOf (triV k j hj t ht).val = 3 + t := by
  simp only [slotOf, triV]; omega

theorem gkAdj_hub_spoke (k j : Nat) (hj : j < k) (r : Nat) (hr : r < 3) :
    (Gk k).adj (hubV k) (spokeV k j hj r hr) := by
  left
  refine ⟨rfl, by simp only [spokeV]; omega, ?_⟩
  rw [slotOf_spokeV]; exact hr

theorem gkAdj_spoke_tri (k j : Nat) (hj : j < k) (r t : Nat) (hr : r < 3) (ht : t < 3)
    (hne : r ≠ t) :
    (Gk k).adj (spokeV k j hj r hr) (triV k j hj t ht) := by
  right; right
  refine ⟨by simp only [spokeV]; omega, by simp only [triV]; omega, ?_, Or.inl ?_⟩
  · rw [petalOf_spokeV, petalOf_triV]
  · rw [slotOf_spokeV, slotOf_triV]
    exact ⟨hr, by omega, by omega⟩

theorem gkAdj_tri_tri (k j : Nat) (hj : j < k) (t₁ t₂ : Nat) (h1 : t₁ < 3) (h2 : t₂ < 3)
    (hne : t₁ ≠ t₂) :
    (Gk k).adj (triV k j hj t₁ h1) (triV k j hj t₂ h2) := by
  right; right
  refine ⟨by simp only [triV]; omega, by simp only [triV]; omega, ?_, Or.inr (Or.inr ?_)⟩
  · rw [petalOf_triV, petalOf_triV]
  · rw [slotOf_triV, slotOf_triV]
    exact ⟨by omega, by omega, by omega⟩

/-! ### 4.1 Connectivity of `G_k` -/

theorem walk_hub_to (k : Nat) (v : Fin (6 * k + 1)) :
    Nonempty (Walk (Gk k) (hubV k) v) := by
  by_cases hv0 : v.val = 0
  · have : v = hubV k := Fin.ext hv0
    subst this
    exact ⟨.nil⟩
  · have hv1 : v.val ≥ 1 := by omega
    let j := petalOf v.val
    let s := slotOf v.val
    have hj : j < k := by simp only [j, petalOf]; omega
    have hs : s < 6 := by simp only [s, slotOf]; omega
    have hveq : v.val = 6 * j + 1 + s := by simp only [j, s, petalOf, slotOf]; omega
    by_cases hslt : s < 3
    · have hv_is : v = spokeV k j hj s hslt := Fin.ext hveq
      rw [hv_is]
      exact ⟨.cons (gkAdj_hub_spoke k j hj s hslt) .nil⟩
    · have ht : s - 3 < 3 := by omega
      have hv_is : v = triV k j hj (s - 3) ht := Fin.ext (by simp only [triV]; omega)
      rw [hv_is]
      let r := (s - 3 + 1) % 3
      have hr : r < 3 := Nat.mod_lt _ (by decide)
      have hne : r ≠ s - 3 := by simp only [r]; omega
      exact ⟨.cons (gkAdj_hub_spoke k j hj r hr)
        (.cons (gkAdj_spoke_tri k j hj r (s - 3) hr ht hne) .nil)⟩

theorem Gk_connected (k : Nat) : Connected (Gk k) := by
  intro u v
  obtain ⟨pu⟩ := walk_hub_to k u
  obtain ⟨pv⟩ := walk_hub_to k v
  exact ⟨pu.reverse.append pv⟩

/-! ### 4.2 Local Independence Lower Bound `mu(G_k) >= 3*k` -/

def spokesList (k : Nat) : List (Fin (6 * k + 1)) :=
  (List.finRange (6 * k + 1)).filter (fun v => decide (v.val ≥ 1 ∧ slotOf v.val < 3))

theorem spokesList_nodup (k : Nat) : (spokesList k).Nodup :=
  (List.nodup_finRange (6 * k + 1)).filter _

theorem spokesList_witness (k : Nat) :
    IsLocalIndepWitness (Gk k) (hubV k) (spokesList k) := by
  refine ⟨spokesList_nodup k, ?_, ?_⟩
  · intro u hu
    unfold spokesList at hu
    rw [List.mem_filter] at hu
    have hcond : u.val ≥ 1 ∧ slotOf u.val < 3 := of_decide_eq_true hu.2
    exact Or.inl ⟨rfl, hcond.1, hcond.2⟩
  · intro u hu w hw hadj
    unfold spokesList at hu hw
    rw [List.mem_filter] at hu hw
    have hcu : u.val ≥ 1 ∧ slotOf u.val < 3 := of_decide_eq_true hu.2
    have hcw : w.val ≥ 1 ∧ slotOf w.val < 3 := of_decide_eq_true hw.2
    rcases hadj with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, _, hbody⟩
    · omega
    · omega
    · rcases hbody with ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨h3, _, _⟩ <;> omega

def petalVerts (k j : Nat) (hj : j < k) : List (Fin (6 * k + 1)) :=
  [spokeV k j hj 0 (by decide), spokeV k j hj 1 (by decide), spokeV k j hj 2 (by decide),
   triV k j hj 0 (by decide), triV k j hj 1 (by decide), triV k j hj 2 (by decide)]

theorem petalVerts_nodup (k j : Nat) (hj : j < k) : (petalVerts k j hj).Nodup := by
  unfold petalVerts
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    (intro h; have hv := congrArg Fin.val h; simp only [spokeV, triV] at hv; omega)

def allPetalsAux (k : Nat) : (m : Nat) → m ≤ k → List (Fin (6 * k + 1))
  | 0, _ => []
  | m + 1, hm => allPetalsAux k m (Nat.le_of_succ_le hm) ++ petalVerts k m hm

theorem mem_allPetalsAux_iff (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k) (v : Fin (6 * k + 1)),
      v ∈ allPetalsAux k m hm ↔ (v.val ≥ 1 ∧ petalOf v.val < m) := by
  intro m
  induction m with
  | zero =>
    intro _ v
    simp [allPetalsAux]
  | succ m ih =>
    intro hm v
    unfold allPetalsAux
    rw [List.mem_append, ih (Nat.le_of_succ_le hm)]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨h1.1, Nat.lt_succ_of_lt h1.2⟩
      | inr h2 =>
        unfold petalVerts at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (refine ⟨?_, ?_⟩ <;> (simp only [spokeV, triV, petalOf]; omega))
    · intro ⟨hv1, hp⟩
      by_cases hlt : petalOf v.val < m
      · exact Or.inl ⟨hv1, hlt⟩
      · right
        have hpeq : petalOf v.val = m := by omega
        have hslot : slotOf v.val < 6 := by simp only [slotOf]; omega
        have hval : v.val = 6 * m + 1 + slotOf v.val := by
          simp only [petalOf, slotOf] at hpeq ⊢; omega
        unfold petalVerts
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        match hs_eq : slotOf v.val with
        | 0 => exact Or.inl (Fin.ext (by simp only [spokeV]; omega))
        | 1 => exact Or.inr (Or.inl (Fin.ext (by simp only [spokeV]; omega)))
        | 2 => exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp only [spokeV]; omega))))
        | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp only [triV]; omega)))))
        | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp only [triV]; omega))))))
        | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp only [triV]; omega))))))
        | n + 6 => omega

theorem allPetalsAux_nodup (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k), (allPetalsAux k m hm).Nodup := by
  intro m
  induction m with
  | zero => intro _; exact List.nodup_nil
  | succ m ih =>
    intro hm
    unfold allPetalsAux
    rw [List.nodup_append]
    refine ⟨ih (Nat.le_of_succ_le hm), petalVerts_nodup k m hm, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (mem_allPetalsAux_iff k m (Nat.le_of_succ_le hm) a).mp ha
    unfold petalVerts at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (have hp := h1.2; simp only [spokeV, triV, petalOf] at hp; omega)

def allVertsDecomp (k : Nat) : List (Fin (6 * k + 1)) :=
  hubV k :: allPetalsAux k k (Nat.le_refl k)

theorem allVertsDecomp_nodup (k : Nat) : (allVertsDecomp k).Nodup := by
  unfold allVertsDecomp
  rw [List.nodup_cons]
  refine ⟨?_, allPetalsAux_nodup k k (Nat.le_refl k)⟩
  intro hmem
  have h := (mem_allPetalsAux_iff k k (Nat.le_refl k) (hubV k)).mp hmem
  simp only [hubV] at h; omega

theorem mem_allVertsDecomp (k : Nat) (v : Fin (6 * k + 1)) :
    v ∈ allVertsDecomp k := by
  unfold allVertsDecomp
  by_cases hv0 : v.val = 0
  · have : v = hubV k := Fin.ext hv0
    subst this
    exact List.mem_cons_self ..
  · apply List.mem_cons_of_mem
    rw [mem_allPetalsAux_iff]
    exact ⟨by omega, by simp only [petalOf]; omega⟩

theorem countPred_eq_allVertsDecomp (k : Nat) (P : Fin (6 * k + 1) → Prop) :
    countPred P = countInList (allVertsDecomp k) P := by
  apply Nat.le_antisymm
  · exact countInList_le_of_nodup_subset (List.nodup_finRange _)
      (fun x _ => mem_allVertsDecomp k x) P
  · exact countInList_le_of_nodup_subset (allVertsDecomp_nodup k)
      (fun x _ => List.mem_finRange x) P

theorem countInList_allPetalsAux_le (k : Nat) (P : Fin (6 * k + 1) → Prop) (c : Nat)
    (hcap : ∀ (j : Nat) (hj : j < k), countInList (petalVerts k j hj) P ≤ c) :
    ∀ (m : Nat) (hm : m ≤ k), countInList (allPetalsAux k m hm) P ≤ c * m := by
  intro m
  induction m with
  | zero => intro _; simp [allPetalsAux, countInList]
  | succ m ih =>
    intro hm
    unfold allPetalsAux
    rw [countInList_append]
    have h1 := ih (Nat.le_of_succ_le hm)
    have h2 := hcap m hm
    have hmul : c * (m + 1) = c * m + c := Nat.mul_succ c m
    omega

theorem countInList_allPetalsAux_ge (k : Nat) (P : Fin (6 * k + 1) → Prop) (c : Nat)
    (hlow : ∀ (j : Nat) (hj : j < k), c ≤ countInList (petalVerts k j hj) P) :
    ∀ (m : Nat) (hm : m ≤ k), c * m ≤ countInList (allPetalsAux k m hm) P := by
  intro m
  induction m with
  | zero => intro _; simp [allPetalsAux, countInList]
  | succ m ih =>
    intro hm
    unfold allPetalsAux
    rw [countInList_append]
    have h1 := ih (Nat.le_of_succ_le hm)
    have h2 := hlow m hm
    have hmul : c * (m + 1) = c * m + c := Nat.mul_succ c m
    omega

theorem spokesList_length_ge (k : Nat) : 3 * k ≤ (spokesList k).length := by
  have heq : (spokesList k).length =
      countPred (fun v : Fin (6 * k + 1) => v.val ≥ 1 ∧ slotOf v.val < 3) := by
    unfold spokesList countPred countInList
    congr 1
    apply List.filter_congr
    intro x _
    by_cases h : x.val ≥ 1 ∧ slotOf x.val < 3
    · rw [decide_eq_true h, cdec_eq_true h]
    · rw [decide_eq_false h, cdec_eq_false h]
  rw [heq, countPred_eq_allVertsDecomp]
  unfold allVertsDecomp
  rw [countInList_cons_false _ (by simp only [hubV]; omega)]
  apply countInList_allPetalsAux_ge k _ 3
  intro j hj
  unfold petalVerts
  rw [countInList_cons_true _ ⟨by simp only [spokeV]; omega, by rw [slotOf_spokeV]; decide⟩]
  rw [countInList_cons_true _ ⟨by simp only [spokeV]; omega, by rw [slotOf_spokeV]; decide⟩]
  rw [countInList_cons_true _ ⟨by simp only [spokeV]; omega, by rw [slotOf_spokeV]; decide⟩]
  omega

/-! ### 4.3 Connected Dominating Set Lower Bound `|S| >= 2*k + 1` (for `k >= 2`) -/

theorem gkAdj_same_petal {k : Nat} {u v : Fin (6 * k + 1)}
    (hu : u.val ≥ 1) (hv : v.val ≥ 1) (hadj : (Gk k).adj u v) :
    petalOf u.val = petalOf v.val := by
  rcases hadj with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, hp, _⟩
  · omega
  · omega
  · exact hp

theorem inducedWalk_avoiding_hub_same_petal {k : Nat} {S : Fin (6 * k + 1) → Prop}
    (hnohub : ¬ S (hubV k)) :
    ∀ {u v : Fin (6 * k + 1)} (_ : InducedWalk (Gk k) S u v),
      petalOf u.val = petalOf v.val := by
  intro u v p
  induction p with
  | nil _ => rfl
  | cons hu hadj p' ih =>
    rename_i x y z
    have hx : x.val ≥ 1 := by
      by_cases h0 : x.val = 0
      · have hx0 : x = hubV k := Fin.ext h0
        exact absurd (hx0 ▸ hu) hnohub
      · omega
    have hy_in : S y := by
      cases p' with
      | nil hy => exact hy
      | cons hy _ _ => exact hy
    have hy : y.val ≥ 1 := by
      by_cases h0 : y.val = 0
      · have hy0 : y = hubV k := Fin.ext h0
        exact absurd (hy0 ▸ hy_in) hnohub
      · omega
    exact (gkAdj_same_petal hx hy hadj).trans ih

theorem cds_contains_hub {k : Nat} (hk : k ≥ 2) {S : Fin (6 * k + 1) → Prop}
    (hcds : IsCDS (Gk k) S) : S (hubV k) := by
  cases Classical.em (S (hubV k)) with
  | inl h => exact h
  | inr hnohub =>
    have hpet : ∀ (j : Nat) (hj : j < k),
        ∃ u : Fin (6 * k + 1), S u ∧ u.val ≥ 1 ∧ petalOf u.val = j := by
      intro j hj
      let t0 := triV k j hj 0 (by decide)
      rcases hcds.1 t0 with ht | ⟨u, hu, hadj⟩
      · exact ⟨t0, ht, by simp only [t0, triV]; omega, petalOf_triV k j hj 0 (by decide)⟩
      · have hu1 : u.val ≥ 1 := by
          by_cases h0 : u.val = 0
          · have hu0 : u = hubV k := Fin.ext h0
            exact absurd (hu0 ▸ hu) hnohub
          · omega
        have hp := gkAdj_same_petal (by simp only [t0, triV]; omega) hu1 hadj
        rw [petalOf_triV] at hp
        exact ⟨u, hu, hu1, hp.symm⟩
    obtain ⟨u0, hu0, _, hp0⟩ := hpet 0 (by omega)
    obtain ⟨u1, hu1, _, hp1⟩ := hpet 1 (by omega)
    obtain ⟨iw⟩ := hcds.2 u0 u1 hu0 hu1
    have heq := inducedWalk_avoiding_hub_same_petal hnohub iw
    omega

theorem mem_petalVerts_of_petalOf {k j : Nat} (hj : j < k) {x : Fin (6 * k + 1)}
    (hx1 : x.val ≥ 1) (hpx : petalOf x.val = j) :
    x ∈ petalVerts k j hj := by
  have hval : x.val = 6 * j + 1 + slotOf x.val := by
    simp only [petalOf, slotOf] at hpx ⊢; omega
  have hlt6 : slotOf x.val < 6 := by simp only [slotOf]; omega
  unfold petalVerts
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  match hsm : slotOf x.val with
  | 0 => exact Or.inl (Fin.ext (by simp only [spokeV]; omega))
  | 1 => exact Or.inr (Or.inl (Fin.ext (by simp only [spokeV]; omega)))
  | 2 => exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp only [spokeV]; omega))))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp only [triV]; omega)))))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp only [triV]; omega))))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp only [triV]; omega))))))
  | m + 6 => omega

theorem cds_petal_ge_two {k : Nat} (hk : k ≥ 2) {S : Fin (6 * k + 1) → Prop}
    (hcds : IsCDS (Gk k) S) (j : Nat) (hj : j < k) :
    2 ≤ countInList (petalVerts k j hj) S := by
  have hhub : S (hubV k) := cds_contains_hub hk hcds
  suffices ∃ x y : Fin (6 * k + 1), x ≠ y ∧
      x ∈ petalVerts k j hj ∧ y ∈ petalVerts k j hj ∧ S x ∧ S y by
    obtain ⟨x, y, hxy, hx, hy, hsx, hsy⟩ := this
    have hnd : [x, y].Nodup := by simp [List.nodup_cons, hxy]
    have hle := countInList_le_of_nodup_subset hnd
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> assumption) S
    rw [countInList_cons_true _ hsx, countInList_cons_true _ hsy, countInList_nil] at hle
    exact hle
  have hdom_in_petal : ∀ (t : Nat) (ht : t < 3),
      ∃ x : Fin (6 * k + 1), x ∈ petalVerts k j hj ∧ S x ∧
        (x = triV k j hj t ht ∨ (Gk k).adj (triV k j hj t ht) x) := by
    intro t ht
    let tv := triV k j hj t ht
    rcases hcds.1 tv with hst | ⟨x, hsx, hadj⟩
    · exact ⟨tv, mem_petalVerts_of_petalOf hj (by simp only [tv, triV]; omega) (petalOf_triV k j hj t ht),
        hst, Or.inl rfl⟩
    · have hx1 : x.val ≥ 1 := by
        rcases hadj with ⟨h0, _, _⟩ | ⟨_, _, hslot⟩ | ⟨_, hx1, _, _⟩
        · simp only [tv, triV] at h0; omega
        · rw [slotOf_triV] at hslot; omega
        · exact hx1
      have hpx : petalOf x.val = j := by
        have hp := gkAdj_same_petal (by simp only [tv, triV]; omega) hx1 hadj
        rw [petalOf_triV] at hp; exact hp.symm
      exact ⟨x, mem_petalVerts_of_petalOf hj hx1 hpx, hsx, Or.inr hadj⟩
  obtain ⟨x, hxmem, hsx, _⟩ := hdom_in_petal 0 (by decide)
  by_cases hxs : slotOf x.val < 3
  · obtain ⟨y, hymem, hsy, hydom⟩ := hdom_in_petal (slotOf x.val) hxs
    have hne : x ≠ y := by
      intro heq
      subst heq
      cases hydom with
      | inl hEq =>
        have h1 := congrArg (fun z : Fin (6 * k + 1) => slotOf z.val) hEq
        rw [slotOf_triV] at h1; omega
      | inr hadj =>
        rcases hadj with ⟨h0, _, _⟩ | ⟨_, _, hslot⟩ | ⟨_, _, _, hbody⟩
        · simp only [triV] at h0; omega
        · rw [slotOf_triV] at hslot; omega
        · rcases hbody with ⟨h1, _, _⟩ | ⟨_, _, hneq⟩ | ⟨_, h2, _⟩
          · rw [slotOf_triV] at h1; omega
          · rw [slotOf_triV] at hneq; omega
          · omega
    exact ⟨x, y, hne, hxmem, hymem, hsx, hsy⟩
  · obtain ⟨iw⟩ := hcds.2 x (hubV k) hsx hhub
    cases iw with
    | nil _ =>
      unfold petalVerts at hxmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
      rcases hxmem with h | h | h | h | h | h <;>
        (have hv := congrArg Fin.val h; simp only [hubV, spokeV, triV] at hv; omega)
    | cons hu hadj p' =>
      rename_i y
      have hsy : S y := by
        cases p' with
        | nil hy => exact hy
        | cons hy _ _ => exact hy
      have hne : x ≠ y := fun h => (Gk k).loopless x (h ▸ hadj)
      have hx1 : x.val ≥ 1 := by
        unfold petalVerts at hxmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
        rcases hxmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [spokeV, triV]; omega)
      have hy1 : y.val ≥ 1 := by
        rcases hadj with ⟨h0, _, _⟩ | ⟨_, _, hslot⟩ | ⟨_, hy1, _, _⟩
        · omega
        · omega
        · exact hy1
      have hpx : petalOf x.val = j := by
        unfold petalVerts at hxmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
        rcases hxmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (first | exact petalOf_spokeV .. | exact petalOf_triV ..)
      have hpy : petalOf y.val = j := (gkAdj_same_petal hx1 hy1 hadj).symm.trans hpx
      exact ⟨x, y, hne, hxmem, mem_petalVerts_of_petalOf hj hy1 hpy, hsx, hsy⟩

theorem Gk_cds_ge {k : Nat} (hk : k ≥ 2) {S : Fin (6 * k + 1) → Prop}
    (hcds : IsCDS (Gk k) S) : 2 * k + 1 ≤ countPred S := by
  rw [countPred_eq_allVertsDecomp]
  unfold allVertsDecomp
  rw [countInList_cons_true _ (cds_contains_hub hk hcds)]
  have hpet := countInList_allPetalsAux_ge k S 2 (cds_petal_ge_two hk hcds) k (Nat.le_refl k)
  omega

theorem Gk_leafCount_le {k : Nat} (hk : k ≥ 2) (T : SpanningTree (Gk k)) :
    leafCount T ≤ 4 * k := by
  have hcds : IsCDS (Gk k) (IsInternal T.sub) := internal_isCDS (by omega) T
  have hge : 2 * k + 1 ≤ countPred (IsInternal T.sub) := Gk_cds_ge hk hcds
  have hle : leafCount T + countPred (IsInternal T.sub) ≤ 6 * k + 1 :=
    leafCount_add_internal_le T
  omega

/-! ### 4.4 Induced Bipartite Subgraph Upper Bound `|A| + |B| <= 4*k + 1` -/

theorem petal_bipartite_cap (k j : Nat) (hj : j < k)
    {A B : List (Fin (6 * k + 1))} (hbip : IsBipartiteSubgraph (Gk k) A B) :
    countInList (petalVerts k j hj) (fun v => v ∈ A ∨ v ∈ B) ≤ 4 := by
  let s0 := spokeV k j hj 0 (by decide)
  let s1 := spokeV k j hj 1 (by decide)
  let s2 := spokeV k j hj 2 (by decide)
  let t0 := triV k j hj 0 (by decide)
  let t1 := triV k j hj 1 (by decide)
  let t2 := triV k j hj 2 (by decide)
  have hA := hbip.2.2.2.1
  have hB := hbip.2.2.2.2
  have ht01 : (Gk k).adj t0 t1 := gkAdj_tri_tri k j hj 0 1 (by decide) (by decide) (by decide)
  have ht02 : (Gk k).adj t0 t2 := gkAdj_tri_tri k j hj 0 2 (by decide) (by decide) (by decide)
  have ht12 : (Gk k).adj t1 t2 := gkAdj_tri_tri k j hj 1 2 (by decide) (by decide) (by decide)
  have hs01 : (Gk k).adj s0 t1 := gkAdj_spoke_tri k j hj 0 1 (by decide) (by decide) (by decide)
  have hs02 : (Gk k).adj s0 t2 := gkAdj_spoke_tri k j hj 0 2 (by decide) (by decide) (by decide)
  have hs10 : (Gk k).adj s1 t0 := gkAdj_spoke_tri k j hj 1 0 (by decide) (by decide) (by decide)
  have hs12 : (Gk k).adj s1 t2 := gkAdj_spoke_tri k j hj 1 2 (by decide) (by decide) (by decide)
  have hs20 : (Gk k).adj s2 t0 := gkAdj_spoke_tri k j hj 2 0 (by decide) (by decide) (by decide)
  have hs21 : (Gk k).adj s2 t1 := gkAdj_spoke_tri k j hj 2 1 (by decide) (by decide) (by decide)
  let P : Fin (6 * k + 1) → Prop := fun v => v ∈ A ∨ v ∈ B
  have hind : ∀ v : Fin (6 * k + 1), (if cdec (P v) then 1 else 0) ≤ 1 := by
    intro v; cases cdec (P v) <;> decide
  have hsum : countInList (petalVerts k j hj) P =
      (if cdec (P s0) then 1 else 0) + (if cdec (P s1) then 1 else 0) +
      (if cdec (P s2) then 1 else 0) + (if cdec (P t0) then 1 else 0) +
      (if cdec (P t1) then 1 else 0) + (if cdec (P t2) then 1 else 0) := by
    change countInList [s0, s1, s2, t0, t1, t2] P = _
    repeat rw [countInList_cons]
    rw [countInList_nil]
    omega
  rw [hsum]
  have hzero : ∀ v, ¬ P v → (if cdec (P v) then 1 else 0) = 0 := by
    intro v hnp; rw [cdec_eq_false hnp]; rfl
  have hkill : ∀ s ta tb, ta ∈ A → tb ∈ B → (Gk k).adj s ta → (Gk k).adj s tb → ¬ P s := by
    intro s ta tb hta htb ha hb hs
    cases hs with
    | inl hsA => exact hA s hsA ta hta ha
    | inr hsB => exact hB s hsB tb htb hb
  have hi_s0 := hind s0; have hi_s1 := hind s1; have hi_s2 := hind s2
  have hi_t0 := hind t0; have hi_t1 := hind t1; have hi_t2 := hind t2
  cases Classical.em (P t0) with
  | inr hnt0 =>
    rw [hzero t0 hnt0]
    cases Classical.em (P t1) with
    | inr hnt1 => rw [hzero t1 hnt1]; omega
    | inl ht1 =>
      cases Classical.em (P t2) with
      | inr hnt2 => rw [hzero t2 hnt2]; omega
      | inl ht2 =>
        have hns0 : ¬ P s0 := by
          rcases ht1 with h1A | h1B <;> rcases ht2 with h2A | h2B
          · exact absurd ht12 (hA t1 h1A t2 h2A)
          · exact hkill s0 t1 t2 h1A h2B hs01 hs02
          · exact hkill s0 t2 t1 h2A h1B hs02 hs01
          · exact absurd ht12 (hB t1 h1B t2 h2B)
        rw [hzero s0 hns0]; omega
  | inl ht0 =>
    cases Classical.em (P t1) with
    | inr hnt1 =>
      rw [hzero t1 hnt1]
      cases Classical.em (P t2) with
      | inr hnt2 => rw [hzero t2 hnt2]; omega
      | inl ht2 =>
        have hns1 : ¬ P s1 := by
          rcases ht0 with h0A | h0B <;> rcases ht2 with h2A | h2B
          · exact absurd ht02 (hA t0 h0A t2 h2A)
          · exact hkill s1 t0 t2 h0A h2B hs10 hs12
          · exact hkill s1 t2 t0 h2A h0B hs12 hs10
          · exact absurd ht02 (hB t0 h0B t2 h2B)
        rw [hzero s1 hns1]; omega
    | inl ht1 =>
      have hnt2 : ¬ P t2 := by
        rcases ht0 with h0A | h0B <;> rcases ht1 with h1A | h1B
        · exact absurd ht01 (hA t0 h0A t1 h1A)
        · exact fun h => h.elim (fun h2A => hA t0 h0A t2 h2A ht02)
            (fun h2B => hB t1 h1B t2 h2B ht12)
        · exact fun h => h.elim (fun h2A => hA t1 h1A t2 h2A ht12)
            (fun h2B => hB t0 h0B t2 h2B ht02)
        · exact absurd ht01 (hB t0 h0B t1 h1B)
      have hns2 : ¬ P s2 := by
        rcases ht0 with h0A | h0B <;> rcases ht1 with h1A | h1B
        · exact absurd ht01 (hA t0 h0A t1 h1A)
        · exact hkill s2 t0 t1 h0A h1B hs20 hs21
        · exact hkill s2 t1 t0 h1A h0B hs21 hs20
        · exact absurd ht01 (hB t0 h0B t1 h1B)
      rw [hzero t2 hnt2, hzero s2 hns2]; omega

theorem Gk_bipartite_le (k : Nat) {A B : List (Fin (6 * k + 1))}
    (hbip : IsBipartiteSubgraph (Gk k) A B) :
    A.length + B.length ≤ 4 * k + 1 := by
  have hA_le : A.length ≤ countPred (fun v => v ∈ A) :=
    nodup_length_le_countPred hbip.1 (fun _ hx => hx)
  have hB_le : B.length ≤ countPred (fun v => v ∈ B) :=
    nodup_length_le_countPred hbip.2.1 (fun _ hx => hx)
  have hdisj : countPred (fun v => v ∈ A ∨ v ∈ B) =
      countPred (fun v => v ∈ A) + countPred (fun v => v ∈ B) :=
    countInList_disj_union (List.finRange _) (fun v => v ∈ A) (fun v => v ∈ B) hbip.2.2.1
  have hcap : countPred (fun v => v ∈ A ∨ v ∈ B) ≤ 4 * k + 1 := by
    rw [countPred_eq_allVertsDecomp]
    unfold allVertsDecomp
    rw [countInList_cons]
    have hhub_le : (if cdec (hubV k ∈ A ∨ hubV k ∈ B) then 1 else 0) ≤ 1 := by
      cases cdec (hubV k ∈ A ∨ hubV k ∈ B) <;> decide
    have hpet := countInList_allPetalsAux_le k (fun v => v ∈ A ∨ v ∈ B) 4
      (fun j hj => petal_bipartite_cap k j hj hbip) k (Nat.le_refl k)
    omega
  omega

/-! ## 5. Main Disproof Theorems -/

/-- **Main Theorem 1 (Unbounded Infinite Family Disproof of Graffiti.pc Conjecture 174):**
    For every `k >= 2`, the connected graph `G_k` on `n = 6*k + 1 >= 2` vertices has:
    - an explicit independent neighborhood `I` of `hubV k` of size `|I| >= 3*k`,
    - every spanning tree `T` of `G_k` and every induced bipartite subgraph `(A, B)` of `G_k`
      satisfy `leafCount T + (A.length + B.length) + (k - 1) <= (6*k + 1) + I.length - 1`,
      violating `L(G) + b(G) >= n + mu(G) - 1` by at least `k - 1 -> infinity`. -/
theorem graffiti_pc_174_infinite_family_disproof (k : Nat) (hk : k ≥ 2) :
    6 * k + 1 ≥ 2 ∧
    Connected (Gk k) ∧
    IsLocalIndepWitness (Gk k) (hubV k) (spokesList k) ∧
    3 * k ≤ (spokesList k).length ∧
    ∀ (T : SpanningTree (Gk k)) (A B : List (Fin (6 * k + 1))),
      IsBipartiteSubgraph (Gk k) A B →
      leafCount T + (A.length + B.length) + (k - 1) ≤ (6 * k + 1) + (spokesList k).length - 1 := by
  refine ⟨by omega, Gk_connected k, spokesList_witness k, spokesList_length_ge k, ?_⟩
  intro T A B hbip
  have hL : leafCount T ≤ 4 * k := Gk_leafCount_le hk T
  have hb : A.length + B.length ≤ 4 * k + 1 := Gk_bipartite_le k hbip
  have hmu : 3 * k ≤ (spokesList k).length := spokesList_length_ge k
  omega

/-- **Main Theorem 2 (Direct Negation of Graffiti.pc Conjecture 174):**
    There is no universal guarantee that `L(G) + b(G) >= n + mu(G) - 1` holds for all
    finite simple connected graphs `G` of order `n >= 2`. Witnessed at `k = 2` (`n = 13`). -/
theorem graffiti_pc_174_false :
    ¬ (∀ (n : Nat) (G : SimpleGraph n), n ≥ 2 → Connected G →
        ∀ (v : Fin n) (I : List (Fin n)), IsLocalIndepWitness G v I →
          ∃ (T : SpanningTree G) (A B : List (Fin n)),
            IsBipartiteSubgraph G A B ∧
            leafCount T + (A.length + B.length) ≥ n + I.length - 1) := by
  intro hconj
  have h2 := graffiti_pc_174_infinite_family_disproof 2 (Nat.le_refl 2)
  obtain ⟨hn, hconn, hwit, hmu, hbound⟩ := h2
  obtain ⟨T, A, B, hbip, hineq⟩ := hconj (6 * 2 + 1) (Gk 2) hn hconn (hubV 2) (spokesList 2) hwit
  have hle := hbound T A B hbip
  omega

end GraffitiPC174Disproof

#print axioms GraffitiPC174Disproof.graffiti_pc_174_infinite_family_disproof
#print axioms GraffitiPC174Disproof.graffiti_pc_174_false
