/-
  Proof of Conjecture 10.3(i) (Convention (A)) of Alanazi, Kalita, Mahanta, and Saikia,
  "Inequalities and Parity Biases involving Partitions with Parts Separated by Parity",
  arXiv:2611.38934v1 (28 Nov 2026).

  Statement:
    In Convention (A), for all even n ≥ 2,
      q_{eu}^{od,(A)}(n) > 5 * q_{od}^{eu,(A)}(n).

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
  Toolchain: Pure Lean 4 v4.33.1 (zero Mathlib dependencies, standard axioms only).
-/

namespace ParitySeparatedConj103i

/-! ### Section 1: List Helpers, Sortedness, Partitions, and Cardinality by Injection -/

def SortedAsc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≤ b ∧ SortedAsc (b :: t)

def SortedDesc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≥ b ∧ SortedDesc (b :: t)

def StrictDesc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a > b ∧ StrictDesc (b :: t)

theorem sortedAsc_cons {a : Nat} {L : List Nat} (hL : SortedAsc L)
    (hhead : ∀ b ∈ L, a ≤ b) : SortedAsc (a :: L) := by
  cases L with
  | nil => trivial
  | cons b t => exact ⟨hhead b (by simp), hL⟩

theorem sortedAsc_head_le {a : Nat} {L : List Nat} (h : SortedAsc (a :: L)) :
    ∀ x ∈ L, a ≤ x := by
  induction L generalizing a with
  | nil => intro x hx; cases hx
  | cons b t ih =>
    intro x hx
    rcases h with ⟨hab, hbt⟩
    cases hx with
    | head => exact hab
    | tail _ hxt => exact Nat.le_trans hab (ih hbt x hxt)

theorem sortedDesc_head_ge {a : Nat} {L : List Nat} (h : SortedDesc (a :: L)) :
    ∀ x ∈ L, a ≥ x := by
  induction L generalizing a with
  | nil => intro x hx; cases hx
  | cons b t ih =>
    intro x hx
    rcases h with ⟨hab, hbt⟩
    cases hx with
    | head => exact hab
    | tail _ hxt => exact Nat.le_trans (ih hbt x hxt) hab

theorem strictDesc_head_gt {a : Nat} {L : List Nat} (h : StrictDesc (a :: L)) :
    ∀ x ∈ L, a > x := by
  induction L generalizing a with
  | nil => intro x hx; cases hx
  | cons b t ih =>
    intro x hx
    rcases h with ⟨hab, hbt⟩
    cases hx with
    | head => exact hab
    | tail _ hxt => exact Nat.lt_trans (ih hbt x hxt) hab

theorem sortedAsc_append {L₁ L₂ : List Nat} (h₁ : SortedAsc L₁) (h₂ : SortedAsc L₂)
    (hcross : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≤ b) : SortedAsc (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h₂
  | cons a t ih =>
    cases t with
    | nil =>
      exact sortedAsc_cons h₂ (fun b hb => hcross a (by simp) b hb)
    | cons c u =>
      rcases h₁ with ⟨hac, hcu⟩
      have hrec := ih hcu (fun x hx b hb => hcross x (List.mem_cons_of_mem a hx) b hb)
      exact ⟨hac, hrec⟩

theorem sortedDesc_append {L₁ L₂ : List Nat} (h₁ : SortedDesc L₁) (h₂ : SortedDesc L₂)
    (hcross : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≥ b) : SortedDesc (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => trivial
      | cons b u => exact ⟨hcross a (by simp) b (by simp), h₂⟩
    | cons c u =>
      rcases h₁ with ⟨hac, hcu⟩
      exact ⟨hac, ih hcu (fun x hx b hb => hcross x (List.mem_cons_of_mem a hx) b hb)⟩

theorem strictDesc_append {L₁ L₂ : List Nat} (h₁ : StrictDesc L₁) (h₂ : StrictDesc L₂)
    (hcross : ∀ a ∈ L₁, ∀ b ∈ L₂, a > b) : StrictDesc (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => trivial
      | cons b u => exact ⟨hcross a (by simp) b (by simp), h₂⟩
    | cons c u =>
      rcases h₁ with ⟨hac, hcu⟩
      exact ⟨hac, ih hcu (fun x hx b hb => hcross x (List.mem_cons_of_mem a hx) b hb)⟩

theorem sortedAsc_replicate (k v : Nat) : SortedAsc (List.replicate k v) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => trivial
    | succ k' => exact ⟨Nat.le_refl v, ih⟩

theorem sortedAsc_reverse_of_sortedDesc {L : List Nat} (h : SortedDesc L) :
    SortedAsc L.reverse := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    rw [List.reverse_cons]
    have ht : SortedDesc t := by
      cases t with
      | nil => trivial
      | cons b u => exact h.2
    refine sortedAsc_append (ih ht) trivial ?_
    intro x hx b hb
    rw [List.mem_singleton] at hb
    subst hb
    rw [List.mem_reverse] at hx
    exact sortedDesc_head_ge h x hx

theorem sortedDesc_reverse_of_sortedAsc {L : List Nat} (h : SortedAsc L) :
    SortedDesc L.reverse := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    rw [List.reverse_cons]
    have ht : SortedAsc t := by
      cases t with
      | nil => trivial
      | cons b u => exact h.2
    refine sortedDesc_append (ih ht) trivial ?_
    intro x hx b hb
    rw [List.mem_singleton] at hb
    subst hb
    rw [List.mem_reverse] at hx
    exact sortedAsc_head_le h x hx

theorem strictDesc_to_sortedDesc {L : List Nat} (h : StrictDesc L) : SortedDesc L := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b u => exact ⟨Nat.le_of_lt h.1, ih h.2⟩

theorem sortedDesc_filter {L : List Nat} (p : Nat → Bool) (h : SortedDesc L) :
    SortedDesc (L.filter p) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    have ht : SortedDesc t := by
      cases t with
      | nil => trivial
      | cons b u => exact h.2
    simp only [List.filter_cons]
    split
    · have hrec := ih ht
      cases hft : t.filter p with
      | nil => trivial
      | cons b u =>
        rw [hft] at hrec
        have hb : b ∈ t := (List.mem_filter.mp (by rw [hft]; simp)).1
        exact ⟨sortedDesc_head_ge h b hb, hrec⟩
    · exact ih ht

theorem strictDesc_filter {L : List Nat} (p : Nat → Bool) (h : StrictDesc L) :
    StrictDesc (L.filter p) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    have ht : StrictDesc t := by
      cases t with
      | nil => trivial
      | cons b u => exact h.2
    simp only [List.filter_cons]
    split
    · have hrec := ih ht
      cases hft : t.filter p with
      | nil => trivial
      | cons b u =>
        rw [hft] at hrec
        have hb : b ∈ t := (List.mem_filter.mp (by rw [hft]; simp)).1
        exact ⟨strictDesc_head_gt h b hb, hrec⟩
    · exact ih ht

theorem sortedDesc_take : ∀ {L : List Nat} (k : Nat), SortedDesc L → SortedDesc (L.take k)
  | [], _, _ => by simp [SortedDesc]
  | _ :: _, 0, _ => by simp [SortedDesc]
  | [a], _ + 1, _ => by simp [SortedDesc]
  | a :: b :: t, k + 1, h => by
    cases k with
    | zero => trivial
    | succ k' => exact ⟨h.1, sortedDesc_take (k' + 1) h.2⟩

theorem sortedDesc_drop : ∀ {L : List Nat} (k : Nat), SortedDesc L → SortedDesc (L.drop k)
  | [], _, _ => by simp [SortedDesc]
  | L, 0, h => h
  | _ :: t, k + 1, h => by
    have ht : SortedDesc t := by
      cases t with
      | nil => trivial
      | cons _ _ => exact h.2
    exact sortedDesc_drop k ht

theorem strictDesc_take : ∀ {L : List Nat} (k : Nat), StrictDesc L → StrictDesc (L.take k)
  | [], _, _ => by simp [StrictDesc]
  | _ :: _, 0, _ => by simp [StrictDesc]
  | [a], _ + 1, _ => by simp [StrictDesc]
  | a :: b :: t, k + 1, h => by
    cases k with
    | zero => trivial
    | succ k' => exact ⟨h.1, strictDesc_take (k' + 1) h.2⟩

theorem strictDesc_drop : ∀ {L : List Nat} (k : Nat), StrictDesc L → StrictDesc (L.drop k)
  | [], _, _ => by simp [StrictDesc]
  | L, 0, h => h
  | _ :: t, k + 1, h => by
    have ht : StrictDesc t := by
      cases t with
      | nil => trivial
      | cons _ _ => exact h.2
    exact strictDesc_drop k ht

theorem le_sum_of_mem {x : Nat} {L : List Nat} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.sum_cons]
    cases hx with
    | head => omega
    | tail _ hxt => have := ih hxt; omega

theorem nodup_map_of_inj_on {α β : Type} {xs : List α} {f : α → β}
    (hnd : xs.Nodup)
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x₁ h₁ x₂ h₂ => hinj x₁ (List.mem_cons_of_mem a h₁) x₂ (List.mem_cons_of_mem a h₂))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have hax : x = a := hinj x (List.mem_cons_of_mem a hx) a (by simp) hfx
    exact hnd.1 (hax ▸ hx)

/-! #### Cardinality of Lists via Injections -/

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro ys hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (by simp)
    have hsub' : ∀ x ∈ t, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    have herase : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    simp only [List.length_cons]
    omega

theorem length_le_of_inj_on_nodup {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β)
    (hnd : xs.Nodup)
    (hmap : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) :
    xs.length ≤ ys.length := by
  have hnd_map : (xs.map f).Nodup := nodup_map_of_inj_on hnd hinj
  have hsub : ∀ y ∈ xs.map f, y ∈ ys := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hmap x hx
  have hle := length_le_of_subset_nodup hnd_map hsub
  simpa using hle

theorem length_add_one_le_of_inj_on_nodup {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β) (y₀ : β)
    (hnd : xs.Nodup)
    (hmap : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂)
    (hy₀ : y₀ ∈ ys)
    (havoid : ∀ x ∈ xs, f x ≠ y₀) :
    xs.length + 1 ≤ ys.length := by
  have hnd_map : (y₀ :: xs.map f).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj_on hnd hinj⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    exact havoid x hx hfx
  have hsub : ∀ y ∈ y₀ :: xs.map f, y ∈ ys := by
    intro y hy
    cases hy with
    | head => exact hy₀
    | tail _ hmem =>
      rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
      exact hmap x hx
  have hle := length_le_of_subset_nodup hnd_map hsub
  simpa using hle

/-! #### Partitions of n and Complete Enumeration -/

def IsPartition (n : Nat) (L : List Nat) : Prop :=
  SortedDesc L ∧ (∀ x ∈ L, x ≥ 1) ∧ L.sum = n

def partsAux : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | n + 1, m + 1 =>
    let withM :=
      if m + 1 ≤ n + 1 then
        (partsAux (n + 1 - (m + 1)) (m + 1)).map (fun L => (m + 1) :: L)
      else []
    let withoutM := partsAux (n + 1) m
    withM ++ withoutM
termination_by n m => (n, m)

def allPartitions (n : Nat) : List (List Nat) := partsAux n n

theorem mem_partsAux : ∀ (n m : Nat) (L : List Nat),
    L ∈ partsAux n m ↔ IsPartition n L ∧ (∀ x ∈ L, x ≤ m) := by
  intro n m
  induction n, m using partsAux.induct with
  | case1 m =>
    intro L
    simp only [partsAux, List.mem_singleton, IsPartition]
    constructor
    · rintro rfl; exact ⟨⟨trivial, by simp, rfl⟩, by simp⟩
    · rintro ⟨⟨_, hge, hsum⟩, _⟩
      cases L with
      | nil => rfl
      | cons a t =>
        have ha : a ≥ 1 := hge a (by simp)
        simp only [List.sum_cons] at hsum
        omega
  | case2 n =>
    intro L
    simp only [partsAux, List.not_mem_nil, false_iff, IsPartition]
    rintro ⟨⟨_, hge, hsum⟩, hle⟩
    cases L with
    | nil => simp at hsum
    | cons a t =>
      have ha1 := hge a (by simp)
      have ha0 := hle a (by simp)
      omega
  | case3 n m ih1 ih2 =>
    intro L
    simp only [partsAux, List.mem_append]
    constructor
    · intro h
      rcases h with h1 | h2
      · split at h1
        · rename_i hmn
          rcases List.mem_map.mp h1 with ⟨L', hL', rfl⟩
          rcases (ih1 hmn L').mp hL' with ⟨⟨hsd, hge, hsum⟩, hle⟩
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · cases L' with
            | nil => trivial
            | cons b u => exact ⟨hle b (by simp), hsd⟩
          · intro x hx
            cases hx with
            | head => omega
            | tail _ hxt => exact hge x hxt
          · simp only [List.sum_cons]; omega
          · intro x hx
            cases hx with
            | head => exact Nat.le_refl _
            | tail _ hxt => exact hle x hxt
        · cases h1
      · rcases (ih2 L).mp h2 with ⟨hpart, hle⟩
        exact ⟨hpart, fun x hx => Nat.le_trans (hle x hx) (Nat.le_succ m)⟩
    · rintro ⟨⟨hsd, hge, hsum⟩, hle⟩
      cases L with
      | nil => simp at hsum
      | cons a t =>
        have ha_le : a ≤ m + 1 := hle a (by simp)
        by_cases ham : a = m + 1
        · left
          subst ham
          have hmn : m + 1 ≤ n + 1 := by simp only [List.sum_cons] at hsum; omega
          simp only [hmn, ↓reduceIte, List.mem_map]
          refine ⟨t, (ih1 hmn t).mpr ?_, rfl⟩
          have ht_sd : SortedDesc t := by
            cases t with
            | nil => trivial
            | cons b u => exact hsd.2
          refine ⟨⟨ht_sd, fun x hx => hge x (List.mem_cons_of_mem _ hx), ?_⟩, ?_⟩
          · simp only [List.sum_cons] at hsum; omega
          · intro x hx; exact sortedDesc_head_ge hsd x hx
        · right
          refine (ih2 (a :: t)).mpr ⟨⟨hsd, hge, hsum⟩, ?_⟩
          intro x hx
          have hxa : x ≤ a := by
            cases hx with
            | head => exact Nat.le_refl _
            | tail _ hxt => exact sortedDesc_head_ge hsd x hxt
          omega

theorem mem_allPartitions {n : Nat} {L : List Nat} :
    L ∈ allPartitions n ↔ IsPartition n L := by
  unfold allPartitions
  rw [mem_partsAux]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    intro x hx
    have hle : x ≤ L.sum := le_sum_of_mem hx
    have hsum := h.2.2
    omega

theorem nodup_partsAux : ∀ (n m : Nat), (partsAux n m).Nodup := by
  intro n m
  induction n, m using partsAux.induct with
  | case1 m => simp [partsAux]
  | case2 n => simp [partsAux]
  | case3 n m ih1 ih2 =>
    simp only [partsAux]
    rw [List.nodup_append]
    refine ⟨?_, ih2, ?_⟩
    · split
      · rename_i hmn
        exact nodup_map_of_inj_on (ih1 hmn) (fun _ _ _ _ h => (List.cons.inj h).2)
      · simp
    · intro L₁ hL₁ L₂ hL₂ hEq
      subst hEq
      split at hL₁
      · rename_i hmn
        rcases List.mem_map.mp hL₁ with ⟨t, _, rfl⟩
        have hle := ((mem_partsAux (n + 1) m ((m + 1) :: t)).mp hL₂).2 (m + 1) (by simp)
        omega
      · cases hL₁

theorem nodup_allPartitions (n : Nat) : (allPartitions n).Nodup :=
  nodup_partsAux n n

/-! ### Section 2: Verbatim Definitions from arXiv:2611.38934 (Convention (A)) -/

def isStrictDescBool : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a > b) && isStrictDescBool (b :: t)

theorem isStrictDescBool_iff : ∀ L : List Nat, isStrictDescBool L = true ↔ StrictDesc L := by
  intro L
  induction L with
  | nil => simp [isStrictDescBool, StrictDesc]
  | cons a t ih =>
    cases t with
    | nil => simp [isStrictDescBool, StrictDesc]
    | cons b u =>
      simp only [isStrictDescBool, StrictDesc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

def isQEuOdA (L : List Nat) : Bool :=
  L.all (fun x => decide (x ≥ 2)) &&
  isStrictDescBool (L.filter (fun x => x % 2 == 1)) &&
  (L.filter (fun x => x % 2 == 1)).all (fun o =>
    (L.filter (fun x => x % 2 == 0)).all (fun e => decide (o > e)))

def isQOdEuA (L : List Nat) : Bool :=
  L.all (fun x => decide (x ≥ 2)) &&
  !(L.filter (fun x => x % 2 == 1)).isEmpty &&
  isStrictDescBool (L.filter (fun x => x % 2 == 1)) &&
  (L.filter (fun x => x % 2 == 0)).all (fun e =>
    (L.filter (fun x => x % 2 == 1)).all (fun o => decide (e > o)))

def q_eu_od_A (n : Nat) : Nat := ((allPartitions n).filter isQEuOdA).length
def q_od_eu_A (n : Nat) : Nat := ((allPartitions n).filter isQOdEuA).length
def p (n : Nat) : Nat := (allPartitions n).length

/-! ### Section 3: The Staircase Injection ψ and Pure-Even Embedding
    Proves: q_eu_od_A (2 * m) ≥ q_od_eu_A (2 * m) + p m  for all m. -/

def staircase : Nat → List Nat
  | 0 => []
  | k + 1 => (2 * k + 1) :: staircase k

theorem staircase_length (t : Nat) : (staircase t).length = t := by
  induction t with
  | zero => rfl
  | succ k ih => simp [staircase, ih]

theorem staircase_odd : ∀ {t x : Nat}, x ∈ staircase t → x % 2 = 1 := by
  intro t
  induction t with
  | zero => intro x hx; cases hx
  | succ k ih =>
    intro x hx
    cases hx with
    | head => omega
    | tail _ hxt => exact ih hxt

theorem staircase_ge_one : ∀ {t x : Nat}, x ∈ staircase t → x ≥ 1 := by
  intro t
  induction t with
  | zero => intro x hx; cases hx
  | succ k ih =>
    intro x hx
    cases hx with
    | head => omega
    | tail _ hxt => exact ih hxt

theorem zipAdd_length (A B : List Nat) : (List.zipWith (· + ·) A B).length = min A.length B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    cases B with
    | nil => simp
    | cons b u => simp [ih]

theorem zipSub_length (A B : List Nat) : (List.zipWith (· - ·) A B).length = min A.length B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    cases B with
    | nil => simp
    | cons b u => simp [ih]

theorem zipSub_zipAdd_cancel : ∀ {A S : List Nat}, A.length = S.length →
    List.zipWith (· - ·) (List.zipWith (· + ·) A S) S = A := by
  intro A
  induction A with
  | nil => intro S hS; cases S <;> simp at hS ⊢
  | cons a t ih =>
    intro S hS
    cases S with
    | nil => simp at hS
    | cons s u =>
      simp only [List.zipWith_cons_cons, Nat.add_sub_cancel, List.cons.injEq, true_and]
      exact ih (by simp at hS; exact hS)

theorem zipAdd_zipSub_cancel : ∀ {A S : List Nat}, A.length = S.length →
    (∀ i (hi : i < A.length) (hs : i < S.length), S[i] ≤ A[i]) →
    List.zipWith (· + ·) (List.zipWith (· - ·) A S) S = A := by
  intro A
  induction A with
  | nil => intro S hS _; cases S <;> simp at hS ⊢
  | cons a t ih =>
    intro S hS hge
    cases S with
    | nil => simp at hS
    | cons s u =>
      have h0 : s ≤ a := hge 0 (by simp) (by simp)
      simp only [List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨by omega, ih (by simp at hS; exact hS) ?_⟩
      intro i hi hu
      exact hge (i + 1) (by simp; omega) (by simp; omega)

theorem sum_zipAdd : ∀ {A S : List Nat}, A.length = S.length →
    (List.zipWith (· + ·) A S).sum = A.sum + S.sum := by
  intro A
  induction A with
  | nil => intro S hS; cases S <;> simp at hS ⊢
  | cons a t ih =>
    intro S hS
    cases S with
    | nil => simp at hS
    | cons s u =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have := ih (by simp at hS; exact hS)
      omega

theorem sum_zipSub : ∀ {A S : List Nat}, A.length = S.length →
    (∀ i (hi : i < A.length) (hs : i < S.length), S[i] ≤ A[i]) →
    (List.zipWith (· - ·) A S).sum + S.sum = A.sum := by
  intro A
  induction A with
  | nil => intro S hS _; cases S <;> simp at hS ⊢
  | cons a t ih =>
    intro S hS hge
    cases S with
    | nil => simp at hS
    | cons s u =>
      have h0 : s ≤ a := hge 0 (by simp) (by simp)
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have hrec := ih (by simp at hS; exact hS) (fun i hi hu => hge (i + 1) (by simp; omega) (by simp; omega))
      omega

theorem strictDesc_odd_ge_staircase : ∀ {O : List Nat},
    StrictDesc O → (∀ x ∈ O, x % 2 = 1 ∧ x ≥ 3) →
    ∀ i (hi : i < O.length) (hs : i < (staircase O.length).length),
      (staircase O.length)[i] + 2 ≤ O[i] := by
  intro O
  induction O with
  | nil => intro _ _ i hi; simp at hi
  | cons a t ih =>
    intro hsd hodd i hi hs
    have ha := hodd a (by simp)
    cases t with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp [staircase]
      omega
    | cons b u =>
      have hRec : ∀ j (hj : j < (b :: u).length) (hsj : j < (staircase (b :: u).length).length),
          (staircase (b :: u).length)[j] + 2 ≤ (b :: u)[j] :=
        ih hsd.2 (fun x hx => hodd x (List.mem_cons_of_mem a hx))
      cases i with
      | zero =>
        have hb := hRec 0 (by simp) (by simp [staircase_length])
        have hbmod := (hodd b (by simp)).1
        have hab : a > b := hsd.1
        simp [staircase] at hb ⊢
        omega
      | succ j =>
        exact hRec j (by simp at hi; omega) (by simp [staircase_length] at hs ⊢; omega)

theorem sortedDesc_zipAdd_staircase : ∀ {E : List Nat},
    SortedDesc E → StrictDesc (List.zipWith (· + ·) E (staircase E.length)) := by
  intro E
  induction E with
  | nil => intro _; trivial
  | cons a t ih =>
    intro hsd
    cases t with
    | nil => trivial
    | cons b u =>
      simp only [List.length_cons, staircase, List.zipWith_cons_cons]
      refine ⟨?_, ih hsd.2⟩
      have hab : a ≥ b := hsd.1
      omega

theorem sortedDesc_zipSub_staircase : ∀ {O : List Nat},
    StrictDesc O → (∀ x ∈ O, x % 2 = 1 ∧ x ≥ 3) →
    SortedDesc (List.zipWith (· - ·) O (staircase O.length)) := by
  intro O
  induction O with
  | nil => intro _ _; trivial
  | cons a t ih =>
    intro hsd hodd
    cases t with
    | nil => trivial
    | cons b u =>
      have ha := (hodd a (by simp)).1
      have hb := (hodd b (by simp)).1
      have hab : a > b := hsd.1
      have hge := strictDesc_odd_ge_staircase hsd hodd
      have h0 := hge 0 (by simp) (by simp [staircase_length])
      have h1 := hge 1 (by simp) (by simp [staircase_length])
      simp only [List.length_cons, staircase, List.zipWith_cons_cons] at h0 h1 ⊢
      refine ⟨by omega, ih hsd.2 (fun x hx => hodd x (List.mem_cons_of_mem a hx))⟩

theorem mem_zipWith_add {A B : List Nat} {x : Nat} (hx : x ∈ List.zipWith (· + ·) A B) :
    ∃ a b, a ∈ A ∧ b ∈ B ∧ x = a + b := by
  induction A generalizing B with
  | nil => simp at hx
  | cons a t ih =>
    cases B with
    | nil => simp at hx
    | cons b u =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨a, b, by simp, by simp, rfl⟩
      · rcases ih hmem with ⟨a', b', ha', hb', rfl⟩
        exact ⟨a', b', List.mem_cons_of_mem a ha', List.mem_cons_of_mem b hb', rfl⟩

theorem mem_zipWith_sub {A B : List Nat} {x : Nat} (hx : x ∈ List.zipWith (· - ·) A B) :
    ∃ a b, a ∈ A ∧ b ∈ B ∧ x = a - b := by
  induction A generalizing B with
  | nil => simp at hx
  | cons a t ih =>
    cases B with
    | nil => simp at hx
    | cons b u =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨a, b, by simp, by simp, rfl⟩
      · rcases ih hmem with ⟨a', b', ha', hb', rfl⟩
        exact ⟨a', b', List.mem_cons_of_mem a ha', List.mem_cons_of_mem b hb', rfl⟩

def psi (L : List Nat) : List Nat :=
  let E := L.filter (fun x => x % 2 == 0)
  let O := L.filter (fun x => x % 2 == 1)
  let t := min E.length O.length
  let S := staircase t
  let O' := List.zipWith (· + ·) (E.take t) S ++ O.take (O.length - t)
  let E' := E.drop t ++ List.zipWith (· - ·) (O.drop (O.length - t)) S
  O' ++ E'

def psiInv (L' : List Nat) : List Nat :=
  let O' := L'.filter (fun x => x % 2 == 1)
  let E' := L'.filter (fun x => x % 2 == 0)
  let t := min E'.length O'.length
  let S := staircase t
  let E := List.zipWith (· - ·) (O'.take t) S ++ E'.take (E'.length - t)
  let O := O'.drop t ++ List.zipWith (· + ·) (E'.drop (E'.length - t)) S
  E ++ O

theorem filter_append_disjoint {p : Nat → Bool} {A B : List Nat}
    (hA : ∀ x ∈ A, p x = true) (hB : ∀ x ∈ B, p x = false) :
    (A ++ B).filter p = A := by
  rw [List.filter_append]
  have h1 : A.filter p = A := List.filter_eq_self.mpr hA
  have h2 : B.filter p = [] := List.filter_eq_nil_iff.mpr (fun x hx => by simp [hB x hx])
  rw [h1, h2, List.append_nil]

theorem filter_append_disjoint_right {p : Nat → Bool} {A B : List Nat}
    (hA : ∀ x ∈ A, p x = false) (hB : ∀ x ∈ B, p x = true) :
    (A ++ B).filter p = B := by
  rw [List.filter_append]
  have h1 : A.filter p = [] := List.filter_eq_nil_iff.mpr (fun x hx => by simp [hA x hx])
  have h2 : B.filter p = B := List.filter_eq_self.mpr hB
  rw [h1, h2, List.nil_append]

theorem sortedDesc_split_even_odd {L : List Nat} (hsd : SortedDesc L)
    (hsep : ∀ e ∈ L, e % 2 = 0 → ∀ o ∈ L, o % 2 = 1 → e > o) :
    L = L.filter (fun x => x % 2 == 0) ++ L.filter (fun x => x % 2 == 1) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ht : SortedDesc t := by
      cases t with
      | nil => trivial
      | cons _ _ => exact hsd.2
    have hsep_t : ∀ e ∈ t, e % 2 = 0 → ∀ o ∈ t, o % 2 = 1 → e > o :=
      fun e he h1 o ho h2 => hsep e (List.mem_cons_of_mem a he) h1 o (List.mem_cons_of_mem a ho) h2
    by_cases ha : a % 2 = 0
    · have ha1 : (a % 2 == 0) = true := by simp [ha]
      have ha2 : (a % 2 == 1) = false := by simp [ha]
      simp only [List.filter_cons, ha1, ha2]
      exact congrArg (a :: ·) (ih ht hsep_t)
    · have ha_odd : a % 2 = 1 := by omega
      have hno_even : ∀ x ∈ t, x % 2 ≠ 0 := by
        intro x hx hx0
        have hgt := hsep x (List.mem_cons_of_mem a hx) hx0 a (by simp) ha_odd
        have hle := sortedDesc_head_ge hsd x hx
        omega
      have ht_even : t.filter (fun x => x % 2 == 0) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [hno_even x hx])
      have ht_odd : t.filter (fun x => x % 2 == 1) = t :=
        List.filter_eq_self.mpr (fun x hx => by have := hno_even x hx; simp; omega)
      have ha1 : (a % 2 == 0) = false := by simp [ha_odd]
      have ha2 : (a % 2 == 1) = true := by simp [ha_odd]
      simp [ha1, ha2, ht_even, ht_odd]

theorem sortedDesc_getElem_ge : ∀ {M : List Nat}, SortedDesc M →
    ∀ p q (hp : p < M.length) (hq : q < M.length), p ≤ q → M[p] ≥ M[q] := by
  intro M
  induction M with
  | nil => intro _ p _ hp; simp at hp
  | cons x u ih =>
    intro hM p q hp hq hpq
    cases p with
    | zero =>
      cases q with
      | zero => exact Nat.le_refl _
      | succ q' => exact sortedDesc_head_ge hM (u[q']'(by simp at hq; omega)) (List.getElem_mem _)
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        have hu : SortedDesc u := by cases u with | nil => trivial | cons _ _ => exact hM.2
        exact ih hu p' q' (by simp at hp; omega) (by simp at hq; omega) (by omega)

theorem strictDesc_getElem_gt : ∀ {M : List Nat}, StrictDesc M →
    ∀ p q (hp : p < M.length) (hq : q < M.length), p < q → M[p] > M[q] := by
  intro M
  induction M with
  | nil => intro _ p _ hp; simp at hp
  | cons x u ih =>
    intro hM p q hp hq hpq
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' => exact strictDesc_head_gt hM (u[q']'(by simp at hq; omega)) (List.getElem_mem _)
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        have hu : StrictDesc u := by cases u with | nil => trivial | cons _ _ => exact hM.2
        exact ih hu p' q' (by simp at hp; omega) (by simp at hq; omega) (by omega)

theorem psi_spec {n : Nat} {L : List Nat}
    (hpart : IsPartition n L) (hq : isQOdEuA L = true) :
    IsPartition n (psi L) ∧ isQEuOdA (psi L) = true ∧
    !((psi L).filter (fun x => x % 2 == 1)).isEmpty = true ∧
    psiInv (psi L) = L := by
  simp only [isQOdEuA, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, isStrictDescBool_iff] at hq
  rcases hq with ⟨⟨⟨hge2, hO_ne⟩, hO_sd⟩, hsep⟩
  let E := L.filter (fun x => x % 2 == 0)
  let O := L.filter (fun x => x % 2 == 1)
  let t := min E.length O.length
  let S := staircase t
  let O1 := List.zipWith (· + ·) (E.take t) S
  let O2 := O.take (O.length - t)
  let O' := O1 ++ O2
  let E1 := E.drop t
  let E2 := List.zipWith (· - ·) (O.drop (O.length - t)) S
  let E' := E1 ++ E2
  have hE_even : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hO_odd : ∀ x ∈ O, x % 2 = 1 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hO_ge3 : ∀ x ∈ O, x % 2 = 1 ∧ x ≥ 3 := by
    intro x hx
    have h1 := hO_odd x hx
    have h2 := hge2 x (List.mem_filter.mp hx).1
    exact ⟨h1, by omega⟩
  have hE_ge2 : ∀ x ∈ E, x ≥ 2 := fun x hx => hge2 x (List.mem_filter.mp hx).1
  have hEO_sep : ∀ e ∈ E, ∀ o ∈ O, e > o := fun e he o ho => hsep e he o ho
  have hL_split : L = E ++ O := by
    apply sortedDesc_split_even_odd hpart.1
    intro e he h1 o ho h2
    exact hEO_sep e (List.mem_filter.mpr ⟨he, by simp [h1]⟩) o (List.mem_filter.mpr ⟨ho, by simp [h2]⟩)
  have hEt_len : (E.take t).length = t := by rw [List.length_take]; omega
  have hOd_len : (O.drop (O.length - t)).length = t := by rw [List.length_drop]; omega
  have hS_len : S.length = t := staircase_length t
  have hO1_len : O1.length = t := by rw [zipAdd_length, hEt_len, hS_len]; omega
  have hE2_len : E2.length = t := by rw [zipSub_length, hOd_len, hS_len]; omega
  have hO'_len : O'.length = O.length := by
    simp only [O', List.length_append, hO1_len, O2, List.length_take]; omega
  have hE'_len : E'.length = E.length := by
    simp only [E', List.length_append, E1, List.length_drop, hE2_len]; omega
  have hOd_sd : StrictDesc (O.drop (O.length - t)) := strictDesc_drop _ hO_sd
  have hOd_odd : ∀ x ∈ O.drop (O.length - t), x % 2 = 1 ∧ x ≥ 3 :=
    fun x hx => hO_ge3 x (List.mem_of_mem_drop hx)
  have hOd_ge_S : ∀ i (hi : i < (O.drop (O.length - t)).length) (hs : i < S.length),
      S[i] + 2 ≤ (O.drop (O.length - t))[i] := by
    intro i hi hs
    have hst := strictDesc_odd_ge_staircase hOd_sd hOd_odd i hi (by rw [staircase_length]; exact hi)
    simp only [hOd_len] at hst
    exact hst
  have hO'_odd : ∀ x ∈ O', x % 2 = 1 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases mem_zipWith_add h1 with ⟨a, b, ha, hb, rfl⟩
      have ha0 := hE_even a (List.mem_of_mem_take ha)
      have hb1 := staircase_odd hb
      omega
    · exact hO_odd x (List.mem_of_mem_take h2)
  have hE'_even : ∀ x ∈ E', x % 2 = 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hE_even x (List.mem_of_mem_drop h1)
    · rcases mem_zipWith_sub h2 with ⟨a, b, ha, hb, rfl⟩
      have ha1 := (hOd_odd a ha).1
      have hb1 := staircase_odd hb
      omega
  have hO'_ge3 : ∀ x ∈ O', x ≥ 3 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases mem_zipWith_add h1 with ⟨a, b, ha, hb, rfl⟩
      have ha2 := hE_ge2 a (List.mem_of_mem_take ha)
      have hb1 := staircase_ge_one hb
      omega
    · exact (hO_ge3 x (List.mem_of_mem_take h2)).2
  have hE'_ge2 : ∀ x ∈ E', x ≥ 2 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hE_ge2 x (List.mem_of_mem_drop h1)
    · rcases List.mem_iff_getElem.mp h2 with ⟨i, hi, rfl⟩
      have hi1 : i < (O.drop (O.length - t)).length := by rw [hE2_len] at hi; omega
      have hi2 : i < S.length := by rw [hE2_len] at hi; omega
      have hge := hOd_ge_S i hi1 hi2
      simp only [E2, List.getElem_zipWith]
      omega
  have hO1_sd : StrictDesc O1 := by
    have hEt_sd : SortedDesc (E.take t) := sortedDesc_take t (sortedDesc_filter _ hpart.1)
    have hst := sortedDesc_zipAdd_staircase hEt_sd
    rwa [hEt_len] at hst
  have hO'_sd : StrictDesc O' := by
    refine strictDesc_append hO1_sd (strictDesc_take _ hO_sd) ?_
    intro a ha b hb
    rcases mem_zipWith_add ha with ⟨e, s, he, hs, rfl⟩
    have heo := hEO_sep e (List.mem_of_mem_take he) b (List.mem_of_mem_take hb)
    have hs1 := staircase_ge_one hs
    omega
  have hE2_sd : SortedDesc E2 := by
    have hst := sortedDesc_zipSub_staircase hOd_sd hOd_odd
    rwa [hOd_len] at hst
  have hE'_sd : SortedDesc E' := by
    refine sortedDesc_append (sortedDesc_drop t (sortedDesc_filter _ hpart.1)) hE2_sd ?_
    intro a ha b hb
    rcases mem_zipWith_sub hb with ⟨o, s, ho, hs, rfl⟩
    have heo := hEO_sep a (List.mem_of_mem_drop ha) o (List.mem_of_mem_drop ho)
    omega
  have hO'E'_sep : ∀ o ∈ O', ∀ e ∈ E', o > e := by
    intro o ho e he
    rcases List.mem_append.mp ho with ho1 | ho_take
    · rcases mem_zipWith_add ho1 with ⟨e1, s1, he1, hs1, rfl⟩
      have hs1_pos := staircase_ge_one hs1
      rcases List.mem_append.mp he with he_drop | he_sub
      · have hE_sd : SortedDesc E := sortedDesc_filter _ hpart.1
        rcases List.mem_iff_getElem.mp he1 with ⟨i, hi, rfl⟩
        rcases List.mem_iff_getElem.mp he_drop with ⟨j, hj, rfl⟩
        have hiE : i < E.length := by rw [List.length_take] at hi; omega
        have hjE : t + j < E.length := by rw [List.length_drop] at hj; omega
        have hge := sortedDesc_getElem_ge hE_sd i (t + j) hiE hjE (by rw [List.length_take] at hi; omega)
        simp only [E1, List.getElem_take, List.getElem_drop]
        omega
      · rcases mem_zipWith_sub he_sub with ⟨o2, s2, ho2, _, rfl⟩
        have heo := hEO_sep e1 (List.mem_of_mem_take he1) o2 (List.mem_of_mem_drop ho2)
        omega
    · have ht_eq : E.length ≤ O.length := by
        by_cases hle : E.length ≤ O.length
        · exact hle
        · have h0 : O.length - t = 0 := by omega
          simp only [O2, h0, List.take_zero] at ho_take
          cases ho_take
      have hE1_nil : E1 = [] := List.drop_eq_nil_of_le (by omega)
      rcases List.mem_append.mp he with he_drop | he_sub
      · rw [hE1_nil] at he_drop; cases he_drop
      · rcases mem_zipWith_sub he_sub with ⟨o2, s2, ho2, _, rfl⟩
        rcases List.mem_iff_getElem.mp ho_take with ⟨i, hi, rfl⟩
        rcases List.mem_iff_getElem.mp ho2 with ⟨j, hj, rfl⟩
        have hiO : i < O.length := by rw [List.length_take] at hi; omega
        have hjO : O.length - t + j < O.length := by rw [List.length_drop] at hj; omega
        have hlt_idx : i < O.length - t + j := by rw [List.length_take] at hi; omega
        have hgt := strictDesc_getElem_gt hO_sd i (O.length - t + j) hiO hjO hlt_idx
        simp only [O2, List.getElem_take, List.getElem_drop]
        change O[i] > O[O.length - t + j] at hgt
        omega
  have hpsi_eq : psi L = O' ++ E' := rfl
  have hfilt_odd : (psi L).filter (fun x => x % 2 == 1) = O' := by
    rw [hpsi_eq]
    exact filter_append_disjoint
      (fun x hx => by simp [hO'_odd x hx])
      (fun x hx => by simp [hE'_even x hx])
  have hfilt_even : (psi L).filter (fun x => x % 2 == 0) = E' := by
    rw [hpsi_eq]
    exact filter_append_disjoint_right
      (fun x hx => by simp [hO'_odd x hx])
      (fun x hx => by simp [hE'_even x hx])
  have hsum : (psi L).sum = n := by
    have hO1_sum : O1.sum = (E.take t).sum + S.sum := sum_zipAdd (by omega)
    have hE2_sum : E2.sum + S.sum = (O.drop (O.length - t)).sum := by
      apply sum_zipSub (by omega)
      intro i hi hs
      have := hOd_ge_S i hi hs
      omega
    have hE_sum : (E.take t).sum + E1.sum = E.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hO_sum : O2.sum + (O.drop (O.length - t)).sum = O.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hL_sum : E.sum + O.sum = n := by
      rw [← List.sum_append, ← hL_split, hpart.2.2]
    rw [hpsi_eq, List.sum_append, List.sum_append, List.sum_append]
    omega
  have hpsi_ge2 : ∀ x ∈ psi L, x ≥ 2 := by
    intro x hx
    rw [hpsi_eq] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · have := hO'_ge3 x h1; omega
    · exact hE'_ge2 x h2
  have hpart' : IsPartition n (psi L) := by
    refine ⟨?_, fun x hx => by have := hpsi_ge2 x hx; omega, hsum⟩
    rw [hpsi_eq]
    exact sortedDesc_append (strictDesc_to_sortedDesc hO'_sd) hE'_sd
      (fun o ho e he => Nat.le_of_lt (hO'E'_sep o ho e he))
  have hq' : isQEuOdA (psi L) = true := by
    simp only [isQEuOdA, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      isStrictDescBool_iff, hfilt_odd, hfilt_even]
    exact ⟨⟨hpsi_ge2, hO'_sd⟩, hO'E'_sep⟩
  have hO'_ne : !((psi L).filter (fun x => x % 2 == 1)).isEmpty = true := by
    rw [hfilt_odd]
    have hO_pos : 0 < O.length := by
      cases hO : L.filter (fun x => x % 2 == 1) with
      | nil => rw [hO] at hO_ne; cases hO_ne
      | cons _ _ => simp [O, hO]
    cases hO' : O' with
    | nil => rw [hO'] at hO'_len; simp at hO'_len; omega
    | cons _ _ => rfl
  have hinv : psiInv (psi L) = L := by
    unfold psiInv
    rw [hfilt_odd, hfilt_even]
    have ht' : min E'.length O'.length = t := by rw [hE'_len, hO'_len]
    simp only [ht']
    have hO'_take : O'.take t = O1 := by
      rw [← hO1_len]; exact List.take_left
    have hO'_drop : O'.drop t = O2 := by
      rw [← hO1_len]; exact List.drop_left
    have hE1_len : E1.length = E'.length - t := by
      simp only [E1, List.length_drop, hE'_len]
    have hE'_take : E'.take (E'.length - t) = E1 := by
      rw [← hE1_len]; exact List.take_left
    have hE'_drop : E'.drop (E'.length - t) = E2 := by
      rw [← hE1_len]; exact List.drop_left
    rw [hO'_take, hO'_drop, hE'_take, hE'_drop]
    have hsub : List.zipWith (· - ·) O1 S = E.take t :=
      zipSub_zipAdd_cancel (by omega)
    have hadd : List.zipWith (· + ·) E2 S = O.drop (O.length - t) := by
      apply zipAdd_zipSub_cancel (by omega)
      intro i hi hs
      have := hOd_ge_S i hi hs
      omega
    rw [hsub, hadd, List.take_append_drop, List.take_append_drop, ← hL_split]
  exact ⟨hpart', hq', hO'_ne, hinv⟩

def doublePart (M : List Nat) : List Nat := M.map (2 * ·)

theorem doublePart_spec {m : Nat} {M : List Nat} (hpart : IsPartition m M) :
    IsPartition (2 * m) (doublePart M) ∧ isQEuOdA (doublePart M) = true ∧
    ((doublePart M).filter (fun x => x % 2 == 1)).isEmpty = true := by
  have hsd : SortedDesc (doublePart M) := by
    have haux : ∀ L : List Nat, SortedDesc L → SortedDesc (L.map (2 * ·)) := by
      intro L
      induction L with
      | nil => intro _; trivial
      | cons a t ih =>
        intro h
        cases t with
        | nil => trivial
        | cons b u =>
          simp only [List.map_cons, SortedDesc] at *
          exact ⟨by omega, ih h.2⟩
    exact haux M hpart.1
  have hge2 : ∀ x ∈ doublePart M, x ≥ 2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    have := hpart.2.1 a ha; omega
  have hsum : (doublePart M).sum = 2 * m := by
    have haux : ∀ L : List Nat, (L.map (2 * ·)).sum = 2 * L.sum := by
      intro L
      induction L with
      | nil => rfl
      | cons a t ih => simp [List.sum_cons, ih]; omega
    rw [doublePart, haux, hpart.2.2]
  have hodd_nil : (doublePart M).filter (fun x => x % 2 == 1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    simp
  refine ⟨⟨hsd, fun x hx => by have := hge2 x hx; omega, hsum⟩, ?_, by simp [hodd_nil]⟩
  simp [isQEuOdA, hodd_nil, isStrictDescBool, List.all_eq_true]
  exact hge2

theorem doublePart_inj {M₁ M₂ : List Nat} (h : doublePart M₁ = doublePart M₂) : M₁ = M₂ := by
  induction M₁ generalizing M₂ with
  | nil => cases M₂ with | nil => rfl | cons _ _ => simp [doublePart] at h
  | cons a t ih =>
    cases M₂ with
    | nil => simp [doublePart] at h
    | cons b u =>
      simp only [doublePart, List.map_cons, List.cons.injEq] at h
      have hab : a = b := by omega
      rw [hab, ih h.2]

theorem q_eu_od_A_ge_add_p (m : Nat) : q_eu_od_A (2 * m) ≥ q_od_eu_A (2 * m) + p m := by
  unfold q_eu_od_A q_od_eu_A p
  let Qod := (allPartitions (2 * m)).filter isQOdEuA
  let Qeu := (allPartitions (2 * m)).filter isQEuOdA
  let Pm := allPartitions m
  have hnd1 : (Qod.map psi).Nodup := by
    apply nodup_map_of_inj_on ((nodup_allPartitions (2 * m)).filter _)
    intro L₁ h₁ L₂ h₂ heq
    have hp₁ := mem_allPartitions.mp (List.mem_filter.mp h₁).1
    have hq₁ := (List.mem_filter.mp h₁).2
    have hp₂ := mem_allPartitions.mp (List.mem_filter.mp h₂).1
    have hq₂ := (List.mem_filter.mp h₂).2
    have hi₁ := (psi_spec hp₁ hq₁).2.2.2
    have hi₂ := (psi_spec hp₂ hq₂).2.2.2
    rw [← hi₁, heq, hi₂]
  have hnd2 : (Pm.map doublePart).Nodup := by
    apply nodup_map_of_inj_on (nodup_allPartitions m)
    intro M₁ _ M₂ _ heq
    exact doublePart_inj heq
  have hdisj : ∀ x ∈ Qod.map psi, ∀ y ∈ Pm.map doublePart, x ≠ y := by
    intro x hx y hy heq
    subst heq
    rcases List.mem_map.mp hx with ⟨L, hL, rfl⟩
    rcases List.mem_map.mp hy with ⟨M, hM, hEq⟩
    have hne := (psi_spec (mem_allPartitions.mp (List.mem_filter.mp hL).1) (List.mem_filter.mp hL).2).2.2.1
    have hempty := (doublePart_spec (mem_allPartitions.mp hM)).2.2
    rw [hEq] at hempty
    simp [hempty] at hne
  have hnd : (Qod.map psi ++ Pm.map doublePart).Nodup :=
    List.nodup_append.mpr ⟨hnd1, hnd2, hdisj⟩
  have hsub : ∀ x ∈ Qod.map psi ++ Pm.map doublePart, x ∈ Qeu := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨L, hL, rfl⟩
      have hsp := psi_spec (mem_allPartitions.mp (List.mem_filter.mp hL).1) (List.mem_filter.mp hL).2
      exact List.mem_filter.mpr ⟨mem_allPartitions.mpr hsp.1, hsp.2.1⟩
    · rcases List.mem_map.mp h2 with ⟨M, hM, rfl⟩
      have hsp := doublePart_spec (mem_allPartitions.mp hM)
      exact List.mem_filter.mpr ⟨mem_allPartitions.mpr hsp.1, hsp.2.1⟩
  have hle := length_le_of_subset_nodup hnd hsub
  simp only [List.length_append, List.length_map] at hle
  exact hle


/-! ### Section 4: Canonical (B, A) Decomposition of Q_{od}^{eu,(A)}(2m) -/

structure ValidBA (m : Nat) (B A : List Nat) : Prop where
  hB_asc : SortedAsc B
  hA_sd : StrictDesc A
  hA_pos : ∀ a ∈ A, a ≥ 1
  hA_even : A.length % 2 = 0
  hA_ne : A.length ≥ 2
  hBA_sep : ∀ b ∈ B, ∀ a ∈ A, b > a
  hsum : B.sum + A.sum + A.length / 2 = m

def toBA (L : List Nat) : List Nat × List Nat :=
  let E := L.filter (fun x => x % 2 == 0)
  let O := L.filter (fun x => x % 2 == 1)
  ((E.map (· / 2)).reverse, O.map (fun o => (o - 1) / 2))

def fromBA (B A : List Nat) : List Nat :=
  (B.reverse.map (2 * ·)) ++ (A.map (fun a => 2 * a + 1))

theorem sum_map_even_div2 : ∀ {E : List Nat}, (∀ x ∈ E, x % 2 = 0) →
    2 * (E.map (· / 2)).sum = E.sum := by
  intro E
  induction E with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_odd_sub1_div2 : ∀ {O : List Nat}, (∀ x ∈ O, x % 2 = 1) →
    2 * (O.map (fun o => (o - 1) / 2)).sum + O.length = O.sum := by
  intro O
  induction O with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem sortedDesc_map_div2 : ∀ {E : List Nat}, SortedDesc E → SortedDesc (E.map (· / 2)) := by
  intro E
  induction E with
  | nil => intro _; trivial
  | cons a t ih =>
    intro h
    cases t with
    | nil => trivial
    | cons b u =>
      simp only [List.map_cons, SortedDesc] at *
      exact ⟨by omega, ih h.2⟩

theorem strictDesc_map_odd_div2 : ∀ {O : List Nat}, StrictDesc O → (∀ x ∈ O, x % 2 = 1) →
    StrictDesc (O.map (fun o => (o - 1) / 2)) := by
  intro O
  induction O with
  | nil => intro _ _; trivial
  | cons a t ih =>
    intro h hodd
    cases t with
    | nil => trivial
    | cons b u =>
      have ha := hodd a (by simp)
      have hb := hodd b (by simp)
      have hab : a > b := h.1
      simp only [List.map_cons, StrictDesc]
      exact ⟨by omega, ih h.2 (fun x hx => hodd x (List.mem_cons_of_mem a hx))⟩

theorem toBA_spec {m : Nat} {L : List Nat}
    (hpart : IsPartition (2 * m) L) (hq : isQOdEuA L = true) :
    ValidBA m (toBA L).1 (toBA L).2 ∧ fromBA (toBA L).1 (toBA L).2 = L := by
  simp only [isQOdEuA, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, isStrictDescBool_iff] at hq
  rcases hq with ⟨⟨⟨hge2, hO_ne⟩, hO_sd⟩, hsep⟩
  let E := L.filter (fun x => x % 2 == 0)
  let O := L.filter (fun x => x % 2 == 1)
  have hE_even : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hO_odd : ∀ x ∈ O, x % 2 = 1 := fun x hx => by
    have := (List.mem_filter.mp hx).2; simpa using this
  have hL_split : L = E ++ O := by
    apply sortedDesc_split_even_odd hpart.1
    intro e he h1 o ho h2
    exact hsep e (List.mem_filter.mpr ⟨he, by simp [h1]⟩) o (List.mem_filter.mpr ⟨ho, by simp [h2]⟩)
  have hE_sum := sum_map_even_div2 hE_even
  have hO_sum := sum_map_odd_sub1_div2 hO_odd
  have hEO_sum : E.sum + O.sum = 2 * m := by
    rw [← List.sum_append, ← hL_split, hpart.2.2]
  have hO_len_even : O.length % 2 = 0 := by omega
  have hO_len_pos : O.length ≥ 1 := by
    cases hO : L.filter (fun x => x % 2 == 1) with
    | nil => rw [hO] at hO_ne; cases hO_ne
    | cons _ _ => simp [O, hO]
  have hvalid : ValidBA m (toBA L).1 (toBA L).2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sortedAsc_reverse_of_sortedDesc (sortedDesc_map_div2 (sortedDesc_filter _ hpart.1))
    · exact strictDesc_map_odd_div2 hO_sd hO_odd
    · intro a ha
      rcases List.mem_map.mp ha with ⟨o, ho, rfl⟩
      have h1 := hO_odd o ho
      have h2 := hge2 o (List.mem_filter.mp ho).1
      omega
    · simp only [toBA, List.length_map]; exact hO_len_even
    · simp only [toBA, List.length_map]; change O.length ≥ 2; omega
    · intro b hb a ha
      simp only [toBA] at hb ha
      rw [List.mem_reverse] at hb
      rcases List.mem_map.mp hb with ⟨e, he, rfl⟩
      rcases List.mem_map.mp ha with ⟨o, ho, rfl⟩
      have h1 := hE_even e he
      have h2 := hO_odd o ho
      have hgt := hsep e he o ho
      omega
    · simp only [toBA, List.sum_reverse, List.length_map]
      change (E.map (· / 2)).sum + (O.map (fun o => (o - 1) / 2)).sum + O.length / 2 = m
      omega
  have hinv : fromBA (toBA L).1 (toBA L).2 = L := by
    simp only [fromBA, toBA, List.reverse_reverse, List.map_map]
    have hE_eq : E.map ((2 * ·) ∘ (· / 2)) = E := by
      have haux : ∀ M : List Nat, (∀ x ∈ M, x % 2 = 0) → M.map ((2 * ·) ∘ (· / 2)) = M := by
        intro M
        induction M with
        | nil => intro _; rfl
        | cons x u ih =>
          intro h
          have hx := h x (by simp)
          simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
          exact ⟨by omega, ih (fun y hy => h y (List.mem_cons_of_mem x hy))⟩
      exact haux E hE_even
    have hO_eq : O.map ((fun a => 2 * a + 1) ∘ (fun o => (o - 1) / 2)) = O := by
      have haux : ∀ M : List Nat, (∀ x ∈ M, x % 2 = 1) →
          M.map ((fun a => 2 * a + 1) ∘ (fun o => (o - 1) / 2)) = M := by
        intro M
        induction M with
        | nil => intro _; rfl
        | cons x u ih =>
          intro h
          have hx := h x (by simp)
          simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
          exact ⟨by omega, ih (fun y hy => h y (List.mem_cons_of_mem x hy))⟩
      exact haux O hO_odd
    rw [hE_eq, hO_eq, ← hL_split]
  exact ⟨hvalid, hinv⟩

/-! ### Section 5: The 4-to-1 Injection Φ into P(m) \ {[m]} and Explicit Left-Inverse Φ⁻¹ -/

def countLeading (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x == v then 1 + countLeading v xs else 0

def countLe (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x ≤ k then 1 + countLe k xs else 0

theorem countLeading_replicate_append (v : Nat) : ∀ (k : Nat) (R : List Nat),
    (∀ x ∈ R, x ≠ v) → countLeading v (List.replicate k v ++ R) = k
  | 0, R, hR => by
    cases R with
    | nil => rfl
    | cons x xs =>
      have hx : x ≠ v := hR x (by simp)
      simp [countLeading, hx]
  | k + 1, R, hR => by
    simp only [List.replicate_succ, List.cons_append, countLeading, beq_self_eq_true, ↓reduceIte]
    have := countLeading_replicate_append v k R hR
    omega

theorem countLe_append (k : Nat) : ∀ (L R : List Nat),
    (∀ x ∈ L, x ≤ k) → (∀ x ∈ R, x > k) → countLe k (L ++ R) = L.length
  | [], R, _, hR => by
    cases R with
    | nil => rfl
    | cons x xs =>
      have hx : x > k := hR x (by simp)
      have hnot : ¬ (x ≤ k) := by omega
      simp [countLe, hnot]
  | a :: t, R, hL, hR => by
    have ha : a ≤ k := hL a (by simp)
    simp only [List.cons_append, countLe, ha, ↓reduceIte, List.length_cons]
    have := countLe_append k t R (fun x hx => hL x (List.mem_cons_of_mem a hx)) hR
    omega

theorem strictDesc_getElem_ge_dist : ∀ {A : List Nat}, StrictDesc A → (∀ x ∈ A, x ≥ 1) →
    ∀ i (hi : i < A.length), A[i] ≥ A.length - i := by
  intro A
  induction A with
  | nil => intro _ _ i hi; simp at hi
  | cons a t ih =>
    intro hsd hpos i hi
    cases t with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      have ha := hpos a (by simp)
      simp; omega
    | cons b u =>
      have hrec := ih hsd.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      cases i with
      | zero =>
        have hb := hrec 0 (by simp)
        have hab : a > b := hsd.1
        simp at hb ⊢
        omega
      | succ j =>
        have := hrec j (by simp at hi; omega)
        simp at this ⊢
        omega

def phi (j : Nat) (B A : List Nat) : List Nat :=
  let r := A.length / 2
  match A with
  | [a1, a2] =>
    if j == 0 then [a2 + 1, a1] ++ B
    else if j == 1 then List.replicate (a2 + 1) 1 ++ [a1] ++ B
    else if a1 == 2 && a2 == 1 then
      match B with
      | [] =>
        if j == 2 then [1, 1, 1, 1] else [1, 3]
      | b0 :: Brest =>
        if j == 2 then
          if b0 == 3 then
            match Brest with
            | 3 :: 3 :: B3 => [1, 3, 3, 3, 3] ++ B3
            | _ => [1, 1, 1, 2, 2] ++ Brest
          else if b0 % 2 == 1 then
            let k := (b0 + 1) / 2
            [1, 1, 1, k, k] ++ Brest
          else if b0 == 4 then [1, 1, 2, 2, 2] ++ Brest
          else if b0 == 6 then [1, 3, 3, 3] ++ Brest
          else
            let k := b0 / 2
            List.replicate 6 1 ++ [k - 1, k - 1] ++ Brest
        else
          if b0 % 2 == 1 then
            let k := (b0 + 1) / 2
            [1, 2, k, k] ++ Brest
          else if b0 == 4 then [2, 2, 2, 2] ++ Brest
          else if b0 == 6 then [2, 2, 2, 2, 2] ++ Brest
          else if b0 == 8 then [1, 1, 1, 3, 3, 3] ++ Brest
          else
            let k := b0 / 2
            List.replicate 8 1 ++ [k - 2, k - 2] ++ Brest
    else
      if j == 2 then
        if a1 > a2 + 1 then List.replicate a1 1 ++ [a2 + 1] ++ B
        else if a2 ≥ 3 then [1, 1, 1, 1, a2 - 1, a2 - 1] ++ B
        else [2, 2, 2] ++ B
      else
        if a2 ≥ 2 then [1, a2, a1] ++ B
        else if a1 % 2 == 1 then
          let k := (a1 + 1) / 2
          [1, k, k] ++ B
        else
          let k := a1 / 2
          [1, 1, k, k] ++ B
  | a1 :: a2 :: rest =>
    if j == 0 then
      let lo := ((a1 :: a2 :: rest).drop r).reverse.map (· + 1)
      let hi := ((a1 :: a2 :: rest).drop 1 |>.take (r - 1)).reverse
      List.replicate a1 1 ++ lo ++ hi ++ B
    else if j == 1 then
      let lo := ((a1 :: a2 :: rest).drop r).reverse.map (· + 1)
      let hi := ((a1 :: a2 :: rest).drop 2 |>.take (r - 2)).reverse
      List.replicate a2 1 ++ lo ++ hi ++ [a1] ++ B
    else if j == 2 then
      let lo := ((a1 :: a2 :: rest).drop (r + 1)).reverse.map (· + 1)
      let hi := ((a1 :: a2 :: rest).drop 2 |>.take (r - 1)).reverse
      List.replicate (a1 - 2) 1 ++ [2, 2] ++ lo ++ hi ++ [a2 - 1] ++ B
    else
      if r ≥ 3 then
        let lo := ((a1 :: a2 :: rest).drop (r + 2)).reverse.map (· + 1)
        let hi := ((a1 :: a2 :: rest).drop 2 |>.take r).reverse
        List.replicate (a2 - 1) 1 ++ [2, 2] ++ lo ++ hi ++ [a1 - 1] ++ B
      else
        match rest with
        | [a3, a4] =>
          if a1 ≥ a2 + 2 then
            List.replicate (a2 - 1) 1 ++ [2, 2, a4 + 1, a3, a1 - 2] ++ B
          else if a2 ≥ 5 then
            [1] ++ List.replicate (a2 - 1) 2 ++ [a4 + 2, a3 + 2] ++ B
          else if a2 == 4 then
            if a3 == 2 && a4 == 1 then List.replicate 7 2 ++ B
            else if a3 == 3 && a4 == 1 then List.replicate 6 2 ++ [3] ++ B
            else List.replicate 6 2 ++ [4] ++ B
          else
            List.replicate 6 2 ++ B
        | _ => []
  | _ => []

def phiInv (P : List Nat) : Option (Nat × List Nat × List Nat) :=
  let c1 := countLeading 1 P
  let ge2 := P.drop c1
  let c2 := countLeading 2 ge2
  let ge3 := ge2.drop c2
  if c1 == 0 then
    if c2 == 3 then some (2, ge3, [3, 2])
    else if c2 == 4 then some (3, 4 :: ge3, [2, 1])
    else if c2 == 5 then some (3, 6 :: ge3, [2, 1])
    else if c2 == 6 then
      match ge3 with
      | 3 :: t => some (3, t, [5, 4, 3, 1])
      | 4 :: t => some (3, t, [5, 4, 3, 2])
      | _ => some (3, ge3, [4, 3, 2, 1])
    else if c2 == 7 then some (3, ge3, [5, 4, 2, 1])
    else
      match ge2 with
      | x :: y :: t => some (0, t, [y, x - 1])
      | _ => none
  else if c1 == 1 then
    match ge2 with
    | [3] => some (3, [], [2, 1])
    | _ =>
      if c2 ≥ 4 then
        match ge3 with
        | x :: y :: t =>
          let a2 := c2 + 1
          some (3, t, [a2 + 1, a2, y - 2, x - 2])
        | _ => none
      else if c2 == 3 then some (3, 3 :: ge3, [2, 1])
      else if c2 == 1 then
        match ge3 with
        | k :: k' :: t =>
          if k == k' then some (3, (2 * k - 1) :: t, [2, 1])
          else
            match ge2 with
            | x :: y :: u => some (3, u, [y, x])
            | _ => none
        | _ =>
          match ge2 with
          | x :: y :: u => some (3, u, [y, x])
          | _ => none
      else
        match ge3 with
        | 3 :: 3 :: 3 :: 3 :: t =>
          if c2 == 0 then some (2, 3 :: 3 :: 3 :: t, [2, 1])
          else none
        | 3 :: 3 :: 3 :: t =>
          if c2 == 0 then some (2, 6 :: t, [2, 1])
          else none
        | _ =>
          match ge2 with
          | x :: y :: t =>
            if x == y then some (3, t, [2 * x - 1, 1])
            else some (3, t, [y, x])
          | _ => none
  else
    match ge2 with
    | [] => some (2, [], [2, 1])
    | x :: t =>
      let m_le := countLe c1 ge2
      let le := ge2.take m_le
      let gt := ge2.drop m_le
      match t with
      | y :: u =>
        if x == y then
          if m_le ≥ 4 then
            if m_le % 2 == 1 then
              let r := (m_le - 1) / 2
              let a1 := c1 + 2
              let a2 := (le.getLastD 0) + 1
              let lo_rev := (le.drop 2 |>.take (r - 1)).reverse.map (· - 1)
              let hi_rev := (le.drop (r + 1) |>.take (r - 1)).reverse
              some (2, gt, a1 :: a2 :: (hi_rev ++ lo_rev))
            else if m_le == 4 then
              match le, gt with
              | [_, _, z3, z4], g0 :: gt' =>
                some (3, gt', [g0 + 2, c1 + 1, z4, z3 - 1])
              | _, _ => none
            else
              let r := m_le / 2
              match gt with
              | g0 :: gt' =>
                let a2 := c1 + 1
                let a1 := g0 + 1
                let lo_rev := (le.drop 2 |>.take (r - 2)).reverse.map (· - 1)
                let hi_rev := (le.drop r |>.take r).reverse
                some (3, gt', a1 :: a2 :: (hi_rev ++ lo_rev))
              | [] => none
          else
            if c1 == 2 then
              if c2 == 3 then some (2, 4 :: ge3, [2, 1])
              else some (3, u, [2 * x, 1])
            else if c1 == 3 then
              match u with
              | 3 :: u' =>
                if x == 3 then some (3, 8 :: u', [2, 1])
                else if x == 2 then some (2, 3 :: u, [2, 1])
                else some (2, (2 * x - 1) :: u, [2, 1])
              | _ =>
                if x == 2 then some (2, 3 :: u, [2, 1])
                else some (2, (2 * x - 1) :: u, [2, 1])
            else if c1 == 4 then
              some (2, u, [x + 2, x + 1])
            else if c1 == 6 then
              some (2, (2 * (x + 1)) :: u, [2, 1])
            else
              some (3, (2 * (x + 2)) :: u, [2, 1])
        else
          if m_le == 0 then
            match gt with
            | g0 :: gt' => some (1, gt', [g0, c1 - 1])
            | [] => none
          else if m_le == 1 then
            match le with
            | [z0] =>
              if z0 == c1 then some (1, gt, [c1, c1 - 1])
              else some (2, gt, [c1, z0 - 1])
            | _ => none
          else if m_le % 2 == 1 then
            let r := (m_le + 1) / 2
            let lo_rev := (le.take r).reverse.map (· - 1)
            let hi_rev := (le.drop r).reverse
            some (0, gt, c1 :: (hi_rev ++ lo_rev))
          else
            let r := (m_le + 2) / 2
            match gt with
            | g0 :: gt' =>
              let lo_rev := (le.take r).reverse.map (· - 1)
              let hi_rev := (le.drop r).reverse
              some (1, gt', g0 :: c1 :: (hi_rev ++ lo_rev))
            | [] => none
      | [] =>
        if m_le == 0 then
          match gt with
          | g0 :: gt' => some (1, gt', [g0, c1 - 1])
          | [] => none
        else if m_le == 1 then
          match le with
          | [z0] =>
            if z0 == c1 then some (1, gt, [c1, c1 - 1])
            else some (2, gt, [c1, z0 - 1])
          | _ => none
        else none


theorem sum_map_succ (L : List Nat) : (L.map (· + 1)).sum = L.sum + L.length := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem sortedDesc_map_succ : ∀ {L : List Nat}, SortedDesc L → SortedDesc (L.map (· + 1)) := by
  intro L
  induction L with
  | nil => intro _; trivial
  | cons a t ih =>
    intro h
    cases t with
    | nil => trivial
    | cons b u =>
      simp only [List.map_cons, SortedDesc] at *
      exact ⟨by omega, ih h.2⟩

theorem sum_replicate_nat (k v : Nat) : (List.replicate k v).sum = k * v := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

theorem map_sub1_reverse_map_add1 (L : List Nat) :
    ((L.reverse.map (· + 1)).reverse).map (· - 1) = L := by
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, Function.comp_apply, Nat.add_sub_cancel, List.cons.injEq, true_and]
    exact ih

theorem mem_drop_take_lt {L : List Nat} (hsd : StrictDesc L) (i j k : Nat)
    (hi : i < L.length) (hij : i < j) :
    ∀ x ∈ (L.drop j).take k, x < L[i] := by
  intro x hx
  have hx' : x ∈ L.drop j := List.mem_of_mem_take hx
  rcases List.mem_iff_getElem.mp hx' with ⟨p, hp, rfl⟩
  have hpL : j + p < L.length := by rw [List.length_drop] at hp; omega
  have hgt := strictDesc_getElem_gt hsd i (j + p) hi hpL (by omega)
  simpa [List.getElem_drop] using hgt

theorem mem_drop_lt {L : List Nat} (hsd : StrictDesc L) (i j : Nat)
    (hi : i < L.length) (hij : i < j) :
    ∀ x ∈ L.drop j, x < L[i] := by
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨p, hp, rfl⟩
  have hpL : j + p < L.length := by rw [List.length_drop] at hp; omega
  have hgt := strictDesc_getElem_gt hsd i (j + p) hi hpL (by omega)
  simpa [List.getElem_drop] using hgt

theorem mem_drop_le_of_le {L : List Nat} (hsd : StrictDesc L) (i j : Nat)
    (hi : i < L.length) (hij : i ≤ j) :
    ∀ x ∈ L.drop j, x ≤ L[i] := by
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨p, hp, rfl⟩
  have hpL : j + p < L.length := by rw [List.length_drop] at hp; omega
  have hge := sortedDesc_getElem_ge (strictDesc_to_sortedDesc hsd) i (j + p) hi hpL (by omega)
  simpa [List.getElem_drop] using hge

theorem drop_take_lt_drop {L : List Nat} (hsd : StrictDesc L) (j k : Nat) :
    ∀ x ∈ (L.drop j).take k, ∀ y ∈ L.drop (j + k), x > y := by
  intro x hx y hy
  rcases List.mem_iff_getElem.mp hx with ⟨p, hp, rfl⟩
  rcases List.mem_iff_getElem.mp hy with ⟨q, hq, rfl⟩
  have hp' : p < k := by rw [List.length_take] at hp; omega
  have hpL : j + p < L.length := by rw [List.length_take, List.length_drop] at hp; omega
  have hqL : j + k + q < L.length := by rw [List.length_drop] at hq; omega
  have hgt := strictDesc_getElem_gt hsd (j + p) (j + k + q) hpL hqL (by omega)
  simpa [List.getElem_take, List.getElem_drop] using hgt

theorem sum_drop_split (L : List Nat) (j k : Nat) :
    ((L.drop j).take k).sum + (L.drop (j + k)).sum = (L.drop j).sum := by
  rw [← List.sum_append, ← List.drop_drop, List.take_append_drop]

theorem phi_valid_r1 {m j a1 a2 : Nat} {B : List Nat}
    (hv : ValidBA m B [a1, a2]) (hj : j < 4) :
    SortedAsc (phi j B [a1, a2]) ∧ (∀ x ∈ phi j B [a1, a2], x ≥ 1) ∧
    (phi j B [a1, a2]).sum = m ∧ (phi j B [a1, a2]).length ≥ 2 := by
  have ha12 : a1 > a2 := hv.hA_sd.1
  have ha2_pos : a2 ≥ 1 := hv.hA_pos a2 (by simp)
  have hB_gt : ∀ b ∈ B, b > a1 := fun b hb => hv.hBA_sep b hb a1 (by simp)
  have hsum : B.sum + a1 + a2 + 1 = m := by
    have := hv.hsum
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at this
    omega
  have hB_asc := hv.hB_asc
  have hB_pos : ∀ b ∈ B, b ≥ 1 := fun b hb => by have := hB_gt b hb; omega
  -- Helper for appending a small prefix to B
  have hconsB : ∀ (P : List Nat), SortedAsc P → (∀ x ∈ P, x ≥ 1) →
      (∀ x ∈ P, x ≤ a1) → P.sum + B.sum = m → P.length ≥ 2 →
      SortedAsc (P ++ B) ∧ (∀ x ∈ P ++ B, x ≥ 1) ∧ (P ++ B).sum = m ∧ (P ++ B).length ≥ 2 := by
    intro P hP1 hP2 hP3 hP4 hP5
    refine ⟨sortedAsc_append hP1 hB_asc (fun x hx b hb => by have := hP3 x hx; have := hB_gt b hb; omega),
      fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hP2 x h1; exact hB_pos x h2,
      by rw [List.sum_append]; exact hP4,
      by rw [List.length_append]; omega⟩
  unfold phi
  by_cases hj0 : j = 0
  · subst hj0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact hconsB [a2 + 1, a1] ⟨by omega, trivial⟩ (by intro x hx; simp at hx; omega)
      (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
  · simp only [beq_iff_eq, hj0, ↓reduceIte]
    by_cases hj1 : j = 1
    · subst hj1
      simp only [↓reduceIte]
      have hP : SortedAsc (List.replicate (a2 + 1) 1 ++ [a1]) :=
        sortedAsc_append (sortedAsc_replicate _ 1) trivial (fun x hx y hy => by
          rw [List.mem_replicate] at hx; rw [List.mem_singleton] at hy; omega)
      refine hconsB (List.replicate (a2 + 1) 1 ++ [a1]) hP ?_ ?_ ?_ ?_
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rw [List.mem_replicate] at h1; omega
        · rw [List.mem_singleton] at h2; omega
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rw [List.mem_replicate] at h1; omega
        · rw [List.mem_singleton] at h2; omega
      · simp; omega
      · simp
    · simp only [hj1, ↓reduceIte]
      by_cases h21 : a1 = 2 ∧ a2 = 1
      · rcases h21 with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases B with
        | nil =>
          simp only [List.sum_nil] at hsum
          by_cases hj2 : j = 2
          · subst hj2
            simp only [↓reduceIte, SortedAsc, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
            exact ⟨⟨by omega, by omega, by omega, trivial⟩, by intro x hx; simp at hx; omega, by omega, by omega⟩
          · simp only [hj2, ↓reduceIte, SortedAsc, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
            exact ⟨⟨by omega, trivial⟩, by intro x hx; simp at hx; omega, by omega, by omega⟩
        | cons b0 Brest =>
          have hb0_ge3 : b0 ≥ 3 := by have := hB_gt b0 (by simp); omega
          have hBrest_asc : SortedAsc Brest := by
            cases Brest with | nil => trivial | cons _ _ => exact hB_asc.2
          have hBrest_ge : ∀ x ∈ Brest, b0 ≤ x := sortedAsc_head_le hB_asc
          have hBrest_pos : ∀ x ∈ Brest, x ≥ 1 := fun x hx => by have := hBrest_ge x hx; omega
          simp only [List.sum_cons] at hsum
          have hconsBr : ∀ (P : List Nat), SortedAsc P → (∀ x ∈ P, x ≥ 1) →
              (∀ x ∈ P, x ≤ b0) → P.sum + Brest.sum = m → P.length ≥ 2 →
              SortedAsc (P ++ Brest) ∧ (∀ x ∈ P ++ Brest, x ≥ 1) ∧ (P ++ Brest).sum = m ∧ (P ++ Brest).length ≥ 2 := by
            intro P hP1 hP2 hP3 hP4 hP5
            refine ⟨sortedAsc_append hP1 hBrest_asc (fun x hx b hb => by have := hP3 x hx; have := hBrest_ge b hb; omega),
              fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hP2 x h1; exact hBrest_pos x h2,
              by rw [List.sum_append]; exact hP4,
              by rw [List.length_append]; omega⟩
          by_cases hj2 : j = 2
          · subst hj2
            simp only [↓reduceIte]
            by_cases hb3 : b0 = 3
            · subst hb3
              simp only [↓reduceIte]
              cases Brest with
              | nil =>
                exact hconsBr [1, 1, 1, 2, 2] ⟨by omega, by omega, by omega, by omega, trivial⟩
                  (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp at hsum ⊢; omega) (by simp)
              | cons b1 B2 =>
                cases B2 with
                | nil =>
                  have hmatch1 : (match [b1] with
                    | 3 :: 3 :: B3 => [1, 3, 3, 3, 3] ++ B3
                    | _ => [1, 1, 1, 2, 2] ++ [b1]) = [1, 1, 1, 2, 2] ++ [b1] := by
                    cases b1 with
                    | zero => rfl
                    | succ n1 => cases n1 with
                      | zero => rfl
                      | succ n2 => cases n2 with
                        | zero => rfl
                        | succ n3 => cases n3 <;> rfl
                  rw [hmatch1]
                  exact hconsBr [1, 1, 1, 2, 2] ⟨by omega, by omega, by omega, by omega, trivial⟩
                    (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp at hsum ⊢; omega) (by simp)
                | cons b2 B3 =>
                  by_cases h33 : b1 = 3 ∧ b2 = 3
                  · rcases h33 with ⟨rfl, rfl⟩
                    have hB3_asc : SortedAsc B3 := by
                      cases B3 with | nil => trivial | cons _ _ => exact hB_asc.2.2.2
                    have hB3_ge : ∀ x ∈ B3, 3 ≤ x := fun x hx =>
                      hBrest_ge x (List.mem_cons_of_mem 3 (List.mem_cons_of_mem 3 hx))
                    simp only [List.sum_cons] at hsum
                    refine ⟨sortedAsc_append (L₁ := [1, 3, 3, 3, 3]) ⟨by omega, by omega, by omega, by omega, trivial⟩
                        hB3_asc (fun x hx b hb => by simp at hx; have := hB3_ge b hb; omega),
                      fun x hx => by
                        rcases List.mem_append.mp hx with h1 | h2
                        · simp at h1; omega
                        · have := hB3_ge x h2; omega,
                      by simp; omega,
                      by simp⟩
                  · have hmatch : (match b1 :: b2 :: B3 with
                      | 3 :: 3 :: B3 => [1, 3, 3, 3, 3] ++ B3
                      | _ => [1, 1, 1, 2, 2] ++ b1 :: b2 :: B3) = [1, 1, 1, 2, 2] ++ b1 :: b2 :: B3 := by
                      cases b1 with
                      | zero => rfl
                      | succ n1 =>
                        cases n1 with
                        | zero => rfl
                        | succ n2 =>
                          cases n2 with
                          | zero => rfl
                          | succ n3 =>
                            cases n3 with
                            | zero =>
                              cases b2 with
                              | zero => rfl
                              | succ m1 =>
                                cases m1 with
                                | zero => rfl
                                | succ m2 =>
                                  cases m2 with
                                  | zero => rfl
                                  | succ m3 =>
                                    cases m3 with
                                    | zero => exfalso; exact h33 ⟨rfl, rfl⟩
                                    | succ _ => rfl
                            | succ _ => rfl
                    rw [hmatch]
                    exact hconsBr [1, 1, 1, 2, 2] ⟨by omega, by omega, by omega, by omega, trivial⟩
                      (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp at hsum ⊢; omega) (by simp)
            · simp only [hb3, ↓reduceIte]
              by_cases hodd : b0 % 2 = 1
              · simp only [hodd, ↓reduceIte]
                exact hconsBr [1, 1, 1, (b0 + 1) / 2, (b0 + 1) / 2]
                  ⟨by omega, by omega, by omega, by omega, trivial⟩
                  (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
              · simp only [hodd, ↓reduceIte]
                by_cases hb4 : b0 = 4
                · subst hb4; simp only [↓reduceIte]
                  exact hconsBr [1, 1, 2, 2, 2] ⟨by omega, by omega, by omega, by omega, trivial⟩
                    (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
                · simp only [hb4, ↓reduceIte]
                  by_cases hb6 : b0 = 6
                  · subst hb6; simp only [↓reduceIte]
                    exact hconsBr [1, 3, 3, 3] ⟨by omega, by omega, by omega, trivial⟩
                      (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
                  · simp only [hb6, ↓reduceIte]
                    have hb8 : b0 ≥ 8 := by omega
                    have hP : SortedAsc (List.replicate 6 1 ++ [b0 / 2 - 1, b0 / 2 - 1]) :=
                      sortedAsc_append (sortedAsc_replicate 6 1) ⟨by omega, trivial⟩
                        (fun x hx y hy => by rw [List.mem_replicate] at hx; simp at hy; omega)
                    refine hconsBr (List.replicate 6 1 ++ [b0 / 2 - 1, b0 / 2 - 1]) hP ?_ ?_ ?_ ?_
                    · intro x hx
                      rcases List.mem_append.mp hx with h1 | h2
                      · rw [List.mem_replicate] at h1; omega
                      · simp at h2; omega
                    · intro x hx
                      rcases List.mem_append.mp hx with h1 | h2
                      · rw [List.mem_replicate] at h1; omega
                      · simp at h2; omega
                    · simp; omega
                    · simp
          · simp only [hj2, ↓reduceIte]
            by_cases hodd : b0 % 2 = 1
            · simp only [hodd, ↓reduceIte]
              exact hconsBr [1, 2, (b0 + 1) / 2, (b0 + 1) / 2]
                ⟨by omega, by omega, by omega, trivial⟩
                (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
            · simp only [hodd, ↓reduceIte]
              by_cases hb4 : b0 = 4
              · subst hb4; simp only [↓reduceIte]
                exact hconsBr [2, 2, 2, 2] ⟨by omega, by omega, by omega, trivial⟩
                  (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
              · simp only [hb4, ↓reduceIte]
                by_cases hb6 : b0 = 6
                · subst hb6; simp only [↓reduceIte]
                  exact hconsBr [2, 2, 2, 2, 2] ⟨by omega, by omega, by omega, by omega, trivial⟩
                    (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
                · simp only [hb6, ↓reduceIte]
                  by_cases hb8 : b0 = 8
                  · subst hb8; simp only [↓reduceIte]
                    exact hconsBr [1, 1, 1, 3, 3, 3] ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
                      (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
                  · simp only [hb8, ↓reduceIte]
                    have hb10 : b0 ≥ 10 := by omega
                    have hP : SortedAsc (List.replicate 8 1 ++ [b0 / 2 - 2, b0 / 2 - 2]) :=
                      sortedAsc_append (sortedAsc_replicate 8 1) ⟨by omega, trivial⟩
                        (fun x hx y hy => by rw [List.mem_replicate] at hx; simp at hy; omega)
                    refine hconsBr (List.replicate 8 1 ++ [b0 / 2 - 2, b0 / 2 - 2]) hP ?_ ?_ ?_ ?_
                    · intro x hx
                      rcases List.mem_append.mp hx with h1 | h2
                      · rw [List.mem_replicate] at h1; omega
                      · simp at h2; omega
                    · intro x hx
                      rcases List.mem_append.mp hx with h1 | h2
                      · rw [List.mem_replicate] at h1; omega
                      · simp at h2; omega
                    · simp; omega
                    · simp
      · have hnot21 : ((a1 == 2) && (a2 == 1)) = false := by
          cases h1 : a1 == 2 <;> cases h2 : a2 == 1 <;> simp_all
        simp only [hnot21, Bool.false_eq_true, ↓reduceIte]
        by_cases hj2 : j = 2
        · subst hj2; simp only [↓reduceIte]
          by_cases hgap : a1 > a2 + 1
          · simp only [hgap, ↓reduceIte]
            have hP : SortedAsc (List.replicate a1 1 ++ [a2 + 1]) :=
              sortedAsc_append (sortedAsc_replicate a1 1) trivial (fun x hx y hy => by
                rw [List.mem_replicate] at hx; rw [List.mem_singleton] at hy; omega)
            refine hconsB (List.replicate a1 1 ++ [a2 + 1]) hP ?_ ?_ ?_ ?_
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · rw [List.mem_replicate] at h1; omega
              · rw [List.mem_singleton] at h2; omega
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · rw [List.mem_replicate] at h1; omega
              · rw [List.mem_singleton] at h2; omega
            · simp; omega
            · simp; omega
          · simp only [hgap, ↓reduceIte]
            by_cases ha23 : a2 ≥ 3
            · simp only [ha23, ↓reduceIte]
              exact hconsB [1, 1, 1, 1, a2 - 1, a2 - 1]
                ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
                (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
            · simp only [ha23, ↓reduceIte]
              have : a1 = 3 ∧ a2 = 2 := by omega
              exact hconsB [2, 2, 2] ⟨by omega, by omega, trivial⟩
                (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
        · simp only [hj2, ↓reduceIte]
          by_cases ha22 : a2 ≥ 2
          · simp only [ha22, ↓reduceIte]
            exact hconsB [1, a2, a1] ⟨by omega, by omega, trivial⟩
              (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
          · simp only [ha22, ↓reduceIte]
            have ha2_eq1 : a2 = 1 := by omega
            have ha1_ge3 : a1 ≥ 3 := by omega
            by_cases hodd : a1 % 2 = 1
            · simp only [hodd, ↓reduceIte]
              exact hconsB [1, (a1 + 1) / 2, (a1 + 1) / 2] ⟨by omega, by omega, trivial⟩
                (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)
            · simp only [hodd, ↓reduceIte]
              exact hconsB [1, 1, a1 / 2, a1 / 2] ⟨by omega, by omega, by omega, trivial⟩
                (by intro x hx; simp at hx; omega) (by intro x hx; simp at hx; omega) (by simp; omega) (by simp)



theorem phi_rge2_eq (j a1 a2 : Nat) (B : List Nat) (a3 : Nat) (t3 : List Nat) :
    phi j B (a1 :: a2 :: a3 :: t3) =
      let A := a1 :: a2 :: a3 :: t3
      let r := A.length / 2
      if j == 0 then
        List.replicate a1 1 ++ (A.drop r).reverse.map (· + 1) ++ ((A.drop 1).take (r - 1)).reverse ++ B
      else if j == 1 then
        List.replicate a2 1 ++ (A.drop r).reverse.map (· + 1) ++ ((A.drop 2).take (r - 2)).reverse ++ [a1] ++ B
      else if j == 2 then
        List.replicate (a1 - 2) 1 ++ [2, 2] ++ (A.drop (r + 1)).reverse.map (· + 1) ++
          ((A.drop 2).take (r - 1)).reverse ++ [a2 - 1] ++ B
      else
        if r ≥ 3 then
          List.replicate (a2 - 1) 1 ++ [2, 2] ++ (A.drop (r + 2)).reverse.map (· + 1) ++
            ((A.drop 2).take r).reverse ++ [a1 - 1] ++ B
        else
          match a3 :: t3 with
          | [a3, a4] =>
            if a1 ≥ a2 + 2 then
              List.replicate (a2 - 1) 1 ++ [2, 2, a4 + 1, a3, a1 - 2] ++ B
            else if a2 ≥ 5 then
              [1] ++ List.replicate (a2 - 1) 2 ++ [a4 + 2, a3 + 2] ++ B
            else if a2 == 4 then
              if a3 == 2 && a4 == 1 then List.replicate 7 2 ++ B
              else if a3 == 3 && a4 == 1 then List.replicate 6 2 ++ [3] ++ B
              else List.replicate 6 2 ++ [4] ++ B
            else
              List.replicate 6 2 ++ B
          | _ => [] := by
  rfl

theorem phi_valid_rge2 {m j a1 a2 a3 : Nat} {t3 B : List Nat}
    (hv : ValidBA m B (a1 :: a2 :: a3 :: t3)) (hj : j < 4) :
    SortedAsc (phi j B (a1 :: a2 :: a3 :: t3)) ∧ (∀ x ∈ phi j B (a1 :: a2 :: a3 :: t3), x ≥ 1) ∧
    (phi j B (a1 :: a2 :: a3 :: t3)).sum = m ∧ (phi j B (a1 :: a2 :: a3 :: t3)).length ≥ 2 := by
  let rest := a3 :: t3
  let A := a1 :: a2 :: a3 :: t3
  let r := A.length / 2
  have hlenA : A.length = 2 * r := by have h := hv.hA_even; change A.length % 2 = 0 at h; omega
  have hr_ge2 : r ≥ 2 := by
    have := hv.hA_even
    simp only [A, r, List.length_cons] at *
    omega
  have hA_len_ge4 : (a1 :: a2 :: a3 :: t3).length ≥ 4 := by change A.length ≥ 4; omega
  have ha12 : a1 > a2 := hv.hA_sd.1
  have ha1_ge : a1 ≥ 2 * r := by
    have := strictDesc_getElem_ge_dist hv.hA_sd hv.hA_pos 0 (by omega)
    simpa [A, hlenA] using this
  have ha2_ge : a2 ≥ 2 * r - 1 := by
    have := strictDesc_getElem_ge_dist hv.hA_sd hv.hA_pos 1 (by omega)
    simpa [A, hlenA] using this
  have hB_gt : ∀ b ∈ B, b > a1 := fun b hb => hv.hBA_sep b hb a1 (by simp)
  have hB_asc := hv.hB_asc
  have hB_pos : ∀ b ∈ B, b ≥ 1 := fun b hb => by have := hB_gt b hb; omega
  have hsum : B.sum + A.sum + r = m := hv.hsum
  have hA_sum_drop1 : A.sum = a1 + (A.drop 1).sum := by simp [A, List.sum_cons]
  have hA_sum_drop2 : A.sum = a1 + a2 + (A.drop 2).sum := by simp [A, List.sum_cons]; omega
  have hconsB : ∀ (P : List Nat), SortedAsc P → (∀ x ∈ P, x ≥ 1) →
      (∀ x ∈ P, x ≤ a1) → P.sum + B.sum = m → P.length ≥ 2 →
      SortedAsc (P ++ B) ∧ (∀ x ∈ P ++ B, x ≥ 1) ∧ (P ++ B).sum = m ∧ (P ++ B).length ≥ 2 := by
    intro P hP1 hP2 hP3 hP4 hP5
    refine ⟨sortedAsc_append hP1 hB_asc (fun x hx b hb => by have := hP3 x hx; have := hB_gt b hb; omega),
      fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hP2 x h1; exact hB_pos x h2,
      by rw [List.sum_append]; exact hP4,
      by rw [List.length_append]; omega⟩
  have hphi_eq := phi_rge2_eq j a1 a2 B a3 t3
  rw [hphi_eq]
  dsimp only
  have hlo_asc : ∀ k, SortedAsc ((A.drop k).reverse.map (· + 1)) := fun k => by
    rw [List.map_reverse]
    exact sortedAsc_reverse_of_sortedDesc (sortedDesc_map_succ (sortedDesc_drop k (strictDesc_to_sortedDesc hv.hA_sd)))
  have hhi_asc : ∀ j0 k, SortedAsc (((A.drop j0).take k).reverse) := fun j0 k =>
    sortedAsc_reverse_of_sortedDesc (sortedDesc_take k (sortedDesc_drop j0 (strictDesc_to_sortedDesc hv.hA_sd)))
  by_cases hj0 : j = 0
  · subst hj0; simp only [beq_self_eq_true, ↓reduceIte]
    let lo := (A.drop r).reverse.map (· + 1)
    let hi := ((A.drop 1).take (r - 1)).reverse
    have hlo_hi : ∀ x ∈ lo, ∀ y ∈ hi, x ≤ y := by
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      rw [List.mem_reverse] at hu hy
      have hgt := drop_take_lt_drop hv.hA_sd 1 (r - 1) y hy u (by rw [show 1 + (r - 1) = r by omega]; exact hu)
      omega
    have hmid_asc : SortedAsc (lo ++ hi) := sortedAsc_append (hlo_asc r) (hhi_asc 1 (r - 1)) hlo_hi
    have hP_asc : SortedAsc (List.replicate a1 1 ++ (lo ++ hi)) := by
      refine sortedAsc_append (sortedAsc_replicate a1 1) hmid_asc ?_
      intro x hx y hy
      rw [List.mem_replicate] at hx
      rcases List.mem_append.mp hy with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, _, rfl⟩; omega
      · rw [List.mem_reverse] at h2
        have := hv.hA_pos y (List.mem_of_mem_drop (List.mem_of_mem_take h2)); omega
    rw [List.append_assoc (List.replicate a1 1)]
    refine hconsB (List.replicate a1 1 ++ (lo ++ hi)) hP_asc ?_ ?_ ?_ ?_
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_replicate] at h1; omega
      · rcases List.mem_append.mp h2 with h3 | h4
        · rcases List.mem_map.mp h3 with ⟨u, _, rfl⟩; omega
        · rw [List.mem_reverse] at h4
          exact hv.hA_pos x (List.mem_of_mem_drop (List.mem_of_mem_take h4))
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_replicate] at h1; omega
      · rcases List.mem_append.mp h2 with h3 | h4
        · rcases List.mem_map.mp h3 with ⟨u, hu, rfl⟩
          rw [List.mem_reverse] at hu
          have hlt := mem_drop_lt hv.hA_sd 0 r (by omega) (by omega) u hu
          simp at hlt; omega
        · rw [List.mem_reverse] at h4
          have hlt := mem_drop_take_lt hv.hA_sd 0 1 (r - 1) (by omega) (by omega) x h4
          simp at hlt; omega
    · have hsp := sum_drop_split A 1 (r - 1)
      have h1r : 1 + (r - 1) = r := by omega
      rw [h1r] at hsp
      simp only [lo, hi, List.sum_append, sum_replicate_nat, sum_map_succ, List.sum_reverse,
        List.length_reverse, List.length_drop]
      omega
    · simp only [List.length_append, List.length_replicate]; omega
  · simp only [beq_iff_eq, hj0, ↓reduceIte]
    by_cases hj1 : j = 1
    · subst hj1; simp only [↓reduceIte]
      let lo := (A.drop r).reverse.map (· + 1)
      let hi := ((A.drop 2).take (r - 2)).reverse
      have hlo_hi : ∀ x ∈ lo, ∀ y ∈ hi, x ≤ y := by
        intro x hx y hy
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        rw [List.mem_reverse] at hu hy
        have hgt := drop_take_lt_drop hv.hA_sd 2 (r - 2) y hy u (by rw [show 2 + (r - 2) = r by omega]; exact hu)
        omega
      have hlo_le : ∀ x ∈ lo, x ≤ a1 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        rw [List.mem_reverse] at hu
        have hlt := mem_drop_lt hv.hA_sd 0 r (by omega) (by omega) u hu
        simp at hlt; omega
      have hhi_le : ∀ x ∈ hi, x ≤ a1 := by
        intro x hx
        rw [List.mem_reverse] at hx
        have hlt := mem_drop_take_lt hv.hA_sd 0 2 (r - 2) (by omega) (by omega) x hx
        simp at hlt; omega
      have hmid_asc : SortedAsc (lo ++ hi ++ [a1]) :=
        sortedAsc_append (sortedAsc_append (hlo_asc r) (hhi_asc 2 (r - 2)) hlo_hi) trivial
          (fun x hx y hy => by
            rw [List.mem_singleton] at hy; subst hy
            rcases List.mem_append.mp hx with h1 | h2
            · exact hlo_le x h1
            · exact hhi_le x h2)
      have hP_asc : SortedAsc (List.replicate a2 1 ++ (lo ++ hi ++ [a1])) := by
        refine sortedAsc_append (sortedAsc_replicate a2 1) hmid_asc ?_
        intro x hx y hy
        rw [List.mem_replicate] at hx
        rcases List.mem_append.mp hy with h1 | h2
        · rcases List.mem_append.mp h1 with h3 | h4
          · rcases List.mem_map.mp h3 with ⟨u, _, rfl⟩; omega
          · rw [List.mem_reverse] at h4
            have := hv.hA_pos y (List.mem_of_mem_drop (List.mem_of_mem_take h4)); omega
        · rw [List.mem_singleton] at h2; omega
      have hassoc : List.replicate a2 1 ++ lo ++ hi ++ [a1] ++ B =
          (List.replicate a2 1 ++ (lo ++ hi ++ [a1])) ++ B := by simp [List.append_assoc]
      rw [hassoc]
      refine hconsB (List.replicate a2 1 ++ (lo ++ hi ++ [a1])) hP_asc ?_ ?_ ?_ ?_
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rw [List.mem_replicate] at h1; omega
        · rcases List.mem_append.mp h2 with h3 | h4
          · rcases List.mem_append.mp h3 with h5 | h6
            · rcases List.mem_map.mp h5 with ⟨u, _, rfl⟩; omega
            · rw [List.mem_reverse] at h6
              exact hv.hA_pos x (List.mem_of_mem_drop (List.mem_of_mem_take h6))
          · rw [List.mem_singleton] at h4; omega
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rw [List.mem_replicate] at h1; omega
        · rcases List.mem_append.mp h2 with h3 | h4
          · rcases List.mem_append.mp h3 with h5 | h6
            · exact hlo_le x h5
            · exact hhi_le x h6
          · rw [List.mem_singleton] at h4; omega
      · have hsp := sum_drop_split A 2 (r - 2)
        have h2r : 2 + (r - 2) = r := by omega
        rw [h2r] at hsp
        simp only [lo, hi, List.sum_append, sum_replicate_nat, sum_map_succ, List.sum_reverse,
          List.length_reverse, List.length_drop, List.sum_cons, List.sum_nil]
        omega
      · simp only [List.length_append, List.length_replicate]; omega
    · simp only [hj1, ↓reduceIte]
      by_cases hj2 : j = 2
      · subst hj2; simp only [↓reduceIte]
        let lo := (A.drop (r + 1)).reverse.map (· + 1)
        let hi := ((A.drop 2).take (r - 1)).reverse
        have hlo_ge2 : ∀ x ∈ lo, x ≥ 2 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          rw [List.mem_reverse] at hu
          have := hv.hA_pos u (List.mem_of_mem_drop hu); omega
        have hhi_ge2 : ∀ x ∈ hi, x ≥ 2 := by
          intro x hx
          rw [List.mem_reverse] at hx
          -- Every element of (A.drop 2).take (r - 1) is > A[r + 1] ≥ 1, so ≥ 2!
          have hne : (A.drop (r + 1)).length > 0 := by rw [List.length_drop]; omega
          have hy := drop_take_lt_drop hv.hA_sd 2 (r - 1) x hx ((A.drop (r + 1))[0]'hne)
            (by rw [show 2 + (r - 1) = r + 1 by omega]; exact List.getElem_mem hne)
          have hpos := hv.hA_pos _ (List.mem_of_mem_drop (List.getElem_mem hne))
          omega
        have hlo_le : ∀ x ∈ lo, x ≤ a2 - 1 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          rw [List.mem_reverse] at hu
          have hlt := mem_drop_lt hv.hA_sd 2 (r + 1) (by omega) (by omega) u hu
          have ha23 : a2 > a3 := hv.hA_sd.2.1
          simp at hlt; omega
        have hhi_le : ∀ x ∈ hi, x ≤ a2 - 1 := by
          intro x hx
          rw [List.mem_reverse] at hx
          have hlt := mem_drop_take_lt hv.hA_sd 1 2 (r - 1) (by omega) (by omega) x hx
          simp at hlt; omega
        have hlo_hi : ∀ x ∈ lo, ∀ y ∈ hi, x ≤ y := by
          intro x hx y hy
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          rw [List.mem_reverse] at hu hy
          have hgt := drop_take_lt_drop hv.hA_sd 2 (r - 1) y hy u (by rw [show 2 + (r - 1) = r + 1 by omega]; exact hu)
          omega
        have hmid1 : SortedAsc ([2, 2] ++ (lo ++ hi)) :=
          sortedAsc_append ⟨Nat.le_refl 2, trivial⟩ (sortedAsc_append (hlo_asc (r + 1)) (hhi_asc 2 (r - 1)) hlo_hi)
            (fun x hx y hy => by
              simp at hx; subst hx
              rcases List.mem_append.mp hy with h1 | h2
              · exact hlo_ge2 y h1
              · exact hhi_ge2 y h2)
        have hmid2 : SortedAsc ([2, 2] ++ (lo ++ hi) ++ [a2 - 1]) :=
          sortedAsc_append hmid1 trivial (fun x hx y hy => by
            rw [List.mem_singleton] at hy; subst hy
            rcases List.mem_append.mp hx with h1 | h2
            · simp at h1; omega
            · rcases List.mem_append.mp h2 with h3 | h4
              · exact hlo_le x h3
              · exact hhi_le x h4)
        have hP_asc : SortedAsc (List.replicate (a1 - 2) 1 ++ ([2, 2] ++ (lo ++ hi) ++ [a2 - 1])) :=
          sortedAsc_append (sortedAsc_replicate (a1 - 2) 1) hmid2 (fun x hx y hy => by
            rw [List.mem_replicate] at hx
            rcases List.mem_append.mp hy with h1 | h2
            · rcases List.mem_append.mp h1 with h3 | h4
              · simp at h3; omega
              · rcases List.mem_append.mp h4 with h5 | h6
                · have := hlo_ge2 y h5; omega
                · have := hhi_ge2 y h6; omega
            · rw [List.mem_singleton] at h2; omega)
        have hassoc : List.replicate (a1 - 2) 1 ++ [2, 2] ++ lo ++ hi ++ [a2 - 1] ++ B =
            (List.replicate (a1 - 2) 1 ++ ([2, 2] ++ (lo ++ hi) ++ [a2 - 1])) ++ B := by
          simp only [List.append_assoc]
        rw [hassoc]
        refine hconsB (List.replicate (a1 - 2) 1 ++ ([2, 2] ++ (lo ++ hi) ++ [a2 - 1])) hP_asc ?_ ?_ ?_ ?_
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · rw [List.mem_replicate] at h1; omega
          · rcases List.mem_append.mp h2 with h3 | h4
            · rcases List.mem_append.mp h3 with h5 | h6
              · simp at h5; omega
              · rcases List.mem_append.mp h6 with h7 | h8
                · have := hlo_ge2 x h7; omega
                · have := hhi_ge2 x h8; omega
            · rw [List.mem_singleton] at h4; omega
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · rw [List.mem_replicate] at h1; omega
          · rcases List.mem_append.mp h2 with h3 | h4
            · rcases List.mem_append.mp h3 with h5 | h6
              · simp at h5; omega
              · rcases List.mem_append.mp h6 with h7 | h8
                · have := hlo_le x h7; omega
                · have := hhi_le x h8; omega
            · rw [List.mem_singleton] at h4; omega
        · have hsp := sum_drop_split A 2 (r - 1)
          have h2r : 2 + (r - 1) = r + 1 := by omega
          rw [h2r] at hsp
          simp only [lo, hi, List.sum_append, sum_replicate_nat, sum_map_succ, List.sum_reverse,
            List.length_reverse, List.length_drop, List.sum_cons, List.sum_nil]
          omega
        · simp only [List.length_append, List.length_cons]; omega
      · simp only [hj2, ↓reduceIte]
        by_cases hr3 : (a1 :: a2 :: a3 :: t3).length / 2 ≥ 3
        · have hr3' : (a1 :: a2 :: a3 :: t3).length / 2 ≥ 3 := hr3
          simp only [hr3', ↓reduceIte]
          have hr3' : r ≥ 3 := hr3
          let lo := (A.drop (r + 2)).reverse.map (· + 1)
          let hi := ((A.drop 2).take r).reverse
          have hlo_ge2 : ∀ x ∈ lo, x ≥ 2 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
            rw [List.mem_reverse] at hu
            have := hv.hA_pos u (List.mem_of_mem_drop hu); omega
          have hhi_ge2 : ∀ x ∈ hi, x ≥ 2 := by
            intro x hx
            rw [List.mem_reverse] at hx
            have hne : (A.drop (r + 2)).length > 0 := by rw [List.length_drop]; omega
            have hy := drop_take_lt_drop hv.hA_sd 2 r x hx ((A.drop (r + 2))[0]'hne)
              (by rw [show 2 + r = r + 2 by omega]; exact List.getElem_mem hne)
            have hpos := hv.hA_pos _ (List.mem_of_mem_drop (List.getElem_mem hne))
            omega
          have hlo_le : ∀ x ∈ lo, x ≤ a2 - 1 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
            rw [List.mem_reverse] at hu
            have hlt := mem_drop_lt hv.hA_sd 2 (r + 2) (by omega) (by omega) u hu
            have ha23 : a2 > a3 := hv.hA_sd.2.1
            simp at hlt; omega
          have hhi_le : ∀ x ∈ hi, x ≤ a2 - 1 := by
            intro x hx
            rw [List.mem_reverse] at hx
            have hlt := mem_drop_take_lt hv.hA_sd 1 2 r (by omega) (by omega) x hx
            simp at hlt; omega
          have hlo_hi : ∀ x ∈ lo, ∀ y ∈ hi, x ≤ y := by
            intro x hx y hy
            rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
            rw [List.mem_reverse] at hu hy
            have hgt := drop_take_lt_drop hv.hA_sd 2 r y hy u (by rw [show 2 + r = r + 2 by omega]; exact hu)
            omega
          have hmid1 : SortedAsc ([2, 2] ++ (lo ++ hi)) :=
            sortedAsc_append ⟨Nat.le_refl 2, trivial⟩ (sortedAsc_append (hlo_asc (r + 2)) (hhi_asc 2 r) hlo_hi)
              (fun x hx y hy => by
                simp at hx; subst hx
                rcases List.mem_append.mp hy with h1 | h2
                · exact hlo_ge2 y h1
                · exact hhi_ge2 y h2)
          have hmid2 : SortedAsc ([2, 2] ++ (lo ++ hi) ++ [a1 - 1]) :=
            sortedAsc_append hmid1 trivial (fun x hx y hy => by
              rw [List.mem_singleton] at hy; subst hy
              rcases List.mem_append.mp hx with h1 | h2
              · simp at h1; omega
              · rcases List.mem_append.mp h2 with h3 | h4
                · have := hlo_le x h3; omega
                · have := hhi_le x h4; omega)
          have hP_asc : SortedAsc (List.replicate (a2 - 1) 1 ++ ([2, 2] ++ (lo ++ hi) ++ [a1 - 1])) :=
            sortedAsc_append (sortedAsc_replicate (a2 - 1) 1) hmid2 (fun x hx y hy => by
              rw [List.mem_replicate] at hx
              rcases List.mem_append.mp hy with h1 | h2
              · rcases List.mem_append.mp h1 with h3 | h4
                · simp at h3; omega
                · rcases List.mem_append.mp h4 with h5 | h6
                  · have := hlo_ge2 y h5; omega
                  · have := hhi_ge2 y h6; omega
              · rw [List.mem_singleton] at h2; omega)
          have hassoc : List.replicate (a2 - 1) 1 ++ [2, 2] ++ lo ++ hi ++ [a1 - 1] ++ B =
              (List.replicate (a2 - 1) 1 ++ ([2, 2] ++ (lo ++ hi) ++ [a1 - 1])) ++ B := by
            simp only [List.append_assoc]
          rw [hassoc]
          refine hconsB (List.replicate (a2 - 1) 1 ++ ([2, 2] ++ (lo ++ hi) ++ [a1 - 1])) hP_asc ?_ ?_ ?_ ?_
          · intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · rw [List.mem_replicate] at h1; omega
            · rcases List.mem_append.mp h2 with h3 | h4
              · rcases List.mem_append.mp h3 with h5 | h6
                · simp at h5; omega
                · rcases List.mem_append.mp h6 with h7 | h8
                  · have := hlo_ge2 x h7; omega
                  · have := hhi_ge2 x h8; omega
              · rw [List.mem_singleton] at h4; omega
          · intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · rw [List.mem_replicate] at h1; omega
            · rcases List.mem_append.mp h2 with h3 | h4
              · rcases List.mem_append.mp h3 with h5 | h6
                · simp at h5; omega
                · rcases List.mem_append.mp h6 with h7 | h8
                  · have := hlo_le x h7; omega
                  · have := hhi_le x h8; omega
              · rw [List.mem_singleton] at h4; omega
          · have hsp := sum_drop_split A 2 r
            have h2r : 2 + r = r + 2 := by omega
            rw [h2r] at hsp
            simp only [lo, hi, List.sum_append, sum_replicate_nat, sum_map_succ, List.sum_reverse,
              List.length_reverse, List.length_drop, List.sum_cons, List.sum_nil]
            omega
          · simp only [List.length_append, List.length_cons]; omega
        · simp only [hr3, ↓reduceIte]
          have hr2 : r = 2 := by change (a1 :: a2 :: a3 :: t3).length / 2 = 2; have : r ≥ 2 := hr_ge2; change (a1 :: a2 :: a3 :: t3).length / 2 ≥ 2 at this; omega
          have ht3_len : t3.length = 1 := by
            simp only [A, List.length_cons] at hlenA; omega
          rcases t3 with _ | ⟨a4, _ | _⟩
          · simp at ht3_len
          · have ha23 : a2 > a3 := hv.hA_sd.2.1
            have ha34 : a3 > a4 := hv.hA_sd.2.2.1
            have ha4_pos : a4 ≥ 1 := hv.hA_pos a4 (by simp)
            have hsum4 : B.sum + a1 + a2 + a3 + a4 + 2 = m := by
              simp only [A, hr2, List.sum_cons, List.sum_nil] at hsum; omega
            by_cases hgap : a1 ≥ a2 + 2
            · simp only [hgap, ↓reduceIte]
              have hP_asc : SortedAsc (List.replicate (a2 - 1) 1 ++ [2, 2, a4 + 1, a3, a1 - 2]) :=
                sortedAsc_append (sortedAsc_replicate (a2 - 1) 1)
                  ⟨Nat.le_refl 2, by omega, by omega, by omega, trivial⟩
                  (fun x hx y hy => by rw [List.mem_replicate] at hx; simp at hy; omega)
              refine hconsB (List.replicate (a2 - 1) 1 ++ [2, 2, a4 + 1, a3, a1 - 2]) hP_asc ?_ ?_ ?_ ?_
              · intro x hx
                rcases List.mem_append.mp hx with h1 | h2
                · rw [List.mem_replicate] at h1; omega
                · simp at h2; omega
              · intro x hx
                rcases List.mem_append.mp hx with h1 | h2
                · rw [List.mem_replicate] at h1; omega
                · simp at h2; omega
              · simp; omega
              · simp
            · simp only [hgap, ↓reduceIte]
              by_cases ha25 : a2 ≥ 5
              · simp only [ha25, ↓reduceIte]
                have hP_asc : SortedAsc ([1] ++ List.replicate (a2 - 1) 2 ++ [a4 + 2, a3 + 2]) :=
                  sortedAsc_append
                    (sortedAsc_append trivial (sortedAsc_replicate (a2 - 1) 2)
                      (fun x hx y hy => by rw [List.mem_singleton] at hx; rw [List.mem_replicate] at hy; omega))
                    ⟨by omega, trivial⟩
                    (fun x hx y hy => by
                      simp at hy
                      rcases List.mem_append.mp hx with h1 | h2
                      · rw [List.mem_singleton] at h1; omega
                      · rw [List.mem_replicate] at h2; omega)
                refine hconsB ([1] ++ List.replicate (a2 - 1) 2 ++ [a4 + 2, a3 + 2]) hP_asc ?_ ?_ ?_ ?_
                · intro x hx
                  rcases List.mem_append.mp hx with h1 | h2
                  · rcases List.mem_append.mp h1 with h3 | h4
                    · rw [List.mem_singleton] at h3; omega
                    · rw [List.mem_replicate] at h4; omega
                  · simp at h2; omega
                · intro x hx
                  rcases List.mem_append.mp hx with h1 | h2
                  · rcases List.mem_append.mp h1 with h3 | h4
                    · rw [List.mem_singleton] at h3; omega
                    · rw [List.mem_replicate] at h4; omega
                  · simp at h2; omega
                · simp; omega
                · simp
              · simp only [ha25, ↓reduceIte]
                by_cases ha24 : a2 = 4
                · subst ha24; simp only [↓reduceIte]
                  by_cases h21 : a3 = 2 ∧ a4 = 1
                  · rcases h21 with ⟨rfl, rfl⟩; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                    exact hconsB (List.replicate 7 2) (sortedAsc_replicate 7 2)
                      (fun x hx => by rw [List.mem_replicate] at hx; omega)
                      (fun x hx => by rw [List.mem_replicate] at hx; omega)
                      (by simp; omega) (by simp)
                  · have hf1 : ((a3 == 2) && (a4 == 1)) = false := by
                      cases h1 : a3 == 2 <;> cases h2 : a4 == 1 <;> simp_all
                    simp only [hf1, Bool.false_eq_true, ↓reduceIte]
                    by_cases h31 : a3 = 3 ∧ a4 = 1
                    · rcases h31 with ⟨rfl, rfl⟩; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                      have hP_asc : SortedAsc (List.replicate 6 2 ++ [3]) :=
                        sortedAsc_append (sortedAsc_replicate 6 2) trivial
                          (fun x hx y hy => by rw [List.mem_replicate] at hx; rw [List.mem_singleton] at hy; omega)
                      exact hconsB (List.replicate 6 2 ++ [3]) hP_asc
                        (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; rw [List.mem_replicate] at h1; omega; rw [List.mem_singleton] at h2; omega)
                        (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; rw [List.mem_replicate] at h1; omega; rw [List.mem_singleton] at h2; omega)
                        (by simp; omega) (by simp)
                    · have hf2 : ((a3 == 3) && (a4 == 1)) = false := by
                        cases h1 : a3 == 3 <;> cases h2 : a4 == 1 <;> simp_all
                      simp only [hf2, Bool.false_eq_true, ↓reduceIte]
                      have : a3 = 3 ∧ a4 = 2 := by omega
                      have hP_asc : SortedAsc (List.replicate 6 2 ++ [4]) :=
                        sortedAsc_append (sortedAsc_replicate 6 2) trivial
                          (fun x hx y hy => by rw [List.mem_replicate] at hx; rw [List.mem_singleton] at hy; omega)
                      exact hconsB (List.replicate 6 2 ++ [4]) hP_asc
                        (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; rw [List.mem_replicate] at h1; omega; rw [List.mem_singleton] at h2; omega)
                        (fun x hx => by rcases List.mem_append.mp hx with h1 | h2; rw [List.mem_replicate] at h1; omega; rw [List.mem_singleton] at h2; omega)
                        (by simp; omega) (by simp)
                · simp only [ha24, ↓reduceIte]
                  have : a1 = 4 ∧ a2 = 3 ∧ a3 = 2 ∧ a4 = 1 := by omega
                  exact hconsB (List.replicate 6 2) (sortedAsc_replicate 6 2)
                    (fun x hx => by rw [List.mem_replicate] at hx; omega)
                    (fun x hx => by rw [List.mem_replicate] at hx; omega)
                    (by simp; omega) (by simp)
          · simp at ht3_len

theorem phi_valid {m j : Nat} {B A : List Nat} (hv : ValidBA m B A) (hj : j < 4) :
    IsPartition m (phi j B A).reverse ∧ (phi j B A).reverse ≠ [m] := by
  have hcore : SortedAsc (phi j B A) ∧ (∀ x ∈ phi j B A, x ≥ 1) ∧
      (phi j B A).sum = m ∧ (phi j B A).length ≥ 2 := by
    cases A with
    | nil => have := hv.hA_ne; simp at this
    | cons a1 t1 =>
      cases t1 with
      | nil => have := hv.hA_ne; simp at this
      | cons a2 rest =>
        cases rest with
        | nil => exact phi_valid_r1 hv hj
        | cons a3 t3 => exact phi_valid_rge2 hv hj
  refine ⟨⟨sortedDesc_reverse_of_sortedAsc hcore.1,
    fun x hx => hcore.2.1 x (List.mem_reverse.mp hx),
    by rw [List.sum_reverse]; exact hcore.2.2.1⟩, ?_⟩
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_reverse, List.length_cons, List.length_nil] at hlen
  omega


theorem drop_replicate_append (k v : Nat) (R : List Nat) :
    (List.replicate k v ++ R).drop k = R := by
  have h := @List.drop_left Nat (List.replicate k v) R
  rwa [List.length_replicate] at h

theorem countLeading_head_ne {v : Nat} {R : List Nat} (h : ∀ x ∈ R, x ≠ v) :
    countLeading v R = 0 := by
  cases R with
  | nil => rfl
  | cons x xs =>
    have hx : x ≠ v := h x (by simp)
    simp [countLeading, hx]

theorem countLe_head_gt {k : Nat} {R : List Nat} (h : ∀ x ∈ R, x > k) :
    countLe k R = 0 := by
  cases R with
  | nil => rfl
  | cons x xs =>
    have hx : x > k := h x (by simp)
    have hnot : ¬ (x ≤ k) := by omega
    simp [countLe, hnot]

theorem countLeading_cons_eq (v : Nat) (xs : List Nat) :
    countLeading v (v :: xs) = 1 + countLeading v xs := by
  simp [countLeading]

theorem countLeading_cons_ne {v x : Nat} (xs : List Nat) (h : x ≠ v) :
    countLeading v (x :: xs) = 0 := by
  simp [countLeading, h]

theorem countLe_cons_le {k x : Nat} (xs : List Nat) (h : x ≤ k) :
    countLe k (x :: xs) = 1 + countLe k xs := by
  simp [countLe, h]

theorem countLe_cons_gt {k x : Nat} (xs : List Nat) (h : x > k) :
    countLe k (x :: xs) = 0 := by
  have hnot : ¬ (x ≤ k) := by omega
  simp [countLe, hnot]

theorem phiInv_phi_r1 {m j a1 a2 : Nat} {B : List Nat}
    (hv : ValidBA m B [a1, a2]) (hj : j < 4) :
    phiInv (phi j B [a1, a2]) = some (j, B, [a1, a2]) := by
  have ha12 : a1 > a2 := hv.hA_sd.1
  have ha2_pos : a2 ≥ 1 := hv.hA_pos a2 (by simp)
  have hB_gt : ∀ b ∈ B, b > a1 := fun b hb => hv.hBA_sep b hb a1 (by simp)
  have hB_ne1 : ∀ b ∈ B, b ≠ 1 := fun b hb => by have := hB_gt b hb; omega
  have hB_ne2 : ∀ b ∈ B, b ≠ 2 := fun b hb => by have := hB_gt b hb; omega
  have hB_asc := hv.hB_asc
  unfold phi
  by_cases hj0 : j = 0
  · subst hj0; simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    unfold phiInv
    have hc1 : countLeading 1 ((a2 + 1) :: a1 :: B) = 0 :=
      countLeading_cons_ne _ (by omega)
    have hc2 : countLeading 2 ((a2 + 1) :: a1 :: B) ≤ 2 := by
      by_cases h2 : a2 + 1 = 2
      · by_cases ha1 : a1 = 2
        · subst ha1
          rw [h2, countLeading_cons_eq, countLeading_cons_eq, countLeading_head_ne hB_ne2]; omega
        · rw [h2, countLeading_cons_eq, countLeading_cons_ne _ ha1]; omega
      · rw [countLeading_cons_ne _ h2]; omega
    have h3 : (countLeading 2 ((a2 + 1) :: a1 :: B) == 3) = false := by simp; omega
    have h4 : (countLeading 2 ((a2 + 1) :: a1 :: B) == 4) = false := by simp; omega
    have h5 : (countLeading 2 ((a2 + 1) :: a1 :: B) == 5) = false := by simp; omega
    have h6 : (countLeading 2 ((a2 + 1) :: a1 :: B) == 6) = false := by simp; omega
    have h7 : (countLeading 2 ((a2 + 1) :: a1 :: B) == 7) = false := by simp; omega
    simp [hc1, h3, h4, h5, h6, h7]
  · simp only [beq_iff_eq, hj0, ↓reduceIte]
    by_cases hj1 : j = 1
    · subst hj1; simp only [↓reduceIte]
      unfold phiInv
      have hc1 : countLeading 1 (List.replicate (a2 + 1) 1 ++ [a1] ++ B) = a2 + 1 := by
        rw [List.append_assoc]
        exact countLeading_replicate_append 1 (a2 + 1) ([a1] ++ B) (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · rw [List.mem_singleton] at h1; omega
          · exact hB_ne1 x h2)
      have hge2 : (List.replicate (a2 + 1) 1 ++ [a1] ++ B).drop (a2 + 1) = a1 :: B := by
        rw [List.append_assoc, drop_replicate_append]; rfl
      simp only [hc1, hge2]
      have hc1_ne0 : (a2 + 1 == 0) = false := by simp
      have hc1_ne1 : (a2 + 1 == 1) = false := by simp; omega
      simp only [hc1_ne0, hc1_ne1, Bool.false_eq_true, ↓reduceIte]
      have hB_gt_c1 : ∀ b ∈ B, b > a2 + 1 := fun b hb => by have := hB_gt b hb; omega
      cases B with
      | nil =>
        by_cases heq : a1 = a2 + 1
        · subst heq
          have hm : countLe (a2 + 1) [a2 + 1] = 1 := by simp [countLe]
          simp [hm]
        · have hm : countLe (a2 + 1) [a1] = 0 := countLe_cons_gt [] (by omega)
          simp [hm]
      | cons b0 Brest =>
        have ha1_ne_b0 : (a1 == b0) = false := by
          have := hB_gt b0 (by simp); simp; omega
        simp only [ha1_ne_b0, Bool.false_eq_true, ↓reduceIte]
        by_cases heq : a1 = a2 + 1
        · subst heq
          have hm : countLe (a2 + 1) ((a2 + 1) :: b0 :: Brest) = 1 := by
            rw [countLe_cons_le _ (Nat.le_refl _), countLe_head_gt hB_gt_c1]
          simp [hm]
        · have hm : countLe (a2 + 1) (a1 :: b0 :: Brest) = 0 :=
            countLe_cons_gt _ (by omega)
          simp [hm]
    · simp only [hj1, ↓reduceIte]
      by_cases h21 : a1 = 2 ∧ a2 = 1
      · rcases h21 with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        cases B with
        | nil =>
          by_cases hj2 : j = 2
          · subst hj2; simp [phiInv, countLeading]
          · have hj3 : j = 3 := by omega
            subst hj3; simp [phiInv, countLeading]
        | cons b0 Brest =>
          have hb0_ge3 : b0 ≥ 3 := by have := hB_gt b0 (by simp); omega
          have hBrest_ge : ∀ x ∈ Brest, b0 ≤ x := sortedAsc_head_le hB_asc
          have hBr_ne1 : ∀ x ∈ Brest, x ≠ 1 := fun x hx => by have := hBrest_ge x hx; omega
          have hBr_ne2 : ∀ x ∈ Brest, x ≠ 2 := fun x hx => by have := hBrest_ge x hx; omega
          by_cases hj2 : j = 2
          · subst hj2; simp only [↓reduceIte]
            by_cases hb3 : b0 = 3
            · subst hb3; simp only [↓reduceIte]
              cases Brest with
              | nil =>
                simp [phiInv, countLeading, countLe]
              | cons b1 B2 =>
                cases B2 with
                | nil =>
                  have hmatch1 : (match [b1] with
                    | 3 :: 3 :: B3 => [1, 3, 3, 3, 3] ++ B3
                    | _ => [1, 1, 1, 2, 2] ++ [b1]) = [1, 1, 1, 2, 2, b1] := by
                    cases b1 with
                    | zero => rfl
                    | succ n1 => cases n1 with
                      | zero => rfl
                      | succ n2 => cases n2 with
                        | zero => rfl
                        | succ n3 => cases n3 <;> rfl
                  rw [hmatch1]
                  have hb1_ge3 : b1 ≥ 3 := hBrest_ge b1 (by simp)
                  unfold phiInv
                  have hc1 : countLeading 1 [1, 1, 1, 2, 2, b1] = 3 := by simp [countLeading]
                  have hm : countLe 3 [2, 2, b1] ≤ 3 := by
                    by_cases hb13 : b1 ≤ 3 <;> simp [countLe, hb13]
                  have hm_not4 : ¬ (countLe 3 [2, 2, b1] ≥ 4) := by omega
                  simp only [hc1, List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte, hm_not4]
                  cases b1 with
                  | zero => rfl
                  | succ n1 => cases n1 with
                    | zero => rfl
                    | succ n2 => cases n2 with
                      | zero => rfl
                      | succ n3 => cases n3 <;> rfl
                | cons b2 B3 =>
                  by_cases h33 : b1 = 3 ∧ b2 = 3
                  · rcases h33 with ⟨rfl, rfl⟩
                    simp only [List.cons_append, List.nil_append]
                    unfold phiInv
                    have hc1 : countLeading 1 (1 :: 3 :: 3 :: 3 :: 3 :: B3) = 1 := by simp [countLeading]
                    have hc2 : countLeading 2 (3 :: 3 :: 3 :: 3 :: B3) = 0 := by simp [countLeading]
                    simp [hc1, hc2]
                  · have hmatch : (match b1 :: b2 :: B3 with
                      | 3 :: 3 :: B3 => [1, 3, 3, 3, 3] ++ B3
                      | _ => [1, 1, 1, 2, 2] ++ b1 :: b2 :: B3) = [1, 1, 1, 2, 2] ++ b1 :: b2 :: B3 := by
                      cases b1 with
                      | zero => rfl
                      | succ n1 => cases n1 with
                        | zero => rfl
                        | succ n2 => cases n2 with
                          | zero => rfl
                          | succ n3 => cases n3 with
                            | zero =>
                              cases b2 with
                              | zero => rfl
                              | succ m1 => cases m1 with
                                | zero => rfl
                                | succ m2 => cases m2 with
                                  | zero => rfl
                                  | succ m3 => cases m3 with
                                    | zero => exfalso; exact h33 ⟨rfl, rfl⟩
                                    | succ _ => rfl
                            | succ _ => rfl
                    rw [hmatch]
                    simp only [List.cons_append, List.nil_append]
                    have hb1_ge3 : b1 ≥ 3 := hBrest_ge b1 (by simp)
                    have hb2_ge : b2 ≥ b1 := hB_asc.2.1
                    have hb2_gt3 : b2 > 3 := by omega
                    unfold phiInv
                    have hc1 : countLeading 1 (1 :: 1 :: 1 :: 2 :: 2 :: b1 :: b2 :: B3) = 3 := by simp [countLeading]
                    have hm : countLe 3 (2 :: 2 :: b1 :: b2 :: B3) ≤ 3 := by
                      rw [countLe_cons_le _ (by omega), countLe_cons_le _ (by omega)]
                      by_cases hb13 : b1 ≤ 3
                      · rw [countLe_cons_le _ hb13, countLe_cons_gt _ hb2_gt3]; omega
                      · rw [countLe_cons_gt _ (by omega)]; omega
                    have hm_not4 : ¬ (countLe 3 (2 :: 2 :: b1 :: b2 :: B3) ≥ 4) := by omega
                    simp only [hc1, List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte, hm_not4]
                    cases b1 with
                    | zero => rfl
                    | succ n1 => cases n1 with
                      | zero => rfl
                      | succ n2 => cases n2 with
                        | zero => rfl
                        | succ n3 => cases n3 <;> rfl
            · simp only [hb3, ↓reduceIte]
              by_cases hodd : b0 % 2 = 1
              · simp only [hodd, ↓reduceIte, List.cons_append, List.nil_append]
                have hb0_ge5 : b0 ≥ 5 := by omega
                have hk_ge3 : (b0 + 1) / 2 ≥ 3 := by omega
                have hBr_gt3 : ∀ x ∈ Brest, x > 3 := fun x hx => by have := hBrest_ge x hx; omega
                unfold phiInv
                have hc1 : countLeading 1 (1 :: 1 :: 1 :: ((b0 + 1) / 2) :: ((b0 + 1) / 2) :: Brest) = 3 := by
                  simp [countLeading, show (b0 + 1) / 2 ≠ 1 by omega]
                have hm : countLe 3 (((b0 + 1) / 2) :: ((b0 + 1) / 2) :: Brest) ≤ 2 := by
                  by_cases hk3 : (b0 + 1) / 2 ≤ 3
                  · rw [countLe_cons_le _ hk3, countLe_cons_le _ hk3, countLe_head_gt hBr_gt3]; omega
                  · rw [countLe_cons_gt _ (by omega)]; omega
                have hm_not4 : ¬ (countLe 3 (((b0 + 1) / 2) :: ((b0 + 1) / 2) :: Brest) ≥ 4) := by omega
                have hk_ne2 : ((b0 + 1) / 2 == 2) = false := by simp; omega
                have hk_eq : 2 * ((b0 + 1) / 2) - 1 = b0 := by omega
                simp only [hc1, List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte, hm_not4]
                cases Brest with
                | nil => simp [hk_ne2, hk_eq]
                | cons b1 B2 =>
                  have hb1_ne3 : b1 ≠ 3 := by have := hBrest_ge b1 (by simp); omega
                  cases b1 with
                  | zero => simp [hk_ne2, hk_eq]
                  | succ n1 => cases n1 with
                    | zero => simp [hk_ne2, hk_eq]
                    | succ n2 => cases n2 with
                      | zero => simp [hk_ne2, hk_eq]
                      | succ n3 => cases n3 with
                        | zero => exfalso; exact hb1_ne3 rfl
                        | succ _ => simp [hk_ne2, hk_eq]
              · simp only [hodd, ↓reduceIte]
                by_cases hb4 : b0 = 4
                · subst hb4; simp only [↓reduceIte, List.cons_append, List.nil_append]
                  have hBr_gt2 : ∀ x ∈ Brest, x > 2 := fun x hx => by have := hBrest_ge x hx; omega
                  unfold phiInv
                  have hc1 : countLeading 1 (1 :: 1 :: 2 :: 2 :: 2 :: Brest) = 2 := by simp [countLeading]
                  have hc2 : countLeading 2 (2 :: 2 :: 2 :: Brest) = 3 := by
                    rw [countLeading_cons_eq, countLeading_cons_eq, countLeading_cons_eq, countLeading_head_ne hBr_ne2]
                  have hm : countLe 2 (2 :: 2 :: 2 :: Brest) = 3 := by
                    rw [countLe_cons_le _ (by omega), countLe_cons_le _ (by omega), countLe_cons_le _ (by omega), countLe_head_gt hBr_gt2]
                  simp [hc1, hc2, hm]
                · simp only [hb4, ↓reduceIte]
                  by_cases hb6 : b0 = 6
                  · subst hb6; simp only [↓reduceIte, List.cons_append, List.nil_append]
                    have hBr_ne3 : ∀ x ∈ Brest, x ≠ 3 := fun x hx => by have := hBrest_ge x hx; omega
                    unfold phiInv
                    have hc1 : countLeading 1 (1 :: 3 :: 3 :: 3 :: Brest) = 1 := by simp [countLeading]
                    have hc2 : countLeading 2 (3 :: 3 :: 3 :: Brest) = 0 := by simp [countLeading]
                    simp only [hc1, List.drop_succ_cons, List.drop_zero, hc2, beq_self_eq_true, ↓reduceIte]
                    cases Brest with
                    | nil => rfl
                    | cons b1 B2 =>
                      have hb1_ne3 : b1 ≠ 3 := hBr_ne3 b1 (by simp)
                      cases b1 with
                      | zero => rfl
                      | succ n1 => cases n1 with
                        | zero => rfl
                        | succ n2 => cases n2 with
                          | zero => rfl
                          | succ n3 => cases n3 with
                            | zero => exfalso; exact hb1_ne3 rfl
                            | succ _ => rfl
                  · simp only [hb6, ↓reduceIte]
                    have hb8 : b0 ≥ 8 := by omega
                    have hBr_gt6 : ∀ x ∈ Brest, x > 6 := fun x hx => by have := hBrest_ge x hx; omega
                    unfold phiInv
                    have hc1 : countLeading 1 (List.replicate 6 1 ++ [b0 / 2 - 1, b0 / 2 - 1] ++ Brest) = 6 := by
                      rw [List.append_assoc]
                      exact countLeading_replicate_append 1 6 _ (fun x hx => by
                        rcases List.mem_append.mp hx with h1 | h2
                        · simp at h1; omega
                        · exact hBr_ne1 x h2)
                    have hge2 : (List.replicate 6 1 ++ [b0 / 2 - 1, b0 / 2 - 1] ++ Brest).drop 6 =
                        (b0 / 2 - 1) :: (b0 / 2 - 1) :: Brest := by
                      rw [List.append_assoc, drop_replicate_append]; rfl
                    have hm : countLe 6 ((b0 / 2 - 1) :: (b0 / 2 - 1) :: Brest) ≤ 2 := by
                      by_cases hk6 : b0 / 2 - 1 ≤ 6
                      · rw [countLe_cons_le _ hk6, countLe_cons_le _ hk6, countLe_head_gt hBr_gt6]; omega
                      · rw [countLe_cons_gt _ (by omega)]; omega
                    have hm_not4 : ¬ (countLe 6 ((b0 / 2 - 1) :: (b0 / 2 - 1) :: Brest) ≥ 4) := by omega
                    simp only [hc1, hge2, beq_self_eq_true, ↓reduceIte, hm_not4]
                    simp; omega
          · simp only [hj2, ↓reduceIte]
            have hj3 : j = 3 := by omega
            subst hj3
            by_cases hodd : b0 % 2 = 1
            · simp only [hodd, ↓reduceIte, List.cons_append, List.nil_append]
              by_cases hb3 : b0 = 3
              · subst hb3
                unfold phiInv
                have hc1 : countLeading 1 (1 :: 2 :: ((3 + 1) / 2) :: ((3 + 1) / 2) :: Brest) = 1 := by simp [countLeading]
                have hc2 : countLeading 2 (2 :: 2 :: 2 :: Brest) = 3 := by
                  rw [countLeading_cons_eq, countLeading_cons_eq, countLeading_cons_eq, countLeading_head_ne hBr_ne2]
                simp [hc1, hc2]
              · have hb5 : b0 ≥ 5 := by omega
                have hk_ge3 : (b0 + 1) / 2 ≥ 3 := by omega
                unfold phiInv
                have hc1 : countLeading 1 (1 :: 2 :: ((b0 + 1) / 2) :: ((b0 + 1) / 2) :: Brest) = 1 := by simp [countLeading]
                have hc2 : countLeading 2 (2 :: ((b0 + 1) / 2) :: ((b0 + 1) / 2) :: Brest) = 1 := by
                  rw [countLeading_cons_eq, countLeading_cons_ne _ (by omega)]
                simp [hc1, hc2]; omega
            · simp only [hodd, ↓reduceIte]
              by_cases hb4 : b0 = 4
              · subst hb4; simp only [↓reduceIte, List.cons_append, List.nil_append]
                unfold phiInv
                have hc1 : countLeading 1 (2 :: 2 :: 2 :: 2 :: Brest) = 0 := by simp [countLeading]
                have hc2 : countLeading 2 (2 :: 2 :: 2 :: 2 :: Brest) = 4 := by
                  rw [countLeading_cons_eq, countLeading_cons_eq, countLeading_cons_eq, countLeading_cons_eq, countLeading_head_ne hBr_ne2]
                simp [hc1, hc2]
              · simp only [hb4, ↓reduceIte]
                by_cases hb6 : b0 = 6
                · subst hb6; simp only [↓reduceIte, List.cons_append, List.nil_append]
                  unfold phiInv
                  have hc1 : countLeading 1 (2 :: 2 :: 2 :: 2 :: 2 :: Brest) = 0 := by simp [countLeading]
                  have hc2 : countLeading 2 (2 :: 2 :: 2 :: 2 :: 2 :: Brest) = 5 := by
                    rw [countLeading_cons_eq, countLeading_cons_eq, countLeading_cons_eq, countLeading_cons_eq, countLeading_cons_eq, countLeading_head_ne hBr_ne2]
                  simp [hc1, hc2]
                · simp only [hb6, ↓reduceIte]
                  by_cases hb8 : b0 = 8
                  · subst hb8; simp only [↓reduceIte, List.cons_append, List.nil_append]
                    have hBr_gt3 : ∀ x ∈ Brest, x > 3 := fun x hx => by have := hBrest_ge x hx; omega
                    unfold phiInv
                    have hc1 : countLeading 1 (1 :: 1 :: 1 :: 3 :: 3 :: 3 :: Brest) = 3 := by simp [countLeading]
                    have hm : countLe 3 (3 :: 3 :: 3 :: Brest) = 3 := by
                      rw [countLe_cons_le _ (by omega), countLe_cons_le _ (by omega), countLe_cons_le _ (by omega), countLe_head_gt hBr_gt3]
                    simp [hc1, hm]
                  · simp only [hb8, ↓reduceIte]
                    have hb10 : b0 ≥ 10 := by omega
                    have hBr_gt8 : ∀ x ∈ Brest, x > 8 := fun x hx => by have := hBrest_ge x hx; omega
                    unfold phiInv
                    have hc1 : countLeading 1 (List.replicate 8 1 ++ [b0 / 2 - 2, b0 / 2 - 2] ++ Brest) = 8 := by
                      rw [List.append_assoc]
                      exact countLeading_replicate_append 1 8 _ (fun x hx => by
                        rcases List.mem_append.mp hx with h1 | h2
                        · simp at h1; omega
                        · exact hBr_ne1 x h2)
                    have hge2 : (List.replicate 8 1 ++ [b0 / 2 - 2, b0 / 2 - 2] ++ Brest).drop 8 =
                        (b0 / 2 - 2) :: (b0 / 2 - 2) :: Brest := by
                      rw [List.append_assoc, drop_replicate_append]; rfl
                    have hm : countLe 8 ((b0 / 2 - 2) :: (b0 / 2 - 2) :: Brest) ≤ 2 := by
                      by_cases hk8 : b0 / 2 - 2 ≤ 8
                      · rw [countLe_cons_le _ hk8, countLe_cons_le _ hk8, countLe_head_gt hBr_gt8]; omega
                      · rw [countLe_cons_gt _ (by omega)]; omega
                    have hm_not4 : ¬ (countLe 8 ((b0 / 2 - 2) :: (b0 / 2 - 2) :: Brest) ≥ 4) := by omega
                    simp only [hc1, hge2, beq_self_eq_true, ↓reduceIte, hm_not4]
                    simp; omega
      · have hnot21 : ((a1 == 2) && (a2 == 1)) = false := by
          cases h1 : a1 == 2 <;> cases h2 : a2 == 1 <;> simp_all
        simp only [hnot21, Bool.false_eq_true, ↓reduceIte]
        have ha1_ge3 : a1 ≥ 3 := by omega
        by_cases hj2 : j = 2
        · subst hj2; simp only [↓reduceIte]
          by_cases hgap : a1 > a2 + 1
          · simp only [hgap, ↓reduceIte]
            unfold phiInv
            have hc1 : countLeading 1 (List.replicate a1 1 ++ [a2 + 1] ++ B) = a1 := by
              rw [List.append_assoc]
              exact countLeading_replicate_append 1 a1 ([a2 + 1] ++ B) (fun x hx => by
                rcases List.mem_append.mp hx with h1 | h2
                · rw [List.mem_singleton] at h1; omega
                · exact hB_ne1 x h2)
            have hge2 : (List.replicate a1 1 ++ [a2 + 1] ++ B).drop a1 = (a2 + 1) :: B := by
              rw [List.append_assoc, drop_replicate_append]; rfl
            have hm : countLe a1 ((a2 + 1) :: B) = 1 := by
              rw [countLe_cons_le _ (by omega), countLe_head_gt hB_gt]
            have hc1_ne0 : (a1 == 0) = false := by simp; omega
            have hc1_ne1 : (a1 == 1) = false := by simp; omega
            have hne : (a2 + 1 == a1) = false := by simp; omega
            simp only [hc1, hge2, hc1_ne0, hc1_ne1, Bool.false_eq_true, ↓reduceIte, hm]
            cases B with
            | nil => simp [hne]
            | cons b0 Brest =>
              have hne_b0 : (a2 + 1 == b0) = false := by have := hB_gt b0 (by simp); simp; omega
              simp [hne_b0, hne]
          · simp only [hgap, ↓reduceIte]
            by_cases ha23 : a2 ≥ 3
            · simp only [ha23, ↓reduceIte, List.cons_append, List.nil_append]
              have ha1_eq : a1 = a2 + 1 := by omega
              have hB_gt4 : ∀ b ∈ B, b > 4 := fun b hb => by have := hB_gt b hb; omega
              unfold phiInv
              have hc1 : countLeading 1 (1 :: 1 :: 1 :: 1 :: (a2 - 1) :: (a2 - 1) :: B) = 4 := by
                simp [countLeading, show a2 - 1 ≠ 1 by omega]
              have hm : countLe 4 ((a2 - 1) :: (a2 - 1) :: B) ≤ 2 := by
                by_cases h4 : a2 - 1 ≤ 4
                · rw [countLe_cons_le _ h4, countLe_cons_le _ h4, countLe_head_gt hB_gt4]; omega
                · rw [countLe_cons_gt _ (by omega)]; omega
              have hm_not4 : ¬ (countLe 4 ((a2 - 1) :: (a2 - 1) :: B) ≥ 4) := by omega
              simp [hc1, hm_not4]; omega
            · simp only [ha23, ↓reduceIte, List.cons_append, List.nil_append]
              have ha13 : a1 = 3 := by omega
              have ha22 : a2 = 2 := by omega
              subst ha13; subst ha22
              unfold phiInv
              have hc1 : countLeading 1 (2 :: 2 :: 2 :: B) = 0 := by simp [countLeading]
              have hc2 : countLeading 2 (2 :: 2 :: 2 :: B) = 3 := by
                rw [countLeading_cons_eq, countLeading_cons_eq, countLeading_cons_eq, countLeading_head_ne hB_ne2]
              simp [hc1, hc2]
        · simp only [hj2, ↓reduceIte]
          have hj3 : j = 3 := by omega
          subst hj3
          by_cases ha22 : a2 ≥ 2
          · simp only [ha22, ↓reduceIte, List.cons_append, List.nil_append]
            unfold phiInv
            have hc1 : countLeading 1 (1 :: a2 :: a1 :: B) = 1 := by
              simp [countLeading, show a2 ≠ 1 by omega]
            by_cases ha2_eq2 : a2 = 2
            · subst ha2_eq2
              have hc2 : countLeading 2 (2 :: a1 :: B) = 1 := by
                rw [countLeading_cons_eq, countLeading_cons_ne _ (by omega)]
              simp only [hc1, List.drop_succ_cons, List.drop_zero, hc2, beq_self_eq_true, ↓reduceIte]
              cases B with
              | nil => simp
              | cons b0 Brest =>
                have ha1_ne_b0 : (a1 == b0) = false := by have := hB_gt b0 (by simp); simp; omega
                simp [ha1_ne_b0]
            · have hc2 : countLeading 2 (a2 :: a1 :: B) = 0 :=
                countLeading_cons_ne _ (by omega)
              have ha2_ne_a1 : (a2 == a1) = false := by simp; omega
              simp only [hc1, List.drop_succ_cons, List.drop_zero, hc2, beq_self_eq_true, ↓reduceIte]
              have hmatch_3 : (match a2 :: a1 :: B with
                | 3 :: 3 :: 3 :: 3 :: t => if (0 == 0) = true then some (2, 3 :: 3 :: 3 :: t, [2, 1]) else none
                | 3 :: 3 :: 3 :: t => if (0 == 0) = true then some (2, 6 :: t, [2, 1]) else none
                | _ => match a2 :: a1 :: B with
                  | x :: y :: t => if (x == y) = true then some (3, t, [2 * x - 1, 1]) else some (3, t, [y, x])
                  | _ => none) = some (3, B, [a1, a2]) := by
                have ha1_ne3 : a1 ≠ 3 := by omega
                cases a2 with
                | zero => simp [ha2_ne_a1]
                | succ n1 => cases n1 with
                  | zero => simp [ha2_ne_a1]
                  | succ n2 => cases n2 with
                    | zero => simp [ha2_ne_a1]
                    | succ n3 => cases n3 with
                      | zero =>
                        cases a1 with
                        | zero => simp [ha2_ne_a1]
                        | succ m1 => cases m1 with
                          | zero => simp [ha2_ne_a1]
                          | succ m2 => cases m2 with
                            | zero => simp [ha2_ne_a1]
                            | succ m3 => cases m3 with
                              | zero => exfalso; exact ha1_ne3 rfl
                              | succ _ => simp [ha2_ne_a1]
                      | succ _ => simp [ha2_ne_a1]
              simpa using hmatch_3
          · simp only [ha22, ↓reduceIte]
            have ha2_eq1 : a2 = 1 := by omega
            subst ha2_eq1
            by_cases hodd : a1 % 2 = 1
            · simp only [hodd, ↓reduceIte, List.cons_append, List.nil_append]
              have hk_ge2 : (a1 + 1) / 2 ≥ 2 := by omega
              have hk_eq : 2 * ((a1 + 1) / 2) - 1 = a1 := by omega
              unfold phiInv
              have hc1 : countLeading 1 (1 :: ((a1 + 1) / 2) :: ((a1 + 1) / 2) :: B) = 1 := by
                simp [countLeading, show (a1 + 1) / 2 ≠ 1 by omega]
              by_cases ha13 : a1 = 3
              · subst ha13
                have hc2 : countLeading 2 (2 :: 2 :: B) = 2 := by
                  rw [countLeading_cons_eq, countLeading_cons_eq, countLeading_head_ne hB_ne2]
                simp only [hc1, List.drop_succ_cons, List.drop_zero, hc2, beq_self_eq_true, ↓reduceIte]
                cases B with
                | nil => rfl
                | cons b0 Brest =>
                  have hb0_ge4 : b0 ≥ 4 := by have := hB_gt b0 (by simp); omega
                  have hb0_ne3 : b0 ≠ 3 := by omega
                  cases b0 with
                  | zero => rfl
                  | succ n1 => cases n1 with
                    | zero => rfl
                    | succ n2 => cases n2 with
                      | zero => rfl
                      | succ n3 => cases n3 with
                        | zero => exfalso; exact hb0_ne3 rfl
                        | succ _ => rfl
              · have hk_ge3 : (a1 + 1) / 2 ≥ 3 := by omega
                have hc2 : countLeading 2 (((a1 + 1) / 2) :: ((a1 + 1) / 2) :: B) = 0 :=
                  countLeading_cons_ne _ (by omega)
                simp only [hc1, List.drop_succ_cons, List.drop_zero, hc2, beq_self_eq_true, ↓reduceIte]
                cases B with
                | nil =>
                  simp [hk_eq]
                | cons b0 Brest =>
                  have hb0_ne3 : b0 ≠ 3 := by have := hB_gt b0 (by simp); omega
                  generalize hk : (a1 + 1) / 2 = k at hk_ge3 hk_eq ⊢
                  cases k with
                  | zero => omega
                  | succ n1 => cases n1 with
                    | zero => omega
                    | succ n2 => cases n2 with
                      | zero => omega
                      | succ n3 => cases n3 with
                        | zero =>
                          cases b0 with
                          | zero => simp [hk_eq]
                          | succ m1 => cases m1 with
                            | zero => simp [hk_eq]
                            | succ m2 => cases m2 with
                              | zero => simp [hk_eq]
                              | succ m3 => cases m3 with
                                | zero => exfalso; exact hb0_ne3 rfl
                                | succ _ => simp [hk_eq]
                        | succ _ => simp [hk_eq]
            · simp only [hodd, ↓reduceIte, List.cons_append, List.nil_append]
              have ha1_ge4 : a1 ≥ 4 := by omega
              have hk_ge2 : a1 / 2 ≥ 2 := by omega
              have hB_gt2 : ∀ b ∈ B, b > 2 := fun b hb => by have := hB_gt b hb; omega
              unfold phiInv
              have hc1 : countLeading 1 (1 :: 1 :: (a1 / 2) :: (a1 / 2) :: B) = 2 := by
                simp [countLeading, show a1 / 2 ≠ 1 by omega]
              have hm : countLe 2 ((a1 / 2) :: (a1 / 2) :: B) ≤ 2 := by
                by_cases hk2 : a1 / 2 ≤ 2
                · rw [countLe_cons_le _ hk2, countLe_cons_le _ hk2, countLe_head_gt hB_gt2]; omega
                · rw [countLe_cons_gt _ (by omega)]; omega
              have hm_not4 : ¬ (countLe 2 ((a1 / 2) :: (a1 / 2) :: B) ≥ 4) := by omega
              have hc2 : countLeading 2 ((a1 / 2) :: (a1 / 2) :: B) ≤ 2 := by
                by_cases hk2 : a1 / 2 = 2
                · rw [hk2, countLeading_cons_eq, countLeading_cons_eq, countLeading_head_ne hB_ne2]; omega
                · rw [countLeading_cons_ne _ hk2]; omega
              have hc2_ne3 : (countLeading 2 ((a1 / 2) :: (a1 / 2) :: B) == 3) = false := by simp; omega
              simp [hc1, hm_not4, hc2_ne3]; omega

theorem map_sub1_map_add1 (L : List Nat) : (L.map (· + 1)).map (· - 1) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem reverse_map_add1_sub1 (L : List Nat) :
    (L.reverse.map (· + 1)).reverse.map (· - 1) = L := by
  rw [← List.map_reverse, List.reverse_reverse, map_sub1_map_add1]

theorem getLastD_append_singleton (L : List Nat) (x d : Nat) :
    (L ++ [x]).getLastD d = x := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u => simpa [List.getLastD] using ih

theorem strictDesc_rev_map_succ_two {L : List Nat} (hs : StrictDesc L) (hl : L.length ≥ 2) :
    ∃ x y u, L.reverse.map (· + 1) = x :: y :: u ∧ x ≠ y := by
  have hlen : (L.reverse.map (· + 1)).length ≥ 2 := by simp; omega
  match h : L.reverse.map (· + 1) with
  | [] => simp [h] at hlen
  | [_] => simp [h] at hlen
  | x :: y :: u =>
    refine ⟨x, y, u, rfl, ?_⟩
    -- Prove x < y from StrictDesc L
    have hLrev : L.reverse.length ≥ 2 := by simp; omega
    match hr : L.reverse with
    | [] => simp [hr] at hLrev
    | [_] => simp [hr] at hLrev
    | p :: q :: v =>
      rw [hr] at h
      simp only [List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩
      have hL : L = v.reverse ++ [q, p] := by
        have := congrArg List.reverse hr
        simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc] at this
        simpa using this
      rw [hL] at hs
      have hpq : q > p := by
        revert hs
        generalize v.reverse = w
        intro hs
        induction w with
        | nil => exact hs.1
        | cons a t ih =>
          cases t with
          | nil => exact hs.2.1
          | cons b w' => exact ih hs.2
      omega

theorem list_take_drop_split (A : List Nat) (k : Nat) (hk : k ≥ 1) :
    (A.drop 1).take (k - 1) ++ A.drop k = A.drop 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    have hd : A.drop (k' + 1) = (A.drop 1).drop k' := by
      rw [List.drop_drop]; congr 1; omega
    rw [Nat.add_sub_cancel, hd, List.take_append_drop]

theorem list_take_drop_split2 (A : List Nat) (k : Nat) (hk : k ≥ 2) :
    (A.drop 2).take (k - 2) ++ A.drop k = A.drop 2 := by
  have hd : A.drop k = (A.drop 2).drop (k - 2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hd, List.take_append_drop]

theorem strictDesc_head_ge {a : Nat} {t : List Nat} (hsd : StrictDesc (a :: t))
    (hpos : ∀ x ∈ (a :: t), x ≥ 1) : a ≥ (a :: t).length := by
  have h := strictDesc_getElem_ge_dist hsd hpos 0 (by simp)
  simpa using h

theorem strictDesc_getElem_le : ∀ {L : List Nat}, StrictDesc L →
    ∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j → L[j] + (j - i) ≤ L[i] := by
  intro L
  induction L with
  | nil => intro _ i _ hi; simp at hi
  | cons a t ih =>
    intro hsd i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j' =>
        cases t with
        | nil => simp at hj
        | cons b u =>
          have hsub := ih hsd.2 0 j' (by simp) (by simp at hj; omega) (Nat.zero_le j')
          have hab : a > b := hsd.1
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hsub ⊢
          omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hsd' : StrictDesc t := by
          cases t with
          | nil => trivial
          | cons _ _ => exact hsd.2
        have hsub := ih hsd' i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
        simp only [List.getElem_cons_succ]
        have : j' + 1 - (i' + 1) = j' - i' := by omega
        rw [this]
        exact hsub

theorem phiInv_phi_rge2 {m j a1 a2 a3 : Nat} {t3 B : List Nat}
    (hv : ValidBA m B (a1 :: a2 :: a3 :: t3)) (hj : j < 4) :
    phiInv (phi j B (a1 :: a2 :: a3 :: t3)) = some (j, B, a1 :: a2 :: a3 :: t3) := by
  let A := a1 :: a2 :: a3 :: t3
  have hA_def : A = a1 :: a2 :: a3 :: t3 := rfl
  have hsd : StrictDesc A := hv.hA_sd
  have hpos : ∀ x ∈ A, x ≥ 1 := hv.hA_pos
  have heven : A.length % 2 = 0 := hv.hA_even
  let r := A.length / 2
  have hr_def : r = A.length / 2 := rfl
  have hlen : A.length = 2 * r := by omega
  have hr2 : r ≥ 2 := by simp [hA_def] at hlen; omega
  have ha12 : a1 > a2 := hsd.1
  have ha23 : a2 > a3 := hsd.2.1
  have hB_gt : ∀ b ∈ B, b > a1 := fun b hb => hv.hBA_sep b hb a1 (by simp)
  have hB_ne1 : ∀ b ∈ B, b ≠ 1 := fun b hb => by have := hB_gt b hb; omega
  have hB_ne2 : ∀ b ∈ B, b ≠ 2 := fun b hb => by have := hB_gt b hb; omega
  have ha1_ge : a1 ≥ 2 * r := by
    have h1 := strictDesc_head_ge hsd (fun x hx => hpos x hx)
    have hlen' : (a1 :: a2 :: a3 :: t3).length = 2 * r := hlen
    omega
  have ha2_ge : a2 ≥ 2 * r - 1 := by
    have h2 := strictDesc_head_ge hsd.2 (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    have hlen' : (a1 :: a2 :: a3 :: t3).length = 2 * r := hlen
    simp only [List.length_cons] at hlen' h2 ⊢
    omega
  have hdrop_lt : ∀ k (x : Nat), x ∈ A.drop k → k ≥ 1 → x + k ≤ a1 := by
    intro k x hx hk
    have hsub := strictDesc_drop k hsd
    cases hd : A.drop k with
    | nil => rw [hd] at hx; cases hx
    | cons d ds =>
      rw [hd] at hx hsub
      have hxd : x ≤ d := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · have := strictDesc_head_gt hsub x hx'; omega
      have hda : d + k ≤ a1 := by
        have hklt : k < A.length := Nat.lt_of_not_le fun hge => by
          have : A.drop k = [] := List.drop_eq_nil_of_le hge
          rw [this] at hd; cases hd
        have hget : A[k]'hklt = d := by
          have h0 : (A.drop k)[0]'(by rw [hd]; simp) = A[k + 0]'(by omega) := List.getElem_drop
          simp [hd] at h0; exact h0.symm
        have := strictDesc_getElem_le hsd 0 k (by omega) hklt (Nat.zero_le k)
        simp [hA_def] at this; rw [hget] at this; omega
      omega
  have hdrop2_lt : ∀ k (x : Nat), x ∈ A.drop k → k ≥ 2 → x + (k - 1) ≤ a2 := by
    intro k x hx hk
    have hdrop_eq : A.drop k = (a2 :: a3 :: t3).drop (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [hA_def]
    rw [hdrop_eq] at hx
    have hsub := strictDesc_drop (k - 1) hsd.2
    cases hd : (a2 :: a3 :: t3).drop (k - 1) with
    | nil => rw [hd] at hx; cases hx
    | cons d ds =>
      rw [hd] at hx hsub
      have hxd : x ≤ d := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · have := strictDesc_head_gt hsub x hx'; omega
      have hklt : k - 1 < (a2 :: a3 :: t3).length := Nat.lt_of_not_le fun hge => by
        have : (a2 :: a3 :: t3).drop (k - 1) = [] := List.drop_eq_nil_of_le hge
        rw [this] at hd; cases hd
      have hget : (a2 :: a3 :: t3)[k - 1]'hklt = d := by
        have h0 : ((a2 :: a3 :: t3).drop (k - 1))[0]'(by rw [hd]; simp) = (a2 :: a3 :: t3)[(k - 1) + 0]'(by omega) := List.getElem_drop
        simp [hd] at h0; exact h0.symm
      have := strictDesc_getElem_le hsd.2 0 (k - 1) (by omega) hklt (Nat.zero_le _)
      simp at this; rw [hget] at this; omega
  have hmem_take : ∀ (L : List Nat) (k x : Nat), x ∈ L.take k → x ∈ L :=
    fun L k x hx => List.mem_of_mem_take hx
  have hmem_drop : ∀ (L : List Nat) (k x : Nat), x ∈ L.drop k → x ∈ L :=
    fun L k x hx => List.mem_of_mem_drop hx
  rw [phi_rge2_eq]
  change phiInv (if j == 0 then _ else if j == 1 then _ else if j == 2 then _ else _) = some (j, B, A)
  by_cases hj0 : j = 0
  · subst hj0; simp only [beq_self_eq_true, ↓reduceIte]
    let lo := (A.drop r).reverse.map (· + 1)
    let hi := ((A.drop 1).take (r - 1)).reverse
    have hlo_len : lo.length = r := by simp [lo]; omega
    have hhi_len : hi.length = r - 1 := by simp [hi]; omega
    have hlo_ge2 : ∀ x ∈ lo, x ≥ 2 := by
      intro x hx; simp only [lo, List.mem_map, List.mem_reverse] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have := hpos y (hmem_drop A r y hy); omega
    have hhi_ge2 : ∀ x ∈ hi, x ≥ 2 := by
      intro x hx; simp only [hi, List.mem_reverse] at hx
      have hy := hmem_drop A 1 x (hmem_take (A.drop 1) (r - 1) x hx)
      have hx_in : x ∈ (A.drop 1).take (r - 1) := hx
      have hsub := strictDesc_take (r - 1) (strictDesc_drop 1 hsd)
      -- Every element of A.take r is ≥ r + 1 ≥ 3
      have hk : ∀ i (hi' : i < ((A.drop 1).take (r - 1)).length),
          ((A.drop 1).take (r - 1))[i]'hi' ≥ 2 := by
        intro i hi'
        have hi_lt : i + 1 < A.length := by simp at hi'; omega
        have hget : ((A.drop 1).take (r - 1))[i]'hi' = A[i + 1]'hi_lt := by
          rw [List.getElem_take, List.getElem_drop]; congr 1; omega
        rw [hget]
        have hlast : A[2 * r - 1]'(by omega) ≥ 1 := hpos _ (List.getElem_mem _)
        have := strictDesc_getElem_le hsd (i + 1) (2 * r - 1) hi_lt (by omega) (by simp at hi'; omega)
        simp at hi'; omega
      rcases List.getElem_of_mem hx_in with ⟨i, hi', rfl⟩
      exact hk i hi'
    have hlo_le : ∀ x ∈ lo, x ≤ a1 := by
      intro x hx; simp only [lo, List.mem_map, List.mem_reverse] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have := hdrop_lt r y hy (by omega); omega
    have hhi_le : ∀ x ∈ hi, x ≤ a1 := by
      intro x hx; simp only [hi, List.mem_reverse] at hx
      have := hdrop_lt 1 x (hmem_take (A.drop 1) (r - 1) x hx) (by omega); omega
    have hge2_ne1 : ∀ x ∈ lo ++ hi ++ B, x ≠ 1 := by
      intro x hx
      rcases List.mem_append.mp hx with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have := hlo_ge2 x h1; omega
        · have := hhi_ge2 x h2; omega
      · exact hB_ne1 x h3
    change phiInv (List.replicate a1 1 ++ lo ++ hi ++ B) = some (0, B, A)
    unfold phiInv
    have hc1 : countLeading 1 (List.replicate a1 1 ++ lo ++ hi ++ B) = a1 := by
      rw [List.append_assoc, List.append_assoc]
      exact countLeading_replicate_append 1 a1 _ (fun x hx => by
        rw [← List.append_assoc] at hx; exact hge2_ne1 x hx)
    have hge2 : (List.replicate a1 1 ++ lo ++ hi ++ B).drop a1 = lo ++ hi ++ B := by
      rw [List.append_assoc, List.append_assoc, drop_replicate_append, List.append_assoc]
    have hm_le : countLe a1 (lo ++ hi ++ B) = 2 * r - 1 := by
      rw [countLe_append a1 (lo ++ hi) B (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hlo_le x h1
        · exact hhi_le x h2) hB_gt, List.length_append, hlo_len, hhi_len]; omega
    have hle : (lo ++ hi ++ B).take (2 * r - 1) = lo ++ hi := by
      have hlen_lh : (lo ++ hi).length = 2 * r - 1 := by rw [List.length_append, hlo_len, hhi_len]; omega
      rw [← hlen_lh]; exact List.take_left
    have hgt : (lo ++ hi ++ B).drop (2 * r - 1) = B := by
      have hlen_lh : (lo ++ hi).length = 2 * r - 1 := by rw [List.length_append, hlo_len, hhi_len]; omega
      rw [← hlen_lh]; exact List.drop_left
    rcases strictDesc_rev_map_succ_two (strictDesc_drop r hsd) (by simp; omega) with ⟨x0, y0, u0, hlo_eq, hxy⟩
    have hc1_ne0 : (a1 == 0) = false := by simp; omega
    have hc1_ne1 : (a1 == 1) = false := by simp; omega
    have hm_ne0 : (2 * r - 1 == 0) = false := by simp; omega
    have hm_ne1 : (2 * r - 1 == 1) = false := by simp; omega
    have hm_odd : ((2 * r - 1) % 2 == 1) = true := by simp; omega
    have hr_rec : ((2 * r - 1) + 1) / 2 = r := by omega
    have hge2_cons : lo ++ hi ++ B = x0 :: y0 :: (u0 ++ hi ++ B) := by
      dsimp only [lo]; rw [hlo_eq]; simp [List.cons_append, List.append_assoc]
    have hxy_f : (x0 == y0) = false := by simp [hxy]
    simp only [hc1, hge2, hc1_ne0, hc1_ne1, Bool.false_eq_true, ↓reduceIte]
    conv => lhs; rw [hge2_cons]
    simp only [hxy_f, Bool.false_eq_true, ↓reduceIte]
    rw [← hge2_cons, hm_le, hle, hgt]
    simp only [hm_ne0, hm_ne1, Bool.false_eq_true, ↓reduceIte, hm_odd, hr_rec]
    have htake_lo : (lo ++ hi).take r = lo := by rw [← hlo_len]; exact List.take_left
    have hdrop_hi : (lo ++ hi).drop r = hi := by rw [← hlo_len]; exact List.drop_left
    rw [htake_lo, hdrop_hi]
    have hlo_rec : lo.reverse.map (· - 1) = A.drop r := reverse_map_add1_sub1 (A.drop r)
    have hhi_rec : hi.reverse = (A.drop 1).take (r - 1) := List.reverse_reverse _
    rw [hlo_rec, hhi_rec, list_take_drop_split A r (by omega)]
    rfl
  · simp only [beq_iff_eq, hj0, ↓reduceIte]
    by_cases hj1 : j = 1
    · subst hj1; simp only [↓reduceIte]
      let lo := (A.drop r).reverse.map (· + 1)
      let hi := ((A.drop 2).take (r - 2)).reverse
      have hlo_len : lo.length = r := by simp [lo]; omega
      have hhi_len : hi.length = r - 2 := by simp [hi]; omega
      have hlo_ge2 : ∀ x ∈ lo, x ≥ 2 := by
        intro x hx; simp only [lo, List.mem_map, List.mem_reverse] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have := hpos y (hmem_drop A r y hy); omega
      have hhi_ge2 : ∀ x ∈ hi, x ≥ 2 := by
        intro x hx; simp only [hi, List.mem_reverse] at hx
        rcases List.getElem_of_mem hx with ⟨i, hi', rfl⟩
        have hi_lt : i + 2 < A.length := by simp at hi'; omega
        have hget : ((A.drop 2).take (r - 2))[i]'hi' = A[i + 2]'hi_lt := by
          rw [List.getElem_take, List.getElem_drop]; congr 1; omega
        rw [hget]
        have hlast : A[2 * r - 1]'(by omega) ≥ 1 := hpos _ (List.getElem_mem _)
        have := strictDesc_getElem_le hsd (i + 2) (2 * r - 1) hi_lt (by omega) (by simp at hi'; omega)
        simp at hi'; omega
      have hlo_le : ∀ x ∈ lo, x ≤ a2 := by
        intro x hx; simp only [lo, List.mem_map, List.mem_reverse] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have := hdrop2_lt r y hy (by omega); omega
      have hhi_le : ∀ x ∈ hi, x ≤ a2 := by
        intro x hx; simp only [hi, List.mem_reverse] at hx
        have := hdrop2_lt 2 x (hmem_take (A.drop 2) (r - 2) x hx) (by omega); omega
      have ha1B_gt : ∀ x ∈ a1 :: B, x > a2 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hb
        · omega
        · have := hB_gt x hb; omega
      have hge2_ne1 : ∀ x ∈ lo ++ hi ++ [a1] ++ B, x ≠ 1 := by
        intro x hx
        rcases List.mem_append.mp hx with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · have := hlo_ge2 x h1; omega
            · have := hhi_ge2 x h2; omega
          · rw [List.mem_singleton] at h3; omega
        · exact hB_ne1 x h4
      change phiInv (List.replicate a2 1 ++ lo ++ hi ++ [a1] ++ B) = some (1, B, A)
      unfold phiInv
      have hc1 : countLeading 1 (List.replicate a2 1 ++ lo ++ hi ++ [a1] ++ B) = a2 := by
        rw [List.append_assoc, List.append_assoc, List.append_assoc]
        exact countLeading_replicate_append 1 a2 _ (fun x hx => by
          rw [← List.append_assoc, ← List.append_assoc] at hx; exact hge2_ne1 x hx)
      have hge2 : (List.replicate a2 1 ++ lo ++ hi ++ [a1] ++ B).drop a2 = lo ++ hi ++ (a1 :: B) := by
        rw [List.append_assoc, List.append_assoc, List.append_assoc, drop_replicate_append]
        simp [List.append_assoc]
      have hm_le : countLe a2 (lo ++ hi ++ (a1 :: B)) = 2 * r - 2 := by
        rw [countLe_append a2 (lo ++ hi) (a1 :: B) (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hlo_le x h1
          · exact hhi_le x h2) ha1B_gt, List.length_append, hlo_len, hhi_len]; omega
      have hle : (lo ++ hi ++ (a1 :: B)).take (2 * r - 2) = lo ++ hi := by
        have hlen_lh : (lo ++ hi).length = 2 * r - 2 := by rw [List.length_append, hlo_len, hhi_len]; omega
        rw [← hlen_lh]; exact List.take_left
      have hgt : (lo ++ hi ++ (a1 :: B)).drop (2 * r - 2) = a1 :: B := by
        have hlen_lh : (lo ++ hi).length = 2 * r - 2 := by rw [List.length_append, hlo_len, hhi_len]; omega
        rw [← hlen_lh]; exact List.drop_left
      rcases strictDesc_rev_map_succ_two (strictDesc_drop r hsd) (by simp; omega) with ⟨x0, y0, u0, hlo_eq, hxy⟩
      have hc1_ne0 : (a2 == 0) = false := by simp; omega
      have hc1_ne1 : (a2 == 1) = false := by simp; omega
      have hm_ne0 : (2 * r - 2 == 0) = false := by simp; omega
      have hm_ne1 : (2 * r - 2 == 1) = false := by simp; omega
      have hm_even : ((2 * r - 2) % 2 == 1) = false := by simp; omega
      have hr_rec : ((2 * r - 2) + 2) / 2 = r := by omega
      have hge2_cons : lo ++ hi ++ (a1 :: B) = x0 :: y0 :: (u0 ++ hi ++ (a1 :: B)) := by
        dsimp only [lo]; rw [hlo_eq]; simp [List.cons_append, List.append_assoc]
      have hxy_f : (x0 == y0) = false := by simp [hxy]
      simp only [hc1, hge2, hc1_ne0, hc1_ne1, Bool.false_eq_true, ↓reduceIte]
      conv => lhs; rw [hge2_cons]
      simp only [hxy_f, Bool.false_eq_true, ↓reduceIte]
      rw [← hge2_cons, hm_le, hle, hgt]
      simp only [hm_ne0, hm_ne1, hm_even, Bool.false_eq_true, ↓reduceIte, hr_rec]
      have htake_lo : (lo ++ hi).take r = lo := by rw [← hlo_len]; exact List.take_left
      have hdrop_hi : (lo ++ hi).drop r = hi := by rw [← hlo_len]; exact List.drop_left
      rw [htake_lo, hdrop_hi]
      have hlo_rec : lo.reverse.map (· - 1) = A.drop r := reverse_map_add1_sub1 (A.drop r)
      have hhi_rec : hi.reverse = (A.drop 2).take (r - 2) := List.reverse_reverse _
      rw [hlo_rec, hhi_rec, list_take_drop_split2 A r hr2]
      rfl
    · simp only [hj1, ↓reduceIte]
      by_cases hj2 : j = 2
      · subst hj2; simp only [↓reduceIte]
        let lo := (A.drop (r + 1)).reverse.map (· + 1)
        let hi := ((A.drop 2).take (r - 1)).reverse
        have hlo_len : lo.length = r - 1 := by simp [lo]; omega
        have hhi_len : hi.length = r - 1 := by simp [hi]; omega
        have hlo_ge2 : ∀ x ∈ lo, x ≥ 2 := by
          intro x hx; simp only [lo, List.mem_map, List.mem_reverse] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have := hpos y (hmem_drop A (r + 1) y hy); omega
        have hhi_ge2 : ∀ x ∈ hi, x ≥ 2 := by
          intro x hx; simp only [hi, List.mem_reverse] at hx
          rcases List.getElem_of_mem hx with ⟨i, hi', rfl⟩
          have hi_lt : i + 2 < A.length := by simp at hi'; omega
          have hget : ((A.drop 2).take (r - 1))[i]'hi' = A[i + 2]'hi_lt := by
            rw [List.getElem_take, List.getElem_drop]; congr 1; omega
          rw [hget]
          have hlast : A[2 * r - 1]'(by omega) ≥ 1 := hpos _ (List.getElem_mem _)
          have := strictDesc_getElem_le hsd (i + 2) (2 * r - 1) hi_lt (by omega) (by simp at hi'; omega)
          simp at hi'; omega
        have hlo_le : ∀ x ∈ lo, x ≤ a1 - 2 := by
          intro x hx; simp only [lo, List.mem_map, List.mem_reverse] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have := hdrop_lt (r + 1) y hy (by omega); omega
        have hhi_le : ∀ x ∈ hi, x ≤ a1 - 2 := by
          intro x hx; simp only [hi, List.mem_reverse] at hx
          have := hdrop_lt 2 x (hmem_take (A.drop 2) (r - 1) x hx) (by omega); omega
        have hB_gt' : ∀ b ∈ B, b > a1 - 2 := fun b hb => by have := hB_gt b hb; omega
        let mid := [2, 2] ++ lo ++ hi ++ [a2 - 1]
        have hmid_len : mid.length = 2 * r + 1 := by
          simp only [mid, List.length_append, List.length_cons, List.length_nil, hlo_len, hhi_len]; omega
        have hmid_le : ∀ x ∈ mid, x ≤ a1 - 2 := by
          intro x hx
          simp only [mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (((rfl | rfl) | hlo) | hhi) | rfl
          · omega
          · omega
          · exact hlo_le x hlo
          · exact hhi_le x hhi
          · omega
        have hge2_ne1 : ∀ x ∈ mid ++ B, x ≠ 1 := by
          intro x hx
          rcases List.mem_append.mp hx with hm | hb
          · simp only [mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with (((rfl | rfl) | hlo) | hhi) | rfl
            · omega
            · omega
            · have := hlo_ge2 x hlo; omega
            · have := hhi_ge2 x hhi; omega
            · omega
          · exact hB_ne1 x hb
        have hP_eq : List.replicate (a1 - 2) 1 ++ [2, 2] ++ lo ++ hi ++ [a2 - 1] ++ B =
            List.replicate (a1 - 2) 1 ++ (mid ++ B) := by
          simp [mid, List.append_assoc]
        rw [hP_eq]
        unfold phiInv
        have hc1 : countLeading 1 (List.replicate (a1 - 2) 1 ++ (mid ++ B)) = a1 - 2 :=
          countLeading_replicate_append 1 (a1 - 2) (mid ++ B) hge2_ne1
        have hge2 : (List.replicate (a1 - 2) 1 ++ (mid ++ B)).drop (a1 - 2) = mid ++ B :=
          drop_replicate_append (a1 - 2) 1 (mid ++ B)
        have hm_le : countLe (a1 - 2) (mid ++ B) = 2 * r + 1 := by
          rw [countLe_append (a1 - 2) mid B hmid_le hB_gt', hmid_len]
        have hle : (mid ++ B).take (2 * r + 1) = mid := by
          rw [← hmid_len]; exact List.take_left
        have hgt : (mid ++ B).drop (2 * r + 1) = B := by
          rw [← hmid_len]; exact List.drop_left
        have hc1_ne0 : (a1 - 2 == 0) = false := by simp; omega
        have hc1_ne1 : (a1 - 2 == 1) = false := by simp; omega
        have hm_ge4 : 2 * r + 1 ≥ 4 := by omega
        have hm_odd : ((2 * r + 1) % 2 == 1) = true := by simp
        have hr_rec : ((2 * r + 1) - 1) / 2 = r := by omega
        have hge2_cons : mid ++ B = 2 :: 2 :: (lo ++ hi ++ [a2 - 1] ++ B) := by
          simp [mid, List.cons_append, List.append_assoc]
        simp only [hc1, hge2, hc1_ne0, hc1_ne1, Bool.false_eq_true, ↓reduceIte]
        conv => lhs; rw [hge2_cons]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [← hge2_cons, hm_le, hle, hgt]
        simp only [hm_ge4, hm_odd, ↓reduceIte, hr_rec]
        have hlast : mid.getLastD 0 = a2 - 1 := getLastD_append_singleton _ (a2 - 1) 0
        have hdrop2 : mid.drop 2 = lo ++ (hi ++ [a2 - 1]) := by
          simp [mid, List.cons_append, List.append_assoc]
        have hlo_take : (mid.drop 2).take (r - 1) = lo := by
          rw [hdrop2, ← hlo_len]; exact List.take_left
        have hdrop_r1 : mid.drop (r + 1) = hi ++ [a2 - 1] := by
          have : mid = ([2, 2] ++ lo) ++ (hi ++ [a2 - 1]) := by simp [mid, List.append_assoc]
          have hlen1 : ([2, 2] ++ lo).length = r + 1 := by simp [hlo_len]; omega
          rw [this, ← hlen1]; exact List.drop_left
        have hhi_take : (mid.drop (r + 1)).take (r - 1) = hi := by
          rw [hdrop_r1, ← hhi_len]; exact List.take_left
        rw [hlast, hlo_take, hhi_take]
        have hlo_rec : lo.reverse.map (· - 1) = A.drop (r + 1) := reverse_map_add1_sub1 (A.drop (r + 1))
        have hhi_rec : hi.reverse = (A.drop 2).take (r - 1) := List.reverse_reverse _
        have ha1_rec : a1 - 2 + 2 = a1 := by omega
        have ha2_rec : a2 - 1 + 1 = a2 := by omega
        rw [hlo_rec, hhi_rec, ha1_rec, ha2_rec]
        have hsplit : (A.drop 2).take (r - 1) ++ A.drop (r + 1) = A.drop 2 := by
          have hd : A.drop (r + 1) = (A.drop 2).drop (r - 1) := by
            rw [List.drop_drop]; congr 1; omega
          rw [hd, List.take_append_drop]
        rw [hsplit]; rfl
      · simp only [hj2, ↓reduceIte]
        have hj3 : j = 3 := by omega
        subst hj3
        by_cases hr3 : r ≥ 3
        · have hr3' : (a1 :: a2 :: a3 :: t3).length / 2 ≥ 3 := hr3
          simp only [hr3', ↓reduceIte]
          let lo := (A.drop (r + 2)).reverse.map (· + 1)
          let hi := ((A.drop 2).take r).reverse
          have hlo_len : lo.length = r - 2 := by simp [lo]; omega
          have hhi_len : hi.length = r := by simp [hi]; omega
          have hlo_ge2 : ∀ x ∈ lo, x ≥ 2 := by
            intro x hx; simp only [lo, List.mem_map, List.mem_reverse] at hx
            rcases hx with ⟨y, hy, rfl⟩
            have := hpos y (hmem_drop A (r + 2) y hy); omega
          have hhi_ge2 : ∀ x ∈ hi, x ≥ 2 := by
            intro x hx; simp only [hi, List.mem_reverse] at hx
            rcases List.getElem_of_mem hx with ⟨i, hi', rfl⟩
            have hi_lt : i + 2 < A.length := by simp at hi'; omega
            have hget : ((A.drop 2).take r)[i]'hi' = A[i + 2]'hi_lt := by
              rw [List.getElem_take, List.getElem_drop]; congr 1; omega
            rw [hget]
            have hlast : A[2 * r - 1]'(by omega) ≥ 1 := hpos _ (List.getElem_mem _)
            have := strictDesc_getElem_le hsd (i + 2) (2 * r - 1) hi_lt (by omega) (by simp at hi'; omega)
            simp at hi'; omega
          have hlo_le : ∀ x ∈ lo, x ≤ a2 - 1 := by
            intro x hx; simp only [lo, List.mem_map, List.mem_reverse] at hx
            rcases hx with ⟨y, hy, rfl⟩
            have := hdrop2_lt (r + 2) y hy (by omega); omega
          have hhi_le : ∀ x ∈ hi, x ≤ a2 - 1 := by
            intro x hx; simp only [hi, List.mem_reverse] at hx
            have := hdrop2_lt 2 x (hmem_take (A.drop 2) r x hx) (by omega); omega
          have hgt_all : ∀ x ∈ (a1 - 1) :: B, x > a2 - 1 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hb
            · omega
            · have := hB_gt x hb; omega
          let mid := [2, 2] ++ lo ++ hi
          have hmid_len : mid.length = 2 * r := by
            simp only [mid, List.length_append, List.length_cons, List.length_nil, hlo_len, hhi_len]; omega
          have hmid_le : ∀ x ∈ mid, x ≤ a2 - 1 := by
            intro x hx
            simp only [mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with ((rfl | rfl) | hlo) | hhi
            · omega
            · omega
            · exact hlo_le x hlo
            · exact hhi_le x hhi
          have hge2_ne1 : ∀ x ∈ mid ++ ((a1 - 1) :: B), x ≠ 1 := by
            intro x hx
            rcases List.mem_append.mp hx with hm | hgt
            · simp only [mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with ((rfl | rfl) | hlo) | hhi
              · omega
              · omega
              · have := hlo_ge2 x hlo; omega
              · have := hhi_ge2 x hhi; omega
            · rcases List.mem_cons.mp hgt with rfl | hb
              · omega
              · exact hB_ne1 x hb
          have hP_eq : List.replicate (a2 - 1) 1 ++ [2, 2] ++ lo ++ hi ++ [a1 - 1] ++ B =
              List.replicate (a2 - 1) 1 ++ (mid ++ ((a1 - 1) :: B)) := by
            simp [mid, List.append_assoc]
          rw [hP_eq]
          unfold phiInv
          have hc1 : countLeading 1 (List.replicate (a2 - 1) 1 ++ (mid ++ ((a1 - 1) :: B))) = a2 - 1 :=
            countLeading_replicate_append 1 (a2 - 1) _ hge2_ne1
          have hge2 : (List.replicate (a2 - 1) 1 ++ (mid ++ ((a1 - 1) :: B))).drop (a2 - 1) =
              mid ++ ((a1 - 1) :: B) :=
            drop_replicate_append (a2 - 1) 1 _
          have hm_le : countLe (a2 - 1) (mid ++ ((a1 - 1) :: B)) = 2 * r := by
            rw [countLe_append (a2 - 1) mid _ hmid_le hgt_all, hmid_len]
          have hle : (mid ++ ((a1 - 1) :: B)).take (2 * r) = mid := by
            rw [← hmid_len]; exact List.take_left
          have hgt : (mid ++ ((a1 - 1) :: B)).drop (2 * r) = (a1 - 1) :: B := by
            rw [← hmid_len]; exact List.drop_left
          have hc1_ne0 : (a2 - 1 == 0) = false := by simp; omega
          have hc1_ne1 : (a2 - 1 == 1) = false := by simp; omega
          have hm_ge4 : 2 * r ≥ 4 := by omega
          have hm_even : ((2 * r) % 2 == 1) = false := by simp
          have hm_ne4 : (2 * r == 4) = false := by simp; omega
          have hr_rec : (2 * r) / 2 = r := by omega
          have hge2_cons : mid ++ ((a1 - 1) :: B) = 2 :: 2 :: (lo ++ hi ++ ((a1 - 1) :: B)) := by
            simp [mid, List.cons_append, List.append_assoc]
          simp only [hc1, hge2, hc1_ne0, hc1_ne1, Bool.false_eq_true, ↓reduceIte]
          conv => lhs; rw [hge2_cons]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [← hge2_cons, hm_le, hle, hgt]
          simp only [hm_ge4, hm_even, hm_ne4, Bool.false_eq_true, ↓reduceIte, hr_rec]
          have hdrop2 : mid.drop 2 = lo ++ hi := by simp [mid, List.cons_append, List.append_assoc]
          have hlo_take : (mid.drop 2).take (r - 2) = lo := by
            rw [hdrop2, ← hlo_len]; exact List.take_left
          have hdrop_r : mid.drop r = hi := by
            have : mid = ([2, 2] ++ lo) ++ hi := by simp [mid, List.append_assoc]
            have hlen1 : ([2, 2] ++ lo).length = r := by simp [hlo_len]; omega
            rw [this, ← hlen1]; exact List.drop_left
          have hhi_take : (mid.drop r).take r = hi := by
            rw [hdrop_r, ← hhi_len]; exact List.take_length
          rw [hlo_take, hhi_take]
          have hlo_rec : lo.reverse.map (· - 1) = A.drop (r + 2) := reverse_map_add1_sub1 (A.drop (r + 2))
          have hhi_rec : hi.reverse = (A.drop 2).take r := List.reverse_reverse _
          have ha1_rec : a1 - 1 + 1 = a1 := by omega
          have ha2_rec : a2 - 1 + 1 = a2 := by omega
          rw [hlo_rec, hhi_rec, ha1_rec, ha2_rec]
          have hsplit : (A.drop 2).take r ++ A.drop (r + 2) = A.drop 2 := by
            have hd : A.drop (r + 2) = (A.drop 2).drop r := by
              rw [List.drop_drop]; congr 1; omega
            rw [hd, List.take_append_drop]
          rw [hsplit]; rfl
        · have hr3' : ¬ (a1 :: a2 :: a3 :: t3).length / 2 ≥ 3 := hr3
          simp only [hr3', ↓reduceIte]
          have hr_eq2 : r = 2 := by omega
          have ht3_len : t3.length = 1 := by simp [hA_def] at hlen; omega
          cases t3 with
          | nil => simp at ht3_len
          | cons a4 t4 =>
            cases t4 with
            | cons _ _ => simp at ht3_len
            | nil =>
              have ha34 : a3 > a4 := hsd.2.2.1
              have ha4_pos : a4 ≥ 1 := hpos a4 (by simp [hA_def])
              by_cases hgap : a1 ≥ a2 + 2
              · simp only [hgap, ↓reduceIte]
                have ha2_ge3 : a2 ≥ 3 := by omega
                have hgt_all : ∀ x ∈ (a1 - 2) :: B, x > a2 - 1 := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hb
                  · omega
                  · have := hB_gt x hb; omega
                have hge2_ne1 : ∀ x ∈ [2, 2, a4 + 1, a3, a1 - 2] ++ B, x ≠ 1 := by
                  intro x hx
                  rcases List.mem_append.mp hx with hm | hb
                  · simp at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
                  · exact hB_ne1 x hb
                unfold phiInv
                have hc1 : countLeading 1 (List.replicate (a2 - 1) 1 ++ [2, 2, a4 + 1, a3, a1 - 2] ++ B) = a2 - 1 := by
                  rw [List.append_assoc]
                  exact countLeading_replicate_append 1 (a2 - 1) _ hge2_ne1
                have hge2 : (List.replicate (a2 - 1) 1 ++ [2, 2, a4 + 1, a3, a1 - 2] ++ B).drop (a2 - 1) =
                    2 :: 2 :: (a4 + 1) :: a3 :: (a1 - 2) :: B := by
                  rw [List.append_assoc, drop_replicate_append]; rfl
                have hm_le : countLe (a2 - 1) (2 :: 2 :: (a4 + 1) :: a3 :: (a1 - 2) :: B) = 4 := by
                  rw [countLe_cons_le _ (by omega), countLe_cons_le _ (by omega),
                      countLe_cons_le _ (by omega), countLe_cons_le _ (by omega),
                      countLe_head_gt hgt_all]
                have hc1_ne0 : (a2 - 1 == 0) = false := by simp; omega
                have hc1_ne1 : (a2 - 1 == 1) = false := by simp; omega
                simp only [hc1, hge2, hc1_ne0, hc1_ne1, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true, hm_le]
                simp only [show 4 ≥ 4 by omega, show (4 % 2 == 1) = false by rfl,
                  Bool.false_eq_true, ↓reduceIte, List.take_succ_cons,
                  List.take_zero, List.drop_succ_cons, List.drop_zero]
                simp [hA_def]; omega
              · simp only [hgap, ↓reduceIte]
                have ha1_eq : a1 = a2 + 1 := by omega
                by_cases ha25 : a2 ≥ 5
                · simp only [ha25, ↓reduceIte]
                  have hge3_ne2 : ∀ x ∈ (a4 + 2) :: (a3 + 2) :: B, x ≠ 2 := by
                    intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · omega
                    · rcases List.mem_cons.mp hx' with rfl | hb
                      · omega
                      · exact hB_ne2 x hb
                  have hP_eq : [1] ++ List.replicate (a2 - 1) 2 ++ [a4 + 2, a3 + 2] ++ B =
                      1 :: (List.replicate (a2 - 1) 2 ++ ((a4 + 2) :: (a3 + 2) :: B)) := by
                    simp [List.cons_append, List.append_assoc]
                  rw [hP_eq]
                  unfold phiInv
                  have hrep_head : List.replicate (a2 - 1) 2 ++ ((a4 + 2) :: (a3 + 2) :: B) =
                      2 :: (List.replicate (a2 - 2) 2 ++ ((a4 + 2) :: (a3 + 2) :: B)) := by
                    have : a2 - 1 = (a2 - 2) + 1 := by omega
                    rw [this, List.replicate_succ]; rfl
                  have hc1 : countLeading 1 (1 :: (List.replicate (a2 - 1) 2 ++ ((a4 + 2) :: (a3 + 2) :: B))) = 1 := by
                    rw [hrep_head]; simp [countLeading]
                  have hc2 : countLeading 2 (List.replicate (a2 - 1) 2 ++ ((a4 + 2) :: (a3 + 2) :: B)) = a2 - 1 :=
                    countLeading_replicate_append 2 (a2 - 1) _ hge3_ne2
                  have hge3 : (List.replicate (a2 - 1) 2 ++ ((a4 + 2) :: (a3 + 2) :: B)).drop (a2 - 1) =
                      (a4 + 2) :: (a3 + 2) :: B :=
                    drop_replicate_append (a2 - 1) 2 _
                  simp only [hc1, List.drop_succ_cons, List.drop_zero, beq_self_eq_true, ↓reduceIte]
                  rw [hrep_head]
                  have hc2' : countLeading 2 (2 :: (List.replicate (a2 - 2) 2 ++ ((a4 + 2) :: (a3 + 2) :: B))) = a2 - 1 := by
                    rw [← hrep_head]; exact hc2
                  have hge3' : (2 :: (List.replicate (a2 - 2) 2 ++ ((a4 + 2) :: (a3 + 2) :: B))).drop (a2 - 1) =
                      (a4 + 2) :: (a3 + 2) :: B := by
                    rw [← hrep_head]; exact hge3
                  simp only [show (1 == 0) = false by rfl, Bool.false_eq_true,
                    hc2', hge3', show a2 - 1 ≥ 4 by omega, ↓reduceIte, hA_def,
                    Option.some.injEq, Prod.mk.injEq, List.cons.injEq]
                  repeat (first | constructor | rfl | omega)
                · simp only [ha25, ↓reduceIte]
                  by_cases ha24 : a2 = 4
                  · subst ha24; simp only [↓reduceIte]
                    have ha15 : a1 = 5 := by omega
                    subst ha15
                    by_cases h21 : a3 = 2 ∧ a4 = 1
                    · rcases h21 with ⟨rfl, rfl⟩
                      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                      unfold phiInv
                      have hc1 : countLeading 1 (List.replicate 7 2 ++ B) = 0 := by simp [List.replicate, countLeading]
                      have hc2 : countLeading 2 (List.replicate 7 2 ++ B) = 7 :=
                        countLeading_replicate_append 2 7 B hB_ne2
                      have hge3 : (List.replicate 7 2 ++ B).drop 7 = B := drop_replicate_append 7 2 B
                      simp only [hc1, List.drop_zero, hc2, hge3, hA_def]; rfl
                    · have hnot21 : ((a3 == 2) && (a4 == 1)) = false := by
                        cases h1 : a3 == 2 <;> cases h2 : a4 == 1 <;> simp_all
                      simp only [hnot21, Bool.false_eq_true, ↓reduceIte]
                      by_cases h31 : a3 = 3 ∧ a4 = 1
                      · rcases h31 with ⟨rfl, rfl⟩
                        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                        unfold phiInv
                        have hc1 : countLeading 1 (List.replicate 6 2 ++ [3] ++ B) = 0 := by
                          simp [List.replicate, countLeading]
                        have hc2 : countLeading 2 (List.replicate 6 2 ++ [3] ++ B) = 6 := by
                          rw [List.append_assoc]
                          exact countLeading_replicate_append 2 6 _ (fun x hx => by
                            rcases List.mem_append.mp hx with h1 | h2
                            · rw [List.mem_singleton] at h1; omega
                            · exact hB_ne2 x h2)
                        have hge3 : (List.replicate 6 2 ++ [3] ++ B).drop 6 = 3 :: B := by
                          rw [List.append_assoc, drop_replicate_append]; rfl
                        simp only [hc1, List.drop_zero, hc2, hge3, hA_def]; rfl
                      · have hnot31 : ((a3 == 3) && (a4 == 1)) = false := by
                          cases h1 : a3 == 3 <;> cases h2 : a4 == 1 <;> simp_all
                        simp only [hnot31, Bool.false_eq_true, ↓reduceIte]
                        have ha33 : a3 = 3 := by omega
                        have ha42 : a4 = 2 := by omega
                        subst ha33; subst ha42
                        unfold phiInv
                        have hc1 : countLeading 1 (List.replicate 6 2 ++ [4] ++ B) = 0 := by
                          simp [List.replicate, countLeading]
                        have hc2 : countLeading 2 (List.replicate 6 2 ++ [4] ++ B) = 6 := by
                          rw [List.append_assoc]
                          exact countLeading_replicate_append 2 6 _ (fun x hx => by
                            rcases List.mem_append.mp hx with h1 | h2
                            · rw [List.mem_singleton] at h1; omega
                            · exact hB_ne2 x h2)
                        have hge3 : (List.replicate 6 2 ++ [4] ++ B).drop 6 = 4 :: B := by
                          rw [List.append_assoc, drop_replicate_append]; rfl
                        simp only [hc1, List.drop_zero, hc2, hge3, hA_def]; rfl
                  · simp only [ha24, ↓reduceIte]
                    have ha23' : a2 = 3 := by omega
                    have ha14 : a1 = 4 := by omega
                    have ha32 : a3 = 2 := by omega
                    have ha41 : a4 = 1 := by omega
                    subst ha23'; subst ha14; subst ha32; subst ha41
                    unfold phiInv
                    have hc1 : countLeading 1 (List.replicate 6 2 ++ B) = 0 := by
                      simp [List.replicate, countLeading]
                    have hc2 : countLeading 2 (List.replicate 6 2 ++ B) = 6 :=
                      countLeading_replicate_append 2 6 B hB_ne2
                    have hge3 : (List.replicate 6 2 ++ B).drop 6 = B := drop_replicate_append 6 2 B
                    simp only [hc1, List.drop_zero, hc2, hge3, beq_self_eq_true, ↓reduceIte, hA_def]
                    cases B with
                    | nil => rfl
                    | cons b0 Brest =>
                      have hb0_ge5 : b0 ≥ 5 := by have := hB_gt b0 (by simp); omega
                      cases b0 with
                      | zero => omega
                      | succ n1 => cases n1 with
                        | zero => omega
                        | succ n2 => cases n2 with
                          | zero => omega
                          | succ n3 => cases n3 with
                            | zero => omega
                            | succ n4 => cases n4 with
                              | zero => omega
                              | succ _ => rfl

theorem phiInv_phi {m j : Nat} {B A : List Nat} (hv : ValidBA m B A) (hj : j < 4) :
    phiInv (phi j B A) = some (j, B, A) := by
  cases A with
  | nil => have := hv.hA_ne; simp at this
  | cons a1 t1 =>
    cases t1 with
    | nil => have := hv.hA_ne; simp at this
    | cons a2 rest =>
      cases rest with
      | nil => exact phiInv_phi_r1 hv hj
      | cons a3 t3 => exact phiInv_phi_rge2 hv hj

/-! ## Section 6: Final Counting Bound and Conjecture 10.3(i) -/

theorem nodup_map_pair {α : Type} (j : Nat) {L : List α} (h : L.Nodup) :
    (L.map (fun x => (j, x))).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, heq⟩
    have : b = a := by cases heq; rfl
    subst this; exact h.1 hb

theorem nodup_product_4 {α : Type} {L : List α} (h : L.Nodup) :
    ([0, 1, 2, 3].flatMap (fun j => L.map (fun x => (j, x)))).Nodup := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hdisj : ∀ (a b : Nat), a ≠ b →
      ∀ p ∈ L.map (fun x => (a, x)), p ∉ L.map (fun x => (b, x)) := by
    intro a b hab p hp1 hp2
    rw [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨x, _, rfl⟩
    rcases hp2 with ⟨y, _, heq⟩
    cases heq; exact hab rfl
  have h23 : (L.map (fun x => (2, x)) ++ L.map (fun x => (3, x))).Nodup :=
    List.nodup_append.mpr ⟨nodup_map_pair 2 h, nodup_map_pair 3 h,
      fun p hp1 q hp2 heq => by subst heq; exact hdisj 2 3 (by omega) p hp1 hp2⟩
  have h123 : (L.map (fun x => (1, x)) ++ (L.map (fun x => (2, x)) ++ L.map (fun x => (3, x)))).Nodup :=
    List.nodup_append.mpr ⟨nodup_map_pair 1 h, h23, fun p hp1 q hp2 heq => by
      subst heq
      rcases List.mem_append.mp hp2 with h2 | h3
      · exact hdisj 1 2 (by omega) p hp1 h2
      · exact hdisj 1 3 (by omega) p hp1 h3⟩
  exact List.nodup_append.mpr ⟨nodup_map_pair 0 h, h123, fun p hp1 q hp2 heq => by
    subst heq
    rcases List.mem_append.mp hp2 with h1 | h23'
    · exact hdisj 0 1 (by omega) p hp1 h1
    · rcases List.mem_append.mp h23' with h2 | h3
      · exact hdisj 0 2 (by omega) p hp1 h2
      · exact hdisj 0 3 (by omega) p hp1 h3⟩

theorem four_mul_q_od_eu_A_add_one_le_p (m : Nat) (hm : m ≥ 1) :
    4 * q_od_eu_A (2 * m) + 1 ≤ p m := by
  let Qod := (allPartitions (2 * m)).filter isQOdEuA
  let dom := [0, 1, 2, 3].flatMap (fun j => Qod.map (fun L => (j, L)))
  let f : Nat × List Nat → List Nat := fun p =>
    let ba := toBA p.2
    (phi p.1 ba.1 ba.2).reverse
  have hQod_nd : Qod.Nodup := (nodup_allPartitions (2 * m)).sublist List.filter_sublist
  have hdom_nd : dom.Nodup := nodup_product_4 hQod_nd
  have hdom_len : dom.length = 4 * q_od_eu_A (2 * m) := by
    simp only [dom, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_map, Qod, q_od_eu_A]
    omega
  have hmem_m : [m] ∈ allPartitions m := by
    rw [mem_allPartitions]
    exact ⟨trivial, fun x hx => by rw [List.mem_singleton] at hx; omega, by simp⟩
  have hsub : ∀ p ∈ dom, f p ∈ allPartitions m := by
    intro ⟨j, L⟩ hmem
    simp only [dom, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨j', hj', ⟨L', hL', heq⟩⟩
    cases heq
    have hj4 : j < 4 := by simp at hj'; rcases hj' with rfl | rfl | rfl | rfl <;> omega
    have hL_part : IsPartition (2 * m) L :=
      mem_allPartitions.mp (List.mem_filter.mp hL').1
    have hL_od : isQOdEuA L = true := (List.mem_filter.mp hL').2
    have hv := (toBA_spec hL_part hL_od).1
    rw [mem_allPartitions]
    exact (phi_valid hv hj4).1
  have hne_m : ∀ p ∈ dom, f p ≠ [m] := by
    intro ⟨j, L⟩ hmem
    simp only [dom, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨j', hj', ⟨L', hL', heq⟩⟩
    cases heq
    have hj4 : j < 4 := by simp at hj'; rcases hj' with rfl | rfl | rfl | rfl <;> omega
    have hL_part : IsPartition (2 * m) L :=
      mem_allPartitions.mp (List.mem_filter.mp hL').1
    have hL_od : isQOdEuA L = true := (List.mem_filter.mp hL').2
    have hv := (toBA_spec hL_part hL_od).1
    exact (phi_valid hv hj4).2
  have hinj : ∀ p1 ∈ dom, ∀ p2 ∈ dom, f p1 = f p2 → p1 = p2 := by
    intro ⟨j1, L1⟩ h1 ⟨j2, L2⟩ h2 hfeq
    simp only [dom, List.mem_flatMap, List.mem_map] at h1 h2
    rcases h1 with ⟨j1', hj1', ⟨L1', hL1', heq1⟩⟩
    rcases h2 with ⟨j2', hj2', ⟨L2', hL2', heq2⟩⟩
    cases heq1; cases heq2
    have hj1_4 : j1 < 4 := by simp at hj1'; rcases hj1' with rfl | rfl | rfl | rfl <;> omega
    have hj2_4 : j2 < 4 := by simp at hj2'; rcases hj2' with rfl | rfl | rfl | rfl <;> omega
    have hspec1 := toBA_spec (mem_allPartitions.mp (List.mem_filter.mp hL1').1)
      (List.mem_filter.mp hL1').2
    have hspec2 := toBA_spec (mem_allPartitions.mp (List.mem_filter.mp hL2').1)
      (List.mem_filter.mp hL2').2
    have hphi_eq : phi j1 (toBA L1).1 (toBA L1).2 = phi j2 (toBA L2).1 (toBA L2).2 := by
      have := congrArg List.reverse hfeq
      simpa [f] using this
    have hinv := congrArg phiInv hphi_eq
    rw [phiInv_phi hspec1.1 hj1_4, phiInv_phi hspec2.1 hj2_4] at hinv
    have htriple : (j1, (toBA L1).1, (toBA L1).2) = (j2, (toBA L2).1, (toBA L2).2) :=
      Option.some.inj hinv
    have hj_eq : j1 = j2 := congrArg Prod.fst htriple
    have hB_eq : (toBA L1).1 = (toBA L2).1 := congrArg (fun t => t.2.1) htriple
    have hA_eq : (toBA L1).2 = (toBA L2).2 := congrArg (fun t => t.2.2) htriple
    have hL_eq : L1 = L2 := by
      rw [← hspec1.2, ← hspec2.2, hB_eq, hA_eq]
    rw [hj_eq, hL_eq]
  have hle := length_add_one_le_of_inj_on_nodup f [m] hdom_nd hsub hinj hmem_m hne_m
  rw [hdom_len] at hle
  exact hle

/--
**Conjecture 10.3(i) of Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934v1, Nov 28, 2026):**
In Convention (A), for every even integer `n ≥ 2`,
  `q_{eu}^{od,(A)}(n) > 5 * q_{od}^{eu,(A)}(n)`.
-/
theorem conjecture_10_3_i (n : Nat) (heven : n % 2 = 0) (hge : n ≥ 2) :
    q_eu_od_A n > 5 * q_od_eu_A n := by
  have hm : n / 2 ≥ 1 := by omega
  have hn : n = 2 * (n / 2) := by omega
  rw [hn]
  have h1 := q_eu_od_A_ge_add_p (n / 2)
  have h2 := four_mul_q_od_eu_A_add_one_le_p (n / 2) hm
  omega

end ParitySeparatedConj103i

#print axioms ParitySeparatedConj103i.conjecture_10_3_i
