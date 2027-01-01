/-
  Kourovka Notebook Problem 19.82 (P. Shumyatsky):
  Generalized Fitting Height and Fitting Height of Soluble Subgroups

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
  Toolchain: Pure Lean 4 v4.33.1 (zero Mathlib, zero external dependencies)
  Axioms: Standard Lean 4 axioms only (propext, Classical.choice, Quot.sound)
-/

namespace Kourovka19_82

attribute [local instance] Classical.propDecidable

/-! ## Section 0: Elementary List & Natural-Number Utilities -/

/-- Well-ordering principle on `Nat` (replaces `Nat.find`). -/
theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  have haux : ∀ n, (∃ k ≤ n, P k) → ∃ m, P m ∧ ∀ k < m, ¬ P k := by
    intro n
    induction n with
    | zero =>
      rintro ⟨k, hk, hpk⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨0, hpk, fun j hj => by omega⟩
    | succ n ih =>
      rintro ⟨k, hk, hpk⟩
      by_cases hex : ∃ j ≤ n, P j
      · exact ih hex
      · have hkn : k = n + 1 := by
          by_cases hle : k ≤ n
          · exact absurd ⟨k, hle, hpk⟩ hex
          · omega
        subst hkn
        exact ⟨n + 1, hpk, fun j hj hpj => hex ⟨j, by omega, hpj⟩⟩
  rcases h with ⟨n, hn⟩
  exact haux n ⟨n, Nat.le_refl n, hn⟩

/-- Classical duplicate removal on any type. -/
noncomputable def dedup {α : Type} : List α → List α
  | [] => []
  | a :: t => if a ∈ dedup t then dedup t else a :: dedup t

theorem mem_dedup {α : Type} {l : List α} {x : α} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    by_cases h : a ∈ dedup t
    · simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · intro hx; exact Or.inr (ih.mp hx)
      · rintro (rfl | hx)
        · exact h
        · exact ih.mpr hx
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hl.2⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hl.1 (hf b a hfb ▸ hb)

theorem nodup_dedup {α : Type} (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    by_cases h : a ∈ dedup t
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Filter a list into a subtype list preserving length and `Nodup`. -/
noncomputable def filterSubtype {α : Type} (P : α → Prop) : List α → List {x : α // P x}
  | [] => []
  | a :: t => if h : P a then ⟨a, h⟩ :: filterSubtype P t else filterSubtype P t

theorem mem_filterSubtype {α : Type} (P : α → Prop) (l : List α) (x : {u : α // P u}) :
    x ∈ filterSubtype P l ↔ x.1 ∈ l := by
  induction l with
  | nil => simp [filterSubtype]
  | cons a t ih =>
    simp only [filterSubtype]
    by_cases h : P a
    · simp only [h, ↓reduceDIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ht)
        · exact Or.inl rfl
        · exact Or.inr ht
      · rintro (hxa | ht)
        · exact Or.inl (Subtype.ext hxa)
        · exact Or.inr ht
    · simp only [h, ↓reduceDIte, List.mem_cons, ih]
      constructor
      · intro ht; exact Or.inr ht
      · rintro (hxa | ht)
        · exact absurd (hxa ▸ x.2) h
        · exact ht

theorem nodup_filterSubtype {α : Type} (P : α → Prop) {l : List α} (hl : l.Nodup) :
    (filterSubtype P l).Nodup := by
  induction l with
  | nil => simp [filterSubtype]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [filterSubtype]
    by_cases h : P a
    · simp only [h, ↓reduceDIte, List.nodup_cons]
      exact ⟨fun hmem => hl.1 ((mem_filterSubtype P t ⟨a, h⟩).mp hmem), ih hl.2⟩
    · simp only [h, ↓reduceDIte]
      exact ih hl.2

theorem length_filterSubtype {α : Type} (P : α → Prop) (l : List α) :
    (filterSubtype P l).length = (l.filter (fun x => decide (P x))).length := by
  induction l with
  | nil => simp [filterSubtype]
  | cons a t ih =>
    simp only [filterSubtype, List.filter]
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

/-! ## Section 1: Finite Groups, Subgroups, Normal Subgroups, Quotients & Homomorphisms -/

/-- A finite group bundled with a duplicate-free enumeration of all its elements. -/
structure FinGroup (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  elems : List G
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : G, x ∈ elems

namespace FinGroup

variable {G : Type} (g : FinGroup G)

theorem mul_left_cancel {a b c : G} (h : g.mul a b = g.mul a c) : b = c := by
  have h1 := congrArg (g.mul (g.inv a)) h
  rw [← g.mul_assoc, ← g.mul_assoc, g.inv_mul, g.one_mul, g.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : g.mul b a = g.mul c a) : b = c := by
  have h1 := congrArg (fun x => g.mul x (g.inv a)) h
  rw [g.mul_assoc, g.mul_assoc, g.mul_inv, g.mul_one, g.mul_one] at h1
  exact h1

theorem inv_inv (a : G) : g.inv (g.inv a) = a := by
  apply g.mul_left_cancel (a := g.inv a)
  rw [g.mul_inv, g.inv_mul]

theorem inv_one : g.inv g.one = g.one := by
  apply g.mul_left_cancel (a := g.one)
  rw [g.mul_inv, g.one_mul]

theorem inv_mul_rev (a b : G) : g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) := by
  apply g.mul_left_cancel (a := g.mul a b)
  rw [g.mul_inv, g.mul_assoc, ← g.mul_assoc b, g.mul_inv, g.one_mul, g.mul_inv]

theorem mul_inv_cancel_right (a b : G) : g.mul (g.mul a b) (g.inv b) = a := by
  rw [g.mul_assoc, g.mul_inv, g.mul_one]

theorem mul_inv_cancel_left (a b : G) : g.mul a (g.mul (g.inv a) b) = b := by
  rw [← g.mul_assoc, g.mul_inv, g.one_mul]

theorem inv_mul_cancel_left (a b : G) : g.mul (g.inv a) (g.mul a b) = b := by
  rw [← g.mul_assoc, g.inv_mul, g.one_mul]

theorem inv_mul_cancel_right (a b : G) : g.mul (g.mul a (g.inv b)) b = a := by
  rw [g.mul_assoc, g.inv_mul, g.mul_one]

theorem eq_inv_of_mul_eq_one {a b : G} (h : g.mul a b = g.one) : a = g.inv b := by
  apply g.mul_right_cancel (a := b)
  rw [h, g.inv_mul]

theorem inv_eq_of_mul_eq_one {a b : G} (h : g.mul a b = g.one) : g.inv a = b := by
  apply g.mul_left_cancel (a := a)
  rw [g.mul_inv, h]

/-- Conjugation `x * a * x⁻¹`. -/
def conj (x a : G) : G := g.mul (g.mul x a) (g.inv x)

theorem conj_one (x : G) : g.conj x g.one = g.one := by
  simp [conj, g.mul_one, g.mul_inv]

theorem conj_mul (x a b : G) : g.conj x (g.mul a b) = g.mul (g.conj x a) (g.conj x b) := by
  simp only [conj]
  calc
    g.mul (g.mul x (g.mul a b)) (g.inv x)
      = g.mul (g.mul (g.mul x a) b) (g.inv x) := by rw [← g.mul_assoc x a b]
    _ = g.mul (g.mul (g.mul x a) (g.mul (g.inv x) (g.mul x b))) (g.inv x) := by
          rw [g.inv_mul_cancel_left]
    _ = g.mul (g.mul (g.mul x a) (g.inv x)) (g.mul (g.mul x b) (g.inv x)) := by
          simp only [g.mul_assoc]

theorem conj_inv (x a : G) : g.conj x (g.inv a) = g.inv (g.conj x a) := by
  apply g.eq_inv_of_mul_eq_one
  rw [← g.conj_mul, g.inv_mul, g.conj_one]

theorem conj_conj (x y a : G) : g.conj x (g.conj y a) = g.conj (g.mul x y) a := by
  simp only [conj, g.inv_mul_rev]
  simp only [g.mul_assoc]

theorem conj_one_left (a : G) : g.conj g.one a = a := by
  simp [conj, g.one_mul, g.inv_one, g.mul_one]

theorem conj_inv_cancel (x a : G) : g.conj (g.inv x) (g.conj x a) = a := by
  rw [g.conj_conj, g.inv_mul, g.conj_one_left]

theorem conj_cancel_inv (x a : G) : g.conj x (g.conj (g.inv x) a) = a := by
  rw [g.conj_conj, g.mul_inv, g.conj_one_left]

/-- Commutator `[a, b] = a⁻¹ b⁻¹ a b`. -/
def comm (a b : G) : G := g.mul (g.mul (g.inv a) (g.inv b)) (g.mul a b)

theorem comm_one_left (b : G) : g.comm g.one b = g.one := by
  simp [comm, g.inv_one, g.one_mul, g.inv_mul]

theorem comm_one_right (a : G) : g.comm a g.one = g.one := by
  simp [comm, g.inv_one, g.mul_one, g.inv_mul]

theorem comm_eq_one_iff (a b : G) : g.comm a b = g.one ↔ g.mul a b = g.mul b a := by
  constructor
  · intro h
    have h1 := congrArg (g.mul (g.mul b a)) h
    rw [g.mul_one] at h1
    simp only [comm] at h1
    have h2 : g.mul (g.mul b a) (g.mul (g.mul (g.inv a) (g.inv b)) (g.mul a b)) = g.mul a b := by
      rw [← g.mul_assoc (g.mul b a), g.mul_assoc b a, ← g.mul_assoc a (g.inv a),
          g.mul_inv, g.one_mul, g.mul_inv, g.one_mul]
    rw [h2] at h1
    exact h1
  · intro h
    simp only [comm]
    rw [h, g.mul_assoc (g.inv a) (g.inv b), ← g.mul_assoc (g.inv b) b,
        g.inv_mul, g.one_mul, g.inv_mul]

theorem comm_inv (a b : G) : g.inv (g.comm a b) = g.comm b a := by
  simp only [comm, g.inv_mul_rev, g.inv_inv, g.mul_assoc]

theorem conj_comm (x a b : G) : g.conj x (g.comm a b) = g.comm (g.conj x a) (g.conj x b) := by
  simp only [comm, g.conj_mul, g.conj_inv]

/-- Hall's left commutator identity: `[a * b, y] = conj b⁻¹ [a, y] * [b, y]`. -/
theorem comm_mul_left (a b y : G) :
    g.comm (g.mul a b) y = g.mul (g.conj (g.inv b) (g.comm a y)) (g.comm b y) := by
  simp only [comm, conj, g.inv_mul_rev, g.inv_inv]
  have hcancel : g.mul y (g.mul b (g.mul (g.inv b) (g.mul (g.inv y) (g.mul b y)))) = g.mul b y := by
    rw [g.mul_inv_cancel_left, g.mul_inv_cancel_left]
  calc
    g.mul (g.mul (g.mul (g.inv b) (g.inv a)) (g.inv y)) (g.mul (g.mul a b) y)
      = g.mul (g.inv b) (g.mul (g.inv a) (g.mul (g.inv y) (g.mul a (g.mul b y)))) := by
          simp only [g.mul_assoc]
    _ = g.mul (g.inv b) (g.mul (g.inv a) (g.mul (g.inv y) (g.mul a
          (g.mul y (g.mul b (g.mul (g.inv b) (g.mul (g.inv y) (g.mul b y)))))))) := by
          rw [hcancel]
    _ = g.mul (g.mul (g.mul (g.inv b) (g.mul (g.mul (g.inv a) (g.inv y)) (g.mul a y))) b)
              (g.mul (g.mul (g.inv b) (g.inv y)) (g.mul b y)) := by
          simp only [g.mul_assoc]

/-- Hall's right commutator identity: `[x, a * b] = [x, b] * conj b⁻¹ [x, a]`. -/
theorem comm_mul_right (x a b : G) :
    g.comm x (g.mul a b) = g.mul (g.comm x b) (g.conj (g.inv b) (g.comm x a)) := by
  simp only [comm, conj, g.inv_mul_rev, g.inv_inv]
  have hcancel : g.mul x (g.mul b (g.mul (g.inv b) (g.mul (g.inv x) (g.mul (g.inv a) (g.mul x (g.mul a b)))))) =
      g.mul (g.inv a) (g.mul x (g.mul a b)) := by
    rw [g.mul_inv_cancel_left, g.mul_inv_cancel_left]
  calc
    g.mul (g.mul (g.inv x) (g.mul (g.inv b) (g.inv a))) (g.mul x (g.mul a b))
      = g.mul (g.inv x) (g.mul (g.inv b) (g.mul (g.inv a) (g.mul x (g.mul a b)))) := by
          simp only [g.mul_assoc]
    _ = g.mul (g.inv x) (g.mul (g.inv b)
          (g.mul x (g.mul b (g.mul (g.inv b) (g.mul (g.inv x) (g.mul (g.inv a) (g.mul x (g.mul a b)))))))) := by
          rw [hcancel]
    _ = g.mul (g.mul (g.mul (g.inv x) (g.inv b)) (g.mul x b))
              (g.mul (g.mul (g.inv b) (g.mul (g.mul (g.inv x) (g.inv a)) (g.mul x a))) b) := by
          simp only [g.mul_assoc]

/-- Commutator with inverse on left: `[a⁻¹, y] = conj a ([a, y]⁻¹)`. -/
theorem comm_inv_left (a y : G) :
    g.comm (g.inv a) y = g.conj a (g.inv (g.comm a y)) := by
  simp only [comm, conj, g.inv_mul_rev, g.inv_inv]
  calc
    g.mul (g.mul a (g.inv y)) (g.mul (g.inv a) y)
      = g.mul a (g.mul (g.inv y) (g.mul (g.inv a) (g.mul y (g.mul a (g.inv a))))) := by
          rw [g.mul_inv, g.mul_one]; simp only [g.mul_assoc]
    _ = g.mul (g.mul a (g.mul (g.mul (g.inv y) (g.inv a)) (g.mul y a))) (g.inv a) := by
          simp only [g.mul_assoc]

/-- Natural number power `a^n`. -/
def pow (g : FinGroup G) (a : G) : Nat → G
  | 0 => g.one
  | n + 1 => g.mul (g.pow a n) a

theorem pow_zero (a : G) : g.pow a 0 = g.one := rfl
theorem pow_succ (a : G) (n : Nat) : g.pow a (n + 1) = g.mul (g.pow a n) a := rfl
theorem pow_one (a : G) : g.pow a 1 = a := g.one_mul a

theorem pow_add (a : G) (m n : Nat) : g.pow a (m + n) = g.mul (g.pow a m) (g.pow a n) := by
  induction n with
  | zero => simp [pow, g.mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, ih, pow_succ, g.mul_assoc]

/-- Order of a finite group. -/
def order : Nat := g.elems.length

theorem order_pos : 0 < g.order := by
  have hmem := g.elems_complete g.one
  cases h : g.elems with
  | nil => rw [h] at hmem; simp at hmem
  | cons _ _ => simp [order, h]

end FinGroup

/-- A subgroup of a finite group `G`. -/
structure Subgroup {G : Type} (g : FinGroup G) where
  carrier : G → Prop
  one_mem : carrier g.one
  mul_mem : ∀ {a b}, carrier a → carrier b → carrier (g.mul a b)
  inv_mem : ∀ {a}, carrier a → carrier (g.inv a)

namespace Subgroup

variable {G : Type} {g : FinGroup G}

@[ext]
theorem ext {H K : Subgroup g} (h : ∀ x, H.carrier x ↔ K.carrier x) : H = K := by
  cases H; cases K; congr; funext x; exact propext (h x)

def le (H K : Subgroup g) : Prop := ∀ x, H.carrier x → K.carrier x

instance : LE (Subgroup g) := ⟨le⟩

theorem le_refl (H : Subgroup g) : H ≤ H := fun _ hx => hx
theorem le_trans {A B C : Subgroup g} (h1 : A ≤ B) (h2 : B ≤ C) : A ≤ C :=
  fun x hx => h2 x (h1 x hx)
theorem le_antisymm {A B : Subgroup g} (h1 : A ≤ B) (h2 : B ≤ A) : A = B :=
  ext fun x => ⟨h1 x, h2 x⟩

def bot (g : FinGroup G) : Subgroup g where
  carrier x := x = g.one
  one_mem := rfl
  mul_mem ha hb := by rw [ha, hb, g.one_mul]
  inv_mem ha := by rw [ha, g.inv_one]

def top (g : FinGroup G) : Subgroup g where
  carrier _ := True
  one_mem := trivial
  mul_mem _ _ := trivial
  inv_mem _ := trivial

def inter (H K : Subgroup g) : Subgroup g where
  carrier x := H.carrier x ∧ K.carrier x
  one_mem := ⟨H.one_mem, K.one_mem⟩
  mul_mem ha hb := ⟨H.mul_mem ha.1 hb.1, K.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨H.inv_mem ha.1, K.inv_mem ha.2⟩

def IsNormal (N : Subgroup g) : Prop :=
  ∀ x n, N.carrier n → N.carrier (g.conj x n)

theorem bot_normal (g : FinGroup G) : (bot g).IsNormal := by
  intro x n hn; change n = g.one at hn; change g.conj x n = g.one; rw [hn, g.conj_one]

theorem top_normal (g : FinGroup G) : (top g).IsNormal := fun _ _ _ => trivial

theorem inter_normal {M N : Subgroup g} (hM : M.IsNormal) (hN : N.IsNormal) :
    (M.inter N).IsNormal :=
  fun x n hn => ⟨hM x n hn.1, hN x n hn.2⟩

theorem pow_mem (H : Subgroup g) {a : G} (ha : H.carrier a) (n : Nat) :
    H.carrier (g.pow a n) := by
  induction n with
  | zero => exact H.one_mem
  | succ n ih => exact H.mul_mem ih ha

theorem comm_mem_of_normal_left {M : Subgroup g} (hM : M.IsNormal) {a : G} (ha : M.carrier a)
    (b : G) : M.carrier (g.comm a b) := by
  have h1 : M.carrier (g.inv a) := M.inv_mem ha
  have h2 : M.carrier (g.conj (g.inv b) a) := hM (g.inv b) a ha
  have h3 := M.mul_mem h1 h2
  have heq : g.mul (g.inv a) (g.conj (g.inv b) a) = g.comm a b := by
    simp only [FinGroup.conj, FinGroup.comm, g.inv_inv, g.mul_assoc]
  rw [← heq]; exact h3

theorem comm_mem_of_normal_right {M : Subgroup g} (hM : M.IsNormal) (a : G) {b : G}
    (hb : M.carrier b) : M.carrier (g.comm a b) := by
  have h1 := M.inv_mem (comm_mem_of_normal_left hM hb a)
  rw [g.comm_inv] at h1
  exact h1

/-- Product `M * N` when `N` is normal. -/
def mulNormal (M N : Subgroup g) (hN : N.IsNormal) : Subgroup g where
  carrier x := ∃ m n, M.carrier m ∧ N.carrier n ∧ x = g.mul m n
  one_mem := ⟨g.one, g.one, M.one_mem, N.one_mem, (g.one_mul g.one).symm⟩
  mul_mem := by
    rintro _ _ ⟨m1, n1, hm1, hn1, rfl⟩ ⟨m2, n2, hm2, hn2, rfl⟩
    refine ⟨g.mul m1 m2, g.mul (g.conj (g.inv m2) n1) n2, M.mul_mem hm1 hm2,
      N.mul_mem (hN (g.inv m2) n1 hn1) hn2, ?_⟩
    simp only [FinGroup.conj, g.inv_inv]
    calc
      g.mul (g.mul m1 n1) (g.mul m2 n2)
        = g.mul m1 (g.mul n1 (g.mul m2 n2)) := by simp only [g.mul_assoc]
      _ = g.mul m1 (g.mul (g.mul m2 (g.inv m2)) (g.mul n1 (g.mul m2 n2))) := by
            rw [g.mul_inv, g.one_mul]
      _ = g.mul (g.mul m1 m2) (g.mul (g.mul (g.mul (g.inv m2) n1) m2) n2) := by
            simp only [g.mul_assoc]
  inv_mem := by
    rintro _ ⟨m, n, hm, hn, rfl⟩
    refine ⟨g.inv m, g.conj m (g.inv n), M.inv_mem hm, hN m (g.inv n) (N.inv_mem hn), ?_⟩
    simp only [FinGroup.conj, g.inv_mul_rev]
    calc
      g.mul (g.inv n) (g.inv m)
        = g.mul (g.mul (g.inv m) m) (g.mul (g.inv n) (g.inv m)) := by
            rw [g.inv_mul, g.one_mul]
      _ = g.mul (g.inv m) (g.mul (g.mul m (g.inv n)) (g.inv m)) := by
            simp only [g.mul_assoc]

theorem mulNormal_normal {M N : Subgroup g} (hM : M.IsNormal) (hN : N.IsNormal) :
    (M.mulNormal N hN).IsNormal := by
  intro x y hy
  rcases hy with ⟨m, n, hm, hn, rfl⟩
  exact ⟨g.conj x m, g.conj x n, hM x m hm, hN x n hn, g.conj_mul x m n⟩

theorem le_mulNormal_left {M N : Subgroup g} (hN : N.IsNormal) : M ≤ M.mulNormal N hN :=
  fun m hm => ⟨m, g.one, hm, N.one_mem, (g.mul_one m).symm⟩

theorem le_mulNormal_right {M N : Subgroup g} (hN : N.IsNormal) : N ≤ M.mulNormal N hN :=
  fun n hn => ⟨g.one, n, M.one_mem, hn, (g.one_mul n).symm⟩

/-- Cardinality of a subgroup. -/
noncomputable def card (H : Subgroup g) : Nat :=
  (g.elems.filter (fun x => decide (H.carrier x))).length

theorem card_pos (H : Subgroup g) : 0 < H.card := by
  unfold card
  have hmem : g.one ∈ g.elems.filter (fun x => decide (H.carrier x)) := by
    rw [List.mem_filter]
    exact ⟨g.elems_complete g.one, decide_eq_true H.one_mem⟩
  cases h : g.elems.filter (fun x => decide (H.carrier x)) with
  | nil => rw [h] at hmem; simp at hmem
  | cons _ _ => simp

theorem list_length_filter_le {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter]
    cases hp : p a with
    | false => cases hq : q a <;> simp <;> omega
    | true =>
      have hq : q a = true := h a List.mem_cons_self hp
      simp [hq]; omega

theorem list_length_filter_lt {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true)
    (a : α) (ha : a ∈ l) (hpa : p a = false) (hqa : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.filter]
    cases List.mem_cons.mp ha with
    | inl hab =>
      subst hab
      have iht := list_length_filter_le (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp [hpa, hqa]; omega
    | inr hat =>
      have iht := ih (fun x hx => h x (List.mem_cons_of_mem b hx)) hat
      cases hp : p b with
      | false => cases hq : q b <;> simp <;> omega
      | true =>
        have hq : q b = true := h b List.mem_cons_self hp
        simp [hq]; omega

theorem card_le_of_le {H K : Subgroup g} (hle : H ≤ K) : H.card ≤ K.card := by
  unfold card
  apply list_length_filter_le
  intro x _ hx
  exact decide_eq_true (hle x (of_decide_eq_true hx))

theorem card_lt_of_lt {H K : Subgroup g} (hle : H ≤ K) (hne : H ≠ K) : H.card < K.card := by
  have hex : ∃ a, K.carrier a ∧ ¬ H.carrier a := by
    apply Classical.byContradiction
    intro hall
    apply hne
    apply Subgroup.ext
    intro x
    constructor
    · exact hle x
    · intro hkx
      apply Classical.byContradiction
      intro hnhx
      exact hall ⟨x, hkx, hnhx⟩
  rcases hex with ⟨a, hka, hnha⟩
  unfold card
  apply list_length_filter_lt (a := a)
  · intro x _ hx; exact decide_eq_true (hle x (of_decide_eq_true hx))
  · exact g.elems_complete a
  · exact decide_eq_false hnha
  · exact decide_eq_true hka

theorem card_le_order (H : Subgroup g) : H.card ≤ g.order := by
  unfold card FinGroup.order
  exact List.length_filter_le _ _

theorem card_top (g : FinGroup G) : (top g).card = g.order := by
  unfold card FinGroup.order top
  simp

theorem eq_top_of_card_eq {H : Subgroup g} (hcard : H.card = g.order) : H = top g := by
  apply Classical.byContradiction
  intro hne
  have hlt := card_lt_of_lt (H := H) (K := top g) (fun _ _ => trivial) hne
  rw [card_top] at hlt
  omega

/-- Induced finite group structure on a subgroup `H`. -/
noncomputable def toFinGroup (H : Subgroup g) : FinGroup {x : G // H.carrier x} where
  one := ⟨g.one, H.one_mem⟩
  mul a b := ⟨g.mul a.1 b.1, H.mul_mem a.2 b.2⟩
  inv a := ⟨g.inv a.1, H.inv_mem a.2⟩
  mul_assoc a b c := Subtype.ext (g.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (g.one_mul a.1)
  mul_one a := Subtype.ext (g.mul_one a.1)
  inv_mul a := Subtype.ext (g.inv_mul a.1)
  mul_inv a := Subtype.ext (g.mul_inv a.1)
  elems := filterSubtype H.carrier g.elems
  elems_nodup := nodup_filterSubtype H.carrier g.elems_nodup
  elems_complete x := (mem_filterSubtype H.carrier g.elems x).mpr (g.elems_complete x.1)

theorem toFinGroup_order (H : Subgroup g) : H.toFinGroup.order = H.card := by
  unfold toFinGroup FinGroup.order card
  exact length_filterSubtype H.carrier g.elems

/-- Embed a subgroup `K ≤ H` back into `G`. -/
def liftSub {H : Subgroup g} (K : Subgroup H.toFinGroup) : Subgroup g where
  carrier x := ∃ hx : H.carrier x, K.carrier ⟨x, hx⟩
  one_mem := ⟨H.one_mem, K.one_mem⟩
  mul_mem := by
    rintro a b ⟨ha, hka⟩ ⟨hb, hkb⟩
    exact ⟨H.mul_mem ha hb, K.mul_mem hka hkb⟩
  inv_mem := by
    rintro a ⟨ha, hka⟩
    exact ⟨H.inv_mem ha, K.inv_mem hka⟩

theorem liftSub_mem_left {H : Subgroup g} {K : Subgroup H.toFinGroup} {x : G}
    (hx : (liftSub K).carrier x) : H.carrier x := hx.1

theorem liftSub_mem_right {H : Subgroup g} {K : Subgroup H.toFinGroup} {x : G}
    (hx : (liftSub K).carrier x) : K.carrier ⟨x, hx.1⟩ := hx.2

/-- Restrict a subgroup `K ≤ G` into `H.toFinGroup` (intersection with `H`). -/
def restrictSub (H K : Subgroup g) : Subgroup H.toFinGroup where
  carrier x := K.carrier x.1
  one_mem := K.one_mem
  mul_mem ha hb := K.mul_mem ha hb
  inv_mem ha := K.inv_mem ha

theorem restrictSub_normal (H : Subgroup g) {K : Subgroup g} (hK : K.IsNormal) :
    (H.restrictSub K).IsNormal := by
  intro ⟨x, _⟩ ⟨n, _⟩ hkn
  exact hK x n hkn

end Subgroup

/-! ## Section 2: Quotient Groups & Group Homomorphisms -/

/-- Group homomorphism between finite groups. -/
structure FinHom {G H : Type} (g : FinGroup G) (h : FinGroup H) where
  toFun : G → H
  map_mul : ∀ a b, toFun (g.mul a b) = h.mul (toFun a) (toFun b)

namespace FinHom

variable {G H K : Type} {g : FinGroup G} {h : FinGroup H} {k : FinGroup K}

theorem map_one (f : FinHom g h) : f.toFun g.one = h.one := by
  apply h.mul_left_cancel (a := f.toFun g.one)
  rw [← f.map_mul, g.one_mul, h.mul_one]

theorem map_inv (f : FinHom g h) (a : G) : f.toFun (g.inv a) = h.inv (f.toFun a) := by
  apply h.eq_inv_of_mul_eq_one
  rw [← f.map_mul, g.inv_mul, f.map_one]

theorem map_conj (f : FinHom g h) (x a : G) :
    f.toFun (g.conj x a) = h.conj (f.toFun x) (f.toFun a) := by
  simp only [FinGroup.conj, f.map_mul, f.map_inv]

theorem map_comm (f : FinHom g h) (a b : G) :
    f.toFun (g.comm a b) = h.comm (f.toFun a) (f.toFun b) := by
  simp only [FinGroup.comm, f.map_mul, f.map_inv]

def comp (f2 : FinHom h k) (f1 : FinHom g h) : FinHom g k where
  toFun x := f2.toFun (f1.toFun x)
  map_mul a b := by rw [f1.map_mul, f2.map_mul]

def ker (f : FinHom g h) : Subgroup g where
  carrier x := f.toFun x = h.one
  one_mem := f.map_one
  mul_mem ha hb := by rw [f.map_mul, ha, hb, h.one_mul]
  inv_mem ha := by rw [f.map_inv, ha, h.inv_one]

theorem ker_normal (f : FinHom g h) : f.ker.IsNormal := by
  intro x n hn
  change f.toFun (g.conj x n) = h.one
  rw [f.map_conj, hn, h.conj_one]

def comap (f : FinHom g h) (S : Subgroup h) : Subgroup g where
  carrier x := S.carrier (f.toFun x)
  one_mem := by rw [f.map_one]; exact S.one_mem
  mul_mem ha hb := by rw [f.map_mul]; exact S.mul_mem ha hb
  inv_mem ha := by rw [f.map_inv]; exact S.inv_mem ha

theorem comap_normal (f : FinHom g h) {S : Subgroup h} (hS : S.IsNormal) :
    (f.comap S).IsNormal := by
  intro x n hn
  change S.carrier (f.toFun (g.conj x n))
  rw [f.map_conj]
  exact hS (f.toFun x) (f.toFun n) hn

def map (f : FinHom g h) (S : Subgroup g) : Subgroup h where
  carrier y := ∃ x, S.carrier x ∧ f.toFun x = y
  one_mem := ⟨g.one, S.one_mem, f.map_one⟩
  mul_mem := by
    rintro _ _ ⟨x1, hx1, rfl⟩ ⟨x2, hx2, rfl⟩
    exact ⟨g.mul x1 x2, S.mul_mem hx1 hx2, f.map_mul x1 x2⟩
  inv_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g.inv x, S.inv_mem hx, f.map_inv x⟩

theorem map_normal_of_surj (f : FinHom g h) (hsurj : ∀ y, ∃ x, f.toFun x = y)
    {S : Subgroup g} (hS : S.IsNormal) : (f.map S).IsNormal := by
  intro y w hw
  rcases hw with ⟨x, hx, rfl⟩
  rcases hsurj y with ⟨z, rfl⟩
  exact ⟨g.conj z x, hS z x hx, f.map_conj z x⟩

/-- Subgroup inclusion homomorphism `H → G`. -/
def incl (H : Subgroup g) : FinHom H.toFinGroup g where
  toFun x := x.1
  map_mul _ _ := rfl

end FinHom

/-- Equivalence relation for quotient by a subgroup `N`. -/
def leftRel {G : Type} {g : FinGroup G} (N : Subgroup g) (a b : G) : Prop :=
  N.carrier (g.mul (g.inv a) b)

theorem leftRel_refl {G : Type} {g : FinGroup G} (N : Subgroup g) (a : G) :
    leftRel N a a := by
  change N.carrier (g.mul (g.inv a) a)
  rw [g.inv_mul]; exact N.one_mem

theorem leftRel_symm {G : Type} {g : FinGroup G} {N : Subgroup g} {a b : G}
    (h : leftRel N a b) : leftRel N b a := by
  have h1 := N.inv_mem h
  rw [g.inv_mul_rev, g.inv_inv] at h1
  exact h1

theorem leftRel_trans {G : Type} {g : FinGroup G} {N : Subgroup g} {a b c : G}
    (h1 : leftRel N a b) (h2 : leftRel N b c) : leftRel N a c := by
  have h3 := N.mul_mem h1 h2
  have heq : g.mul (g.mul (g.inv a) b) (g.mul (g.inv b) c) = g.mul (g.inv a) c := by
    rw [g.mul_assoc (g.inv a) b, ← g.mul_assoc b (g.inv b), g.mul_inv, g.one_mul]
  rw [heq] at h3
  exact h3

def leftSetoid {G : Type} {g : FinGroup G} (N : Subgroup g) : Setoid G where
  r := leftRel N
  iseqv := ⟨leftRel_refl N, leftRel_symm, leftRel_trans⟩

/-- Quotient type `G / N`. -/
abbrev QuotType {G : Type} {g : FinGroup G} (N : Subgroup g) : Type :=
  Quotient (leftSetoid N)

/-- Canonical projection `G → G / N`. -/
abbrev mkQ {G : Type} {g : FinGroup G} (N : Subgroup g) (a : G) : QuotType N :=
  Quotient.mk (leftSetoid N) a

theorem mkQ_eq_iff {G : Type} {g : FinGroup G} {N : Subgroup g} (a b : G) :
    mkQ N a = mkQ N b ↔ leftRel N a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Quotient finite group structure on `G / N` for normal `N`. -/
noncomputable def quotFinGroup {G : Type} {g : FinGroup G} (N : Subgroup g) (hN : N.IsNormal) :
    FinGroup (QuotType N) := by
  have mul_wd : ∀ a1 a2 b1 b2, leftRel N a1 a2 → leftRel N b1 b2 →
      mkQ N (g.mul a1 b1) = mkQ N (g.mul a2 b2) := by
    intro a1 a2 b1 b2 ha hb
    apply Quotient.sound
    change N.carrier (g.mul (g.inv (g.mul a1 b1)) (g.mul a2 b2))
    have h1 : N.carrier (g.conj (g.inv b1) (g.mul (g.inv a1) a2)) := hN _ _ ha
    have h2 := N.mul_mem h1 hb
    have heq : g.mul (g.conj (g.inv b1) (g.mul (g.inv a1) a2)) (g.mul (g.inv b1) b2) =
        g.mul (g.inv (g.mul a1 b1)) (g.mul a2 b2) := by
      simp only [FinGroup.conj, g.inv_inv, g.inv_mul_rev]
      rw [g.mul_assoc (g.mul (g.inv b1) (g.mul (g.inv a1) a2)) b1,
          ← g.mul_assoc b1 (g.inv b1), g.mul_inv, g.one_mul]
      simp only [g.mul_assoc]
    rw [← heq]; exact h2
  have inv_wd : ∀ a b, leftRel N a b → mkQ N (g.inv a) = mkQ N (g.inv b) := by
    intro a b hab
    apply Quotient.sound
    change N.carrier (g.mul (g.inv (g.inv a)) (g.inv b))
    rw [g.inv_inv]
    have h1 := hN a _ (leftRel_symm hab)
    have heq : g.conj a (g.mul (g.inv b) a) = g.mul a (g.inv b) := by
      simp only [FinGroup.conj, g.mul_assoc, g.mul_inv, g.mul_one]
    rw [← heq]; exact h1
  let qmul : QuotType N → QuotType N → QuotType N :=
    Quotient.lift₂ (fun a b => mkQ N (g.mul a b)) (fun a1 b1 a2 b2 ha hb => mul_wd a1 a2 b1 b2 ha hb)
  let qinv : QuotType N → QuotType N :=
    Quotient.lift (fun a => mkQ N (g.inv a)) inv_wd
  let qelems : List (QuotType N) := dedup (g.elems.map (mkQ N))
  refine
    { one := mkQ N g.one
      mul := qmul
      inv := qinv
      mul_assoc := fun a b c => by
        refine Quotient.ind (motive := fun x => qmul (qmul x b) c = qmul x (qmul b c)) (fun x => ?_) a
        refine Quotient.ind (motive := fun y => qmul (qmul (mkQ N x) y) c = qmul (mkQ N x) (qmul y c)) (fun y => ?_) b
        refine Quotient.ind (motive := fun z => qmul (qmul (mkQ N x) (mkQ N y)) z = qmul (mkQ N x) (qmul (mkQ N y) z)) (fun z => ?_) c
        exact congrArg (mkQ N) (g.mul_assoc x y z)
      one_mul := fun a =>
        Quotient.ind (motive := fun x => qmul (mkQ N g.one) x = x)
          (fun x => congrArg (mkQ N) (g.one_mul x)) a
      mul_one := fun a =>
        Quotient.ind (motive := fun x => qmul x (mkQ N g.one) = x)
          (fun x => congrArg (mkQ N) (g.mul_one x)) a
      inv_mul := fun a =>
        Quotient.ind (motive := fun x => qmul (qinv x) x = mkQ N g.one)
          (fun x => congrArg (mkQ N) (g.inv_mul x)) a
      mul_inv := fun a =>
        Quotient.ind (motive := fun x => qmul x (qinv x) = mkQ N g.one)
          (fun x => congrArg (mkQ N) (g.mul_inv x)) a
      elems := qelems
      elems_nodup := nodup_dedup _
      elems_complete := fun q =>
        Quotient.ind (motive := fun u => u ∈ qelems)
          (fun x => mem_dedup.mpr (List.mem_map.mpr ⟨x, g.elems_complete x, rfl⟩)) q }

@[simp]
theorem quotFinGroup_one {G : Type} {g : FinGroup G} (N : Subgroup g) (hN : N.IsNormal) :
    (quotFinGroup N hN).one = mkQ N g.one := rfl

@[simp]
theorem quotFinGroup_mul {G : Type} {g : FinGroup G} (N : Subgroup g) (hN : N.IsNormal) (a b : G) :
    (quotFinGroup N hN).mul (mkQ N a) (mkQ N b) = mkQ N (g.mul a b) := rfl

@[simp]
theorem quotFinGroup_inv {G : Type} {g : FinGroup G} (N : Subgroup g) (hN : N.IsNormal) (a : G) :
    (quotFinGroup N hN).inv (mkQ N a) = mkQ N (g.inv a) := rfl

/-- Canonical quotient homomorphism `G → G / N`. -/
noncomputable def mkQHom {G : Type} {g : FinGroup G} (N : Subgroup g) (hN : N.IsNormal) :
    FinHom g (quotFinGroup N hN) where
  toFun := mkQ N
  map_mul _ _ := rfl

theorem mkQHom_surj {G : Type} {g : FinGroup G} (N : Subgroup g) (hN : N.IsNormal) :
    ∀ q : QuotType N, ∃ x : G, (mkQHom N hN).toFun x = q :=
  fun q => Quotient.ind (motive := fun u => ∃ x : G, mkQ N x = u) (fun x => ⟨x, rfl⟩) q

theorem mkQHom_ker {G : Type} {g : FinGroup G} (N : Subgroup g) (hN : N.IsNormal) :
    (mkQHom N hN).ker = N := by
  ext x
  show mkQ N x = mkQ N g.one ↔ N.carrier x
  rw [mkQ_eq_iff]
  change N.carrier (g.mul (g.inv x) g.one) ↔ N.carrier x
  rw [g.mul_one]
  exact ⟨fun h => by have := N.inv_mem h; rw [g.inv_inv] at this; exact this, fun h => N.inv_mem h⟩

/-- First Isomorphism Theorem (factorization through quotient). -/
noncomputable def quotLiftHom {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (f : FinHom g h) (N : Subgroup g) (hN : N.IsNormal) (hker : N ≤ f.ker) :
    FinHom (quotFinGroup N hN) h where
  toFun := Quotient.lift f.toFun (fun a b hab => by
    have h1 : f.toFun (g.mul (g.inv a) b) = h.one := hker _ hab
    rw [f.map_mul, f.map_inv] at h1
    have h2 := congrArg (h.mul (f.toFun a)) h1
    rw [← h.mul_assoc, h.mul_inv, h.one_mul, h.mul_one] at h2
    exact h2.symm)
  map_mul a b := by
    refine Quotient.ind (motive := fun u =>
      Quotient.lift f.toFun _ ((quotFinGroup N hN).mul u b) =
      h.mul (Quotient.lift f.toFun _ u) (Quotient.lift f.toFun _ b)) (fun x => ?_) a
    refine Quotient.ind (motive := fun v =>
      Quotient.lift f.toFun _ ((quotFinGroup N hN).mul (mkQ N x) v) =
      h.mul (f.toFun x) (Quotient.lift f.toFun _ v)) (fun y => ?_) b
    exact f.map_mul x y

/-- Bijective homomorphism (group isomorphism). -/
structure FinIso {G H : Type} (g : FinGroup G) (h : FinGroup H) where
  toHom : FinHom g h
  invHom : FinHom h g
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

namespace FinIso

def symm {G H : Type} {g : FinGroup G} {h : FinGroup H} (e : FinIso g h) : FinIso h g where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {G H K : Type} {g : FinGroup G} {h : FinGroup H} {k : FinGroup K}
    (e1 : FinIso g h) (e2 : FinIso h k) : FinIso g k where
  toHom := e2.toHom.comp e1.toHom
  invHom := e1.invHom.comp e2.invHom
  left_inv x := by simp [FinHom.comp, e2.left_inv, e1.left_inv]
  right_inv z := by simp [FinHom.comp, e1.right_inv, e2.right_inv]

/-- Build an isomorphism from a bijective homomorphism. -/
noncomputable def ofBijective {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (f : FinHom g h) (hinj : ∀ a b, f.toFun a = f.toFun b → a = b)
    (hsurj : ∀ y, ∃ x, f.toFun x = y) : FinIso g h := by
  let invF : H → G := fun y => Classical.choose (hsurj y)
  have hright : ∀ y, f.toFun (invF y) = y := fun y => Classical.choose_spec (hsurj y)
  have hleft : ∀ x, invF (f.toFun x) = x := fun x => hinj _ _ (hright (f.toFun x))
  refine
    { toHom := f
      invHom :=
        { toFun := invF
          map_mul := fun a b => by
            apply hinj
            rw [f.map_mul, hright, hright, hright] }
      left_inv := hleft
      right_inv := hright }

end FinIso

/-! ## Section 3: Nilpotency, Fitting's Theorem, Fitting Series & Theorem 1 (Truncation) -/

/-- Upper central series `Z_k(G)` defined recursively. -/
def inUpperCentral {G : Type} (g : FinGroup G) : Nat → G → Prop
  | 0, x => x = g.one
  | k + 1, x => ∀ y : G, inUpperCentral g k (g.comm x y)

theorem inUpperCentral_one {G : Type} (g : FinGroup G) (k : Nat) :
    inUpperCentral g k g.one := by
  induction k with
  | zero => rfl
  | succ k ih => intro y; rw [g.comm_one_left]; exact ih

theorem inUpperCentral_mono {G : Type} (g : FinGroup G) {k : Nat} {x : G}
    (h : inUpperCentral g k x) : inUpperCentral g (k + 1) x := by
  induction k generalizing x with
  | zero =>
    intro y; change x = g.one at h; rw [h, g.comm_one_left]; rfl
  | succ k ih => intro y; exact ih (h y)

theorem inUpperCentral_le {G : Type} (g : FinGroup G) {j k : Nat} (hjk : j ≤ k) {x : G}
    (h : inUpperCentral g j x) : inUpperCentral g k x := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact inUpperCentral_mono g ih

theorem inUpperCentral_conj {G : Type} (g : FinGroup G) (k : Nat) (z x : G)
    (hx : inUpperCentral g k x) : inUpperCentral g k (g.conj z x) := by
  induction k generalizing x with
  | zero => change x = g.one at hx; change g.conj z x = g.one; rw [hx, g.conj_one]
  | succ k ih =>
    intro y
    have h1 := ih (g.comm x (g.conj (g.inv z) y)) (hx (g.conj (g.inv z) y))
    rw [g.conj_comm, g.conj_cancel_inv] at h1
    exact h1

theorem inUpperCentral_mul_inv {G : Type} (g : FinGroup G) (k : Nat) :
    (∀ a b, inUpperCentral g k a → inUpperCentral g k b → inUpperCentral g k (g.mul a b)) ∧
    (∀ a, inUpperCentral g k a → inUpperCentral g k (g.inv a)) := by
  induction k with
  | zero =>
    constructor
    · intro a b ha hb; change a = g.one at ha; change b = g.one at hb
      change g.mul a b = g.one; rw [ha, hb, g.one_mul]
    · intro a ha; change a = g.one at ha; change g.inv a = g.one; rw [ha, g.inv_one]
  | succ k ih =>
    constructor
    · intro a b ha hb y
      rw [g.comm_mul_left]
      exact ih.1 _ _ (inUpperCentral_conj g k (g.inv b) _ (ha y)) (hb y)
    · intro a ha y
      rw [g.comm_inv_left]
      exact inUpperCentral_conj g k a _ (ih.2 _ (ha y))

theorem inUpperCentral_mul {G : Type} (g : FinGroup G) {k : Nat} {a b : G}
    (ha : inUpperCentral g k a) (hb : inUpperCentral g k b) :
    inUpperCentral g k (g.mul a b) :=
  (inUpperCentral_mul_inv g k).1 a b ha hb

theorem inUpperCentral_inv {G : Type} (g : FinGroup G) {k : Nat} {a : G}
    (ha : inUpperCentral g k a) : inUpperCentral g k (g.inv a) :=
  (inUpperCentral_mul_inv g k).2 a ha

/-- A finite group `G` is nilpotent iff `Z_n(G) = G` for some `n`. -/
def IsNilpotent {G : Type} (g : FinGroup G) : Prop :=
  ∃ n : Nat, ∀ x : G, inUpperCentral g n x

/-- A subgroup `H ≤ G` is nilpotent iff its induced group is nilpotent. -/
def Subgroup.IsNilpotent {G : Type} {g : FinGroup G} (H : Subgroup g) : Prop :=
  Kourovka19_82.IsNilpotent H.toFinGroup

theorem isNilpotent_of_surj {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (f : FinHom g h) (hsurj : ∀ y, ∃ x, f.toFun x = y) (hg : IsNilpotent g) :
    IsNilpotent h := by
  have hstep : ∀ k x, inUpperCentral g k x → inUpperCentral h k (f.toFun x) := by
    intro k
    induction k with
    | zero => intro x hx; change x = g.one at hx; subst hx; exact f.map_one
    | succ k ih =>
      intro x hx y
      rcases hsurj y with ⟨z, rfl⟩
      rw [← f.map_comm]
      exact ih (g.comm x z) (hx z)
  rcases hg with ⟨n, hn⟩
  refine ⟨n, fun y => ?_⟩
  rcases hsurj y with ⟨x, rfl⟩
  exact hstep n x (hn x)

theorem isNilpotent_of_inj {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (f : FinHom g h) (hinj : ∀ a b, f.toFun a = f.toFun b → a = b) (hh : IsNilpotent h) :
    IsNilpotent g := by
  have hstep : ∀ k x, inUpperCentral h k (f.toFun x) → inUpperCentral g k x := by
    intro k
    induction k with
    | zero => intro x hx; apply hinj; rw [f.map_one]; exact hx
    | succ k ih =>
      intro x hx y; apply ih; rw [f.map_comm]; exact hx (f.toFun y)
  rcases hh with ⟨n, hn⟩
  exact ⟨n, fun x => hstep n x (hn (f.toFun x))⟩

theorem isNilpotent_of_iso {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (e : FinIso g h) (hg : IsNilpotent g) : IsNilpotent h :=
  isNilpotent_of_surj e.toHom (fun y => ⟨e.invHom.toFun y, e.right_inv y⟩) hg

theorem isNilpotent_subgroup {G : Type} {g : FinGroup G} {H K : Subgroup g}
    (hle : H ≤ K) (hK : K.IsNilpotent) : H.IsNilpotent :=
  isNilpotent_of_inj
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩, map_mul := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (congrArg (fun z => z.1) hab))
    hK

theorem isNilpotent_bot {G : Type} (g : FinGroup G) : (Subgroup.bot g).IsNilpotent :=
  ⟨0, fun ⟨_, hx⟩ => Subtype.ext hx⟩

/-- Central extension preserves nilpotency: if `N ≤ Z(G)` and `G / N` is nilpotent, then `G` is nilpotent. -/
theorem isNilpotent_of_central_quotient {G : Type} {g : FinGroup G}
    (N : Subgroup g) (hN : N.IsNormal)
    (hZ : ∀ n y, N.carrier n → g.mul n y = g.mul y n)
    (hq : IsNilpotent (quotFinGroup N hN)) : IsNilpotent g := by
  have hlift : ∀ k x, inUpperCentral (quotFinGroup N hN) k (mkQ N x) →
      inUpperCentral g (k + 1) x := by
    intro k
    induction k with
    | zero =>
      intro x hx y
      have hker : (mkQHom N hN).ker.carrier x := hx
      rw [mkQHom_ker] at hker
      exact (g.comm_eq_one_iff x y).mpr (hZ x y hker)
    | succ k ih =>
      intro x hx y
      apply ih
      have h1 : inUpperCentral (quotFinGroup N hN) k
          ((quotFinGroup N hN).comm (mkQ N x) (mkQ N y)) := hx (mkQ N y)
      have h2 : mkQ N (g.comm x y) = (quotFinGroup N hN).comm (mkQ N x) (mkQ N y) :=
        (mkQHom N hN).map_comm x y
      rw [← h2] at h1
      exact h1
  rcases hq with ⟨n, hn⟩
  exact ⟨n + 1, fun x => hlift n x (hn (mkQ N x))⟩

/-- `Z_k(A)` is preserved by ambient conjugation when `A ◁ G`. -/
theorem inUpperCentral_normal_conj {G : Type} {g : FinGroup G}
    {A : Subgroup g} (hA : A.IsNormal) (k : Nat) (x : G)
    (a : {u : G // A.carrier u}) (ha : inUpperCentral A.toFinGroup k a) :
    inUpperCentral A.toFinGroup k ⟨g.conj x a.1, hA x a.1 a.2⟩ := by
  induction k generalizing a with
  | zero =>
    have ha1 : a.1 = g.one := congrArg Subtype.val ha
    apply Subtype.ext; change g.conj x a.1 = g.one; rw [ha1, g.conj_one]
  | succ k ih =>
    intro ⟨b, hb⟩
    have hb' : A.carrier (g.conj (g.inv x) b) := hA (g.inv x) b hb
    have hcmem : A.carrier (g.comm a.1 (g.conj (g.inv x) b)) :=
      A.mul_mem (A.mul_mem (A.inv_mem a.2) (A.inv_mem hb')) (A.mul_mem a.2 hb')
    have hstep := ih ⟨g.comm a.1 (g.conj (g.inv x) b), hcmem⟩ (ha ⟨_, hb'⟩)
    have heq : (⟨g.conj x (g.comm a.1 (g.conj (g.inv x) b)), hA x _ hcmem⟩ : {u : G // A.carrier u}) =
        A.toFinGroup.comm ⟨g.conj x a.1, hA x a.1 a.2⟩ ⟨b, hb⟩ := by
      apply Subtype.ext
      change g.conj x (g.comm a.1 (g.conj (g.inv x) b)) = g.comm (g.conj x a.1) b
      rw [g.conj_comm, g.conj_cancel_inv]
    rw [← heq]; exact hstep

/-- If `a ∈ Z_k(A)` with `A ◁ G`, then `[a, y] ∈ Z_k(A)` for every `y ∈ G`. -/
theorem inUpperCentral_normal_comm {G : Type} {g : FinGroup G}
    {A : Subgroup g} (hA : A.IsNormal) (k : Nat)
    (a : {u : G // A.carrier u}) (ha : inUpperCentral A.toFinGroup k a) (y : G) :
    inUpperCentral A.toFinGroup k ⟨g.comm a.1 y, Subgroup.comm_mem_of_normal_left hA a.2 y⟩ := by
  have h1 := inUpperCentral_inv A.toFinGroup ha
  have h2 := inUpperCentral_normal_conj hA k (g.inv y) a ha
  have h3 := inUpperCentral_mul A.toFinGroup h1 h2
  have heq : A.toFinGroup.mul (A.toFinGroup.inv a) ⟨g.conj (g.inv y) a.1, hA (g.inv y) a.1 a.2⟩ =
      ⟨g.comm a.1 y, Subgroup.comm_mem_of_normal_left hA a.2 y⟩ := by
    apply Subtype.ext
    change g.mul (g.inv a.1) (g.conj (g.inv y) a.1) = g.comm a.1 y
    simp only [FinGroup.conj, FinGroup.comm, g.inv_inv, g.mul_assoc]
  rw [← heq]; exact h3

/-- Fitting's Theorem: the product of two normal nilpotent subgroups is nilpotent. -/
theorem fitting_mulNormal {G : Type} {g : FinGroup G} {M N : Subgroup g}
    (hM : M.IsNormal) (hN : N.IsNormal)
    (hMnil : M.IsNilpotent) (hNnil : N.IsNilpotent) :
    (M.mulNormal N hN).IsNilpotent := by
  let P := M.mulNormal N hN
  have hMP : M ≤ P := Subgroup.le_mulNormal_left hN
  have hNP : N ≤ P := Subgroup.le_mulNormal_right hN
  have h_inter : ∀ s i j, i + j = s →
      ∀ (x : G) (hm : M.carrier x) (hn : N.carrier x),
      inUpperCentral M.toFinGroup i ⟨x, hm⟩ →
      inUpperCentral N.toFinGroup j ⟨x, hn⟩ →
      inUpperCentral P.toFinGroup (if i = 0 ∨ j = 0 then 0 else i + j - 1) ⟨x, hMP x hm⟩ := by
    intro s
    induction s with
    | zero =>
      intro i j hij x hm _ hmi _
      have hi : i = 0 := by omega
      subst hi
      simp only [true_or, ↓reduceIte]
      have hx1 : x = g.one := congrArg Subtype.val hmi
      exact Subtype.ext hx1
    | succ s ih =>
      intro i j hij x hm hn hmi hnj
      by_cases hi0 : i = 0
      · subst hi0; simp only [true_or, ↓reduceIte]
        have hx1 : x = g.one := congrArg Subtype.val hmi
        exact Subtype.ext hx1
      · by_cases hj0 : j = 0
        · subst hj0; simp only [or_true, ↓reduceIte]
          have hx1 : x = g.one := congrArg Subtype.val hnj
          exact Subtype.ext hx1
        · have hne : ¬ (i = 0 ∨ j = 0) := by omega
          simp only [hne, ↓reduceIte]
          have hsub : i + j - 1 = s := by omega
          rw [hsub]
          cases s with
          | zero => omega
          | succ s' =>
            intro ⟨y, hy⟩
            rcases hy with ⟨m, n, hm_m, hn_n, rfl⟩
            have hcomm_eq : P.toFinGroup.comm ⟨x, hMP x hm⟩ ⟨g.mul m n, ⟨m, n, hm_m, hn_n, rfl⟩⟩ =
                P.toFinGroup.mul
                  ⟨g.comm x n, hMP _ (Subgroup.comm_mem_of_normal_left hM hm n)⟩
                  ⟨g.conj (g.inv n) (g.comm x m), hMP _ (hM (g.inv n) _ (Subgroup.comm_mem_of_normal_left hM hm m))⟩ := by
              apply Subtype.ext; exact g.comm_mul_right x m n
            rw [hcomm_eq]
            apply inUpperCentral_mul P.toFinGroup
            · have hxnM : inUpperCentral M.toFinGroup i ⟨g.comm x n, Subgroup.comm_mem_of_normal_left hM hm n⟩ :=
                inUpperCentral_normal_comm hM i ⟨x, hm⟩ hmi n
              have hxnN : inUpperCentral N.toFinGroup (j - 1) ⟨g.comm x n, Subgroup.comm_mem_of_normal_right hN x hn_n⟩ := by
                cases j with
                | zero => contradiction
                | succ j' => exact hnj ⟨n, hn_n⟩
              have hrec := ih i (j - 1) (by omega) (g.comm x n)
                (Subgroup.comm_mem_of_normal_left hM hm n)
                (Subgroup.comm_mem_of_normal_right hN x hn_n) hxnM hxnN
              apply inUpperCentral_le P.toFinGroup _ hrec
              split <;> omega
            · have hxmM : inUpperCentral M.toFinGroup (i - 1) ⟨g.comm x m, Subgroup.comm_mem_of_normal_right hM x hm_m⟩ := by
                cases i with
                | zero => contradiction
                | succ i' => exact hmi ⟨m, hm_m⟩
              have hxmM' := inUpperCentral_normal_conj hM (i - 1) (g.inv n) _ hxmM
              have hxmN : inUpperCentral N.toFinGroup j ⟨g.comm x m, Subgroup.comm_mem_of_normal_left hN hn m⟩ :=
                inUpperCentral_normal_comm hN j ⟨x, hn⟩ hnj m
              have hxmN' := inUpperCentral_normal_conj hN j (g.inv n) _ hxmN
              have hrec := ih (i - 1) j (by omega) (g.conj (g.inv n) (g.comm x m))
                (hM (g.inv n) _ (Subgroup.comm_mem_of_normal_right hM x hm_m))
                (hN (g.inv n) _ (Subgroup.comm_mem_of_normal_left hN hn m)) hxmM' hxmN'
              apply inUpperCentral_le P.toFinGroup _ hrec
              split <;> omega
  rcases hMnil with ⟨cM, hcM⟩
  rcases hNnil with ⟨cN, hcN⟩
  have hM_in_P : ∀ i (x : G) (hm : M.carrier x),
      inUpperCentral M.toFinGroup i ⟨x, hm⟩ →
      inUpperCentral P.toFinGroup (i + cN) ⟨x, hMP x hm⟩ := by
    intro i
    induction i with
    | zero =>
      intro x hm h0
      have hx1 : x = g.one := congrArg Subtype.val h0
      have heq : (⟨x, hMP x hm⟩ : {u : G // P.carrier u}) = P.toFinGroup.one := Subtype.ext hx1
      rw [heq, Nat.zero_add]; exact inUpperCentral_one P.toFinGroup cN
    | succ i ih =>
      intro x hm hmi
      rw [Nat.succ_add]
      intro ⟨y, hy⟩
      rcases hy with ⟨m, n, hm_m, hn_n, rfl⟩
      have hcomm_eq : P.toFinGroup.comm ⟨x, hMP x hm⟩ ⟨g.mul m n, ⟨m, n, hm_m, hn_n, rfl⟩⟩ =
          P.toFinGroup.mul
            ⟨g.comm x n, hMP _ (Subgroup.comm_mem_of_normal_left hM hm n)⟩
            ⟨g.conj (g.inv n) (g.comm x m), hMP _ (hM (g.inv n) _ (Subgroup.comm_mem_of_normal_left hM hm m))⟩ := by
        apply Subtype.ext; exact g.comm_mul_right x m n
      rw [hcomm_eq]
      apply inUpperCentral_mul P.toFinGroup
      · have hxnM := inUpperCentral_normal_comm hM (i + 1) ⟨x, hm⟩ hmi n
        have hxnN := hcN ⟨g.comm x n, Subgroup.comm_mem_of_normal_right hN x hn_n⟩
        have hrec := h_inter ((i + 1) + cN) (i + 1) cN rfl (g.comm x n)
          (Subgroup.comm_mem_of_normal_left hM hm n)
          (Subgroup.comm_mem_of_normal_right hN x hn_n) hxnM hxnN
        apply inUpperCentral_le P.toFinGroup _ hrec
        split <;> omega
      · have hxmM := inUpperCentral_normal_conj hM i (g.inv n)
          ⟨g.comm x m, Subgroup.comm_mem_of_normal_right hM x hm_m⟩ (hmi ⟨m, hm_m⟩)
        exact ih _ _ hxmM
  have hN_in_P : ∀ j (x : G) (hn : N.carrier x),
      inUpperCentral N.toFinGroup j ⟨x, hn⟩ →
      inUpperCentral P.toFinGroup (cM + j) ⟨x, hNP x hn⟩ := by
    intro j
    induction j with
    | zero =>
      intro x hn h0
      have hx1 : x = g.one := congrArg Subtype.val h0
      have heq : (⟨x, hNP x hn⟩ : {u : G // P.carrier u}) = P.toFinGroup.one := Subtype.ext hx1
      rw [heq]; exact inUpperCentral_one P.toFinGroup cM
    | succ j ih =>
      intro x hn hnj
      rw [Nat.add_succ]
      intro ⟨y, hy⟩
      rcases hy with ⟨m, n, hm_m, hn_n, rfl⟩
      have hcomm_eq : P.toFinGroup.comm ⟨x, hNP x hn⟩ ⟨g.mul m n, ⟨m, n, hm_m, hn_n, rfl⟩⟩ =
          P.toFinGroup.mul
            ⟨g.comm x n, hNP _ (Subgroup.comm_mem_of_normal_left hN hn n)⟩
            ⟨g.conj (g.inv n) (g.comm x m), hNP _ (hN (g.inv n) _ (Subgroup.comm_mem_of_normal_left hN hn m))⟩ := by
        apply Subtype.ext; exact g.comm_mul_right x m n
      rw [hcomm_eq]
      apply inUpperCentral_mul P.toFinGroup
      · exact ih _ _ (hnj ⟨n, hn_n⟩)
      · have hxmM := hcM ⟨g.conj (g.inv n) (g.comm x m), hM (g.inv n) _ (Subgroup.comm_mem_of_normal_right hM x hm_m)⟩
        have hxmN := inUpperCentral_normal_conj hN (j + 1) (g.inv n) _
          (inUpperCentral_normal_comm hN (j + 1) ⟨x, hn⟩ hnj m)
        have hrec := h_inter (cM + (j + 1)) cM (j + 1) rfl (g.conj (g.inv n) (g.comm x m))
          (hM (g.inv n) _ (Subgroup.comm_mem_of_normal_right hM x hm_m))
          (hN (g.inv n) _ (Subgroup.comm_mem_of_normal_left hN hn m)) hxmM hxmN
        apply inUpperCentral_le P.toFinGroup _ hrec
        split <;> omega
  refine ⟨cM + cN, fun ⟨x, hx⟩ => ?_⟩
  rcases hx with ⟨m, n, hm, hn, rfl⟩
  exact inUpperCentral_mul P.toFinGroup (hM_in_P cM m hm (hcM ⟨m, hm⟩)) (hN_in_P cN n hn (hcN ⟨n, hn⟩))

/-- The Fitting subgroup `F(G)`: union (equivalently, product) of all normal nilpotent subgroups. -/
def fittingSubgroup {G : Type} (g : FinGroup G) : Subgroup g where
  carrier x := ∃ N : Subgroup g, N.IsNormal ∧ N.IsNilpotent ∧ N.carrier x
  one_mem := ⟨Subgroup.bot g, Subgroup.bot_normal g, isNilpotent_bot g, rfl⟩
  mul_mem := by
    rintro a b ⟨M, hM, hMnil, ha⟩ ⟨N, hN, hNnil, hb⟩
    exact ⟨M.mulNormal N hN, Subgroup.mulNormal_normal hM hN, fitting_mulNormal hM hN hMnil hNnil,
      ⟨a, b, ha, hb, rfl⟩⟩
  inv_mem := by
    rintro a ⟨M, hM, hMnil, ha⟩
    exact ⟨M, hM, hMnil, M.inv_mem ha⟩

theorem fittingSubgroup_normal {G : Type} (g : FinGroup G) : (fittingSubgroup g).IsNormal := by
  intro x n ⟨M, hM, hMnil, hn⟩
  exact ⟨M, hM, hMnil, hM x n hn⟩

theorem le_fittingSubgroup {G : Type} {g : FinGroup G} {N : Subgroup g}
    (hN : N.IsNormal) (hNnil : N.IsNilpotent) : N ≤ fittingSubgroup g :=
  fun _ hx => ⟨N, hN, hNnil, hx⟩

theorem fittingSubgroup_nilpotent {G : Type} (g : FinGroup G) : (fittingSubgroup g).IsNilpotent := by
  have hcover : ∀ l : List G, (∀ x ∈ l, (fittingSubgroup g).carrier x) →
      ∃ N : Subgroup g, N.IsNormal ∧ N.IsNilpotent ∧ ∀ x ∈ l, N.carrier x := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨Subgroup.bot g, Subgroup.bot_normal g, isNilpotent_bot g, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro hall
      rcases hall a List.mem_cons_self with ⟨M, hM, hMnil, ha⟩
      rcases ih (fun x hx => hall x (List.mem_cons_of_mem a hx)) with ⟨N, hN, hNnil, ht⟩
      refine ⟨M.mulNormal N hN, Subgroup.mulNormal_normal hM hN, fitting_mulNormal hM hN hMnil hNnil, ?_⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hxa => subst hxa; exact Subgroup.le_mulNormal_left hN _ ha
      | inr hxt => exact Subgroup.le_mulNormal_right hN x (ht x hxt)
  let flist := g.elems.filter (fun x => decide ((fittingSubgroup g).carrier x))
  rcases hcover flist (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) with ⟨N, hN, hNnil, hsub⟩
  have heq : fittingSubgroup g = N := by
    apply Subgroup.le_antisymm
    · intro x hx
      exact hsub x (List.mem_filter.mpr ⟨g.elems_complete x, decide_eq_true hx⟩)
    · exact le_fittingSubgroup hN hNnil
  rw [heq]; exact hNnil

/-- `F(G) = G` iff `G` is nilpotent. -/
theorem fittingSubgroup_eq_top_iff {G : Type} (g : FinGroup G) :
    fittingSubgroup g = Subgroup.top g ↔ IsNilpotent g := by
  constructor
  · intro htop
    have hnil := fittingSubgroup_nilpotent g
    rw [htop] at hnil
    exact isNilpotent_of_surj (FinHom.incl (Subgroup.top g)) (fun y => ⟨⟨y, trivial⟩, rfl⟩) hnil
  · intro hnil
    apply Subgroup.le_antisymm (fun _ _ => trivial)
    apply le_fittingSubgroup (Subgroup.top_normal g)
    exact isNilpotent_of_inj (FinHom.incl (Subgroup.top g))
      (fun _ _ hab => Subtype.ext hab) hnil

/-- Fitting subgroup is characteristic: preserved under isomorphisms. -/
theorem fittingSubgroup_map_iso {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (e : FinIso g h) : e.toHom.map (fittingSubgroup g) = fittingSubgroup h := by
  apply Subgroup.le_antisymm
  · apply le_fittingSubgroup
    · exact e.toHom.map_normal_of_surj (fun y => ⟨e.invHom.toFun y, e.right_inv y⟩) (fittingSubgroup_normal g)
    · have hsurj : ∀ y : {u : H // (e.toHom.map (fittingSubgroup g)).carrier u},
          ∃ x : {u : G // (fittingSubgroup g).carrier u},
          (⟨e.toHom.toFun x.1, ⟨x.1, x.2, rfl⟩⟩ : {u : H // (e.toHom.map (fittingSubgroup g)).carrier u}) = y := by
        rintro ⟨y, ⟨x, hx, rfl⟩⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      exact isNilpotent_of_surj
        { toFun := fun x => ⟨e.toHom.toFun x.1, ⟨x.1, x.2, rfl⟩⟩
          map_mul := fun a b => Subtype.ext (e.toHom.map_mul a.1 b.1) }
        hsurj (fittingSubgroup_nilpotent g)
  · intro y hy
    refine ⟨e.invHom.toFun y, ?_, e.right_inv y⟩
    have hinv_le : e.invHom.map (fittingSubgroup h) ≤ fittingSubgroup g := by
      apply le_fittingSubgroup
      · exact e.invHom.map_normal_of_surj (fun x => ⟨e.toHom.toFun x, e.left_inv x⟩) (fittingSubgroup_normal h)
      · have hsurj : ∀ x : {u : G // (e.invHom.map (fittingSubgroup h)).carrier u},
            ∃ y : {u : H // (fittingSubgroup h).carrier u},
            (⟨e.invHom.toFun y.1, ⟨y.1, y.2, rfl⟩⟩ : {u : G // (e.invHom.map (fittingSubgroup h)).carrier u}) = x := by
          rintro ⟨x, ⟨y, hy', rfl⟩⟩
          exact ⟨⟨y, hy'⟩, rfl⟩
        exact isNilpotent_of_surj
          { toFun := fun y => ⟨e.invHom.toFun y.1, ⟨y.1, y.2, rfl⟩⟩
            map_mul := fun a b => Subtype.ext (e.invHom.map_mul a.1 b.1) }
          hsurj (fittingSubgroup_nilpotent h)
    exact hinv_le _ ⟨y, hy, rfl⟩

/-- Fitting subgroup of a normal subgroup `N ◁ G` equals `F(G) ∩ N`. -/
theorem fittingSubgroup_normal_sub {G : Type} {g : FinGroup G}
    {N : Subgroup g} (hN : N.IsNormal) :
    Subgroup.liftSub (fittingSubgroup N.toFinGroup) = (fittingSubgroup g).inter N := by
  apply Subgroup.le_antisymm
  · intro x ⟨hxN, hxF⟩
    refine ⟨?_, hxN⟩
    have hFN_norm : (Subgroup.liftSub (fittingSubgroup N.toFinGroup)).IsNormal := by
      intro z y ⟨hyN, hyF⟩
      refine ⟨hN z y hyN, ?_⟩
      let conjAuto : FinIso N.toFinGroup N.toFinGroup :=
        { toHom :=
            { toFun := fun a => ⟨g.conj z a.1, hN z a.1 a.2⟩
              map_mul := fun a b => Subtype.ext (g.conj_mul z a.1 b.1) }
          invHom :=
            { toFun := fun a => ⟨g.conj (g.inv z) a.1, hN (g.inv z) a.1 a.2⟩
              map_mul := fun a b => Subtype.ext (g.conj_mul (g.inv z) a.1 b.1) }
          left_inv := fun a => Subtype.ext (g.conj_inv_cancel z a.1)
          right_inv := fun a => Subtype.ext (g.conj_cancel_inv z a.1) }
      have hmap := fittingSubgroup_map_iso conjAuto
      have hmem : (conjAuto.toHom.map (fittingSubgroup N.toFinGroup)).carrier ⟨g.conj z y, hN z y hyN⟩ :=
        ⟨⟨y, hyN⟩, hyF, rfl⟩
      rw [hmap] at hmem
      exact hmem
    have hFN_nil : (Subgroup.liftSub (fittingSubgroup N.toFinGroup)).IsNilpotent := by
      exact isNilpotent_of_inj
        { toFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
          map_mul := fun _ _ => rfl }
        (fun _ _ hab => Subtype.ext (congrArg (fun z => z.1.1) hab))
        (fittingSubgroup_nilpotent N.toFinGroup)
    exact le_fittingSubgroup hFN_norm hFN_nil x ⟨hxN, hxF⟩
  · intro x ⟨hxF, hxN⟩
    refine ⟨hxN, ?_⟩
    have hres_norm : (N.restrictSub (fittingSubgroup g)).IsNormal :=
      N.restrictSub_normal (fittingSubgroup_normal g)
    have hres_nil : (N.restrictSub (fittingSubgroup g)).IsNilpotent :=
      isNilpotent_of_inj
        { toFun := fun u => ⟨u.1.1, u.2⟩
          map_mul := fun _ _ => rfl }
        (fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hab)))
        (fittingSubgroup_nilpotent g)
    exact le_fittingSubgroup hres_norm hres_nil ⟨x, hxN⟩ hxF

/-- The Fitting series `F_k(G)` bundled with normality proofs. -/
noncomputable def fittingSeriesBundle {G : Type} (g : FinGroup G) :
    Nat → { N : Subgroup g // N.IsNormal }
  | 0 => ⟨Subgroup.bot g, Subgroup.bot_normal g⟩
  | k + 1 =>
    let prev := fittingSeriesBundle g k
    let qg := quotFinGroup prev.1 prev.2
    let π := mkQHom prev.1 prev.2
    ⟨π.comap (fittingSubgroup qg), π.comap_normal (fittingSubgroup_normal qg)⟩

noncomputable def fittingSeries {G : Type} (g : FinGroup G) (k : Nat) : Subgroup g :=
  (fittingSeriesBundle g k).1

theorem fittingSeries_normal {G : Type} (g : FinGroup G) (k : Nat) :
    (fittingSeries g k).IsNormal :=
  (fittingSeriesBundle g k).2

theorem fittingSeries_zero {G : Type} (g : FinGroup G) :
    fittingSeries g 0 = Subgroup.bot g := rfl

theorem fittingSeries_succ {G : Type} (g : FinGroup G) (k : Nat) :
    fittingSeries g (k + 1) =
      (mkQHom (fittingSeries g k) (fittingSeries_normal g k)).comap
        (fittingSubgroup (quotFinGroup (fittingSeries g k) (fittingSeries_normal g k))) := rfl

theorem fittingSeries_mono_step {G : Type} (g : FinGroup G) (k : Nat) :
    fittingSeries g k ≤ fittingSeries g (k + 1) := by
  intro x hx
  rw [fittingSeries_succ]
  show (fittingSubgroup (quotFinGroup (fittingSeries g k) (fittingSeries_normal g k))).carrier
    (mkQ (fittingSeries g k) x)
  have h1 : mkQ (fittingSeries g k) x = mkQ (fittingSeries g k) g.one := by
    rw [mkQ_eq_iff]; change (fittingSeries g k).carrier (g.mul (g.inv x) g.one)
    rw [g.mul_one]; exact (fittingSeries g k).inv_mem hx
  rw [h1]
  exact (fittingSubgroup _).one_mem

theorem fittingSeries_mono {G : Type} (g : FinGroup G) {j k : Nat} (hjk : j ≤ k) :
    fittingSeries g j ≤ fittingSeries g k := by
  induction hjk with
  | refl => exact Subgroup.le_refl _
  | step _ ih => exact Subgroup.le_trans ih (fittingSeries_mono_step g _)

theorem fittingSeries_one {G : Type} (g : FinGroup G) :
    fittingSeries g 1 = fittingSubgroup g := by
  let e : FinIso g (quotFinGroup (Subgroup.bot g) (Subgroup.bot_normal g)) :=
    FinIso.ofBijective (mkQHom (Subgroup.bot g) (Subgroup.bot_normal g))
      (fun a b hab => by
        have hab' : mkQ (Subgroup.bot g) a = mkQ (Subgroup.bot g) b := hab
        rw [mkQ_eq_iff] at hab'
        change g.mul (g.inv a) b = g.one at hab'
        have := congrArg (g.mul a) hab'
        rw [← g.mul_assoc, g.mul_inv, g.one_mul, g.mul_one] at this
        exact this.symm)
      (mkQHom_surj _ _)
  have hmap := fittingSubgroup_map_iso e
  ext x
  constructor
  · intro hx
    have hx' : (fittingSubgroup (quotFinGroup (Subgroup.bot g) (Subgroup.bot_normal g))).carrier (e.toHom.toFun x) := hx
    rw [← hmap] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    have hxy : y = x := by
      have := congrArg e.invHom.toFun hyx
      rw [e.left_inv, e.left_inv] at this; exact this
    rw [← hxy]; exact hy
  · intro hx
    show (fittingSubgroup (quotFinGroup (Subgroup.bot g) (Subgroup.bot_normal g))).carrier (e.toHom.toFun x)
    rw [← hmap]
    exact ⟨x, hx, rfl⟩

/-- A finite group is solvable iff `F_k(G) = G` for some `k`. -/
def IsSolvable {G : Type} (g : FinGroup G) : Prop :=
  ∃ k : Nat, fittingSeries g k = Subgroup.top g

/-- `G` has exact Fitting height `h`. -/
def HasFittingHeight {G : Type} (g : FinGroup G) (h : Nat) : Prop :=
  fittingSeries g h = Subgroup.top g ∧ ∀ k < h, fittingSeries g k ≠ Subgroup.top g

theorem hasFittingHeight_unique {G : Type} {g : FinGroup G} {h1 h2 : Nat}
    (H1 : HasFittingHeight g h1) (H2 : HasFittingHeight g h2) : h1 = h2 := by
  by_cases hlt : h1 < h2
  · exact absurd H1.1 (H2.2 h1 hlt)
  · by_cases hgt : h2 < h1
    · exact absurd H2.1 (H1.2 h2 hgt)
    · omega

theorem exists_hasFittingHeight_of_solvable {G : Type} {g : FinGroup G} (h : IsSolvable g) :
    ∃ m, HasFittingHeight g m :=
  exists_min_nat h

/-- Key isomorphism: for `M ◁ G` and `N ◁ G` with `M ≤ N`, `N / M` is isomorphic to `π(N) ≤ G / M`. -/
noncomputable def quotSubgroupIso {G : Type} {g : FinGroup G}
    {M N : Subgroup g} (hM : M.IsNormal) (_hN : N.IsNormal) (_hMN : M ≤ N) :
    FinIso (quotFinGroup (N.restrictSub M) (N.restrictSub_normal hM))
           ((mkQHom M hM).map N).toFinGroup := by
  let π := mkQHom M hM
  let f : FinHom N.toFinGroup (π.map N).toFinGroup :=
    { toFun := fun x => ⟨π.toFun x.1, ⟨x.1, x.2, rfl⟩⟩
      map_mul := fun a b => Subtype.ext (π.map_mul a.1 b.1) }
  have hker : N.restrictSub M ≤ f.ker := by
    intro ⟨x, _⟩ hxM
    apply Subtype.ext
    show mkQ M x = mkQ M g.one
    rw [mkQ_eq_iff]; change M.carrier (g.mul (g.inv x) g.one)
    rw [g.mul_one]; exact M.inv_mem hxM
  let qf := quotLiftHom f (N.restrictSub M) (N.restrictSub_normal hM) hker
  refine FinIso.ofBijective qf ?_ ?_
  · intro a b hab
    refine Quotient.ind (motive := fun u => qf.toFun u = qf.toFun b → u = b) (fun ⟨x, hx⟩ => ?_) a hab
    refine Quotient.ind (motive := fun v => qf.toFun (mkQ (N.restrictSub M) ⟨x, hx⟩) = qf.toFun v → mkQ (N.restrictSub M) ⟨x, hx⟩ = v) (fun ⟨y, hy⟩ => ?_) b
    intro hxy
    apply Quotient.sound
    have h1 : mkQ M x = mkQ M y := congrArg Subtype.val hxy
    exact (mkQ_eq_iff x y).mp h1
  · rintro ⟨q, ⟨x, hx, rfl⟩⟩
    exact ⟨mkQ (N.restrictSub M) ⟨x, hx⟩, rfl⟩

/-- Fitting series of a normal subgroup `N ◁ G` satisfies `F_j(N) = F_j(G) ∩ N` when `F_j(G) ≤ N`. -/
theorem fittingSeries_normal_sub_eq {G : Type} {g : FinGroup G}
    {N : Subgroup g} (hN : N.IsNormal) :
    ∀ j, fittingSeries g j ≤ N → Subgroup.liftSub (fittingSeries N.toFinGroup j) = fittingSeries g j := by
  intro j
  induction j with
  | zero =>
    intro _
    ext x
    constructor
    · rintro ⟨_, h⟩; exact congrArg Subtype.val h
    · intro h; exact ⟨h ▸ N.one_mem, Subtype.ext h⟩
  | succ j ih =>
    intro hle
    have hle_j : fittingSeries g j ≤ N := Subgroup.le_trans (fittingSeries_mono_step g j) hle
    have ihj := ih hle_j
    have hFj_eq : fittingSeries N.toFinGroup j = N.restrictSub (fittingSeries g j) := by
      ext ⟨x, hxN⟩
      constructor
      · intro hx; have : (Subgroup.liftSub (fittingSeries N.toFinGroup j)).carrier x := ⟨hxN, hx⟩
        rw [ihj] at this; exact this
      · intro hx; rw [← ihj] at hx; exact hx.2
    let M := fittingSeries g j
    let hM := fittingSeries_normal g j
    let π := mkQHom M hM
    let Nbar := π.map N
    have hNbar_norm : Nbar.IsNormal := π.map_normal_of_surj (mkQHom_surj M hM) hN
    let e := quotSubgroupIso hM hN hle_j
    have hFNbar := fittingSubgroup_normal_sub hNbar_norm
    have heF := fittingSubgroup_map_iso e
    ext x
    constructor
    · rintro ⟨hxN, hxFj1⟩
      have hx1 : (fittingSubgroup (quotFinGroup (N.restrictSub M) (N.restrictSub_normal hM))).carrier
          (mkQ (N.restrictSub M) ⟨x, hxN⟩) := by
        have hcast : ∀ (A B : Subgroup N.toFinGroup) (hA : A.IsNormal) (hB : B.IsNormal) (hAB : A = B)
            (u : {y : G // N.carrier y}),
            (fittingSubgroup (quotFinGroup A hA)).carrier (mkQ A u) →
            (fittingSubgroup (quotFinGroup B hB)).carrier (mkQ B u) := by
          intro A B hA hB hAB u hu; subst hAB; exact hu
        exact hcast _ _ (fittingSeries_normal N.toFinGroup j) (N.restrictSub_normal hM) hFj_eq ⟨x, hxN⟩ hxFj1
      have hx2 : (fittingSubgroup Nbar.toFinGroup).carrier ⟨mkQ M x, ⟨x, hxN, rfl⟩⟩ := by
        rw [← heF]
        exact ⟨mkQ (N.restrictSub M) ⟨x, hxN⟩, hx1, rfl⟩
      have hx3 : (Subgroup.liftSub (fittingSubgroup Nbar.toFinGroup)).carrier (mkQ M x) :=
        ⟨⟨x, hxN, rfl⟩, hx2⟩
      rw [hFNbar] at hx3
      exact hx3.1
    · intro hxFj1
      have hxN : N.carrier x := hle x hxFj1
      refine ⟨hxN, ?_⟩
      have hx3 : ((fittingSubgroup (quotFinGroup M hM)).inter Nbar).carrier (mkQ M x) :=
        ⟨hxFj1, ⟨x, hxN, rfl⟩⟩
      rw [← hFNbar] at hx3
      have hx2 : (fittingSubgroup Nbar.toFinGroup).carrier ⟨mkQ M x, ⟨x, hxN, rfl⟩⟩ := hx3.2
      rw [← heF] at hx2
      rcases hx2 with ⟨q, hq, hqe⟩
      have hq_eq : q = mkQ (N.restrictSub M) ⟨x, hxN⟩ := by
        have := congrArg e.invHom.toFun hqe
        rw [e.left_inv] at this
        have hright : e.invHom.toFun ⟨mkQ M x, ⟨x, hxN, rfl⟩⟩ = mkQ (N.restrictSub M) ⟨x, hxN⟩ :=
          e.left_inv (mkQ (N.restrictSub M) ⟨x, hxN⟩)
        rw [this, hright]
      rw [hq_eq] at hq
      have hcast : ∀ (A B : Subgroup N.toFinGroup) (hA : A.IsNormal) (hB : B.IsNormal) (hAB : A = B)
          (u : {y : G // N.carrier y}),
          (fittingSubgroup (quotFinGroup B hB)).carrier (mkQ B u) →
          (fittingSubgroup (quotFinGroup A hA)).carrier (mkQ A u) := by
        intro A B hA hB hAB u hu; subst hAB; exact hu
      exact hcast _ _ (fittingSeries_normal N.toFinGroup j) (N.restrictSub_normal hM) hFj_eq ⟨x, hxN⟩ hq

/-- If `F_j(G) = F_{j+1}(G)` then `F_j(G) = F_k(G)` for all `k ≥ j`. -/
theorem fittingSeries_stabilizes {G : Type} (g : FinGroup G) {j : Nat}
    (hstab : fittingSeries g j = fittingSeries g (j + 1)) :
    ∀ k, j ≤ k → fittingSeries g k = fittingSeries g j := by
  intro k hjk
  induction hjk with
  | refl => rfl
  | @step m _ ih =>
    have hstep : ∀ (A B : Subgroup g) (hA : A.IsNormal) (hB : B.IsNormal), A = B →
        (mkQHom A hA).comap (fittingSubgroup (quotFinGroup A hA)) =
        (mkQHom B hB).comap (fittingSubgroup (quotFinGroup B hB)) := by
      intro A B hA hB hAB; subst hAB; rfl
    have heq := hstep (fittingSeries g m) (fittingSeries g j)
      (fittingSeries_normal g m) (fittingSeries_normal g j) ih
    exact heq.trans hstab.symm

/-- Fitting series is preserved by group isomorphisms. -/
theorem fittingSeries_map_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (φ : FinIso ga gb) (j : Nat) :
    φ.toHom.map (fittingSeries ga j) = fittingSeries gb j := by
  induction j with
  | zero =>
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; change x = ga.one at hx; subst hx; exact φ.toHom.map_one
    · intro hy; change y = gb.one at hy; subst hy; exact ⟨ga.one, rfl, φ.toHom.map_one⟩
  | succ j ih =>
    let qφ_to : FinHom (quotFinGroup (fittingSeries ga j) (fittingSeries_normal ga j))
                       (quotFinGroup (fittingSeries gb j) (fittingSeries_normal gb j)) :=
      quotLiftHom ((mkQHom (fittingSeries gb j) (fittingSeries_normal gb j)).comp φ.toHom)
        (fittingSeries ga j) (fittingSeries_normal ga j) (fun x hx => by
          show mkQ (fittingSeries gb j) (φ.toHom.toFun x) = mkQ (fittingSeries gb j) gb.one
          rw [mkQ_eq_iff]; change (fittingSeries gb j).carrier (gb.mul (gb.inv (φ.toHom.toFun x)) gb.one)
          rw [gb.mul_one]; apply (fittingSeries gb j).inv_mem; rw [← ih]; exact ⟨x, hx, rfl⟩)
    let qφ_inv : FinHom (quotFinGroup (fittingSeries gb j) (fittingSeries_normal gb j))
                        (quotFinGroup (fittingSeries ga j) (fittingSeries_normal ga j)) :=
      quotLiftHom ((mkQHom (fittingSeries ga j) (fittingSeries_normal ga j)).comp φ.invHom)
        (fittingSeries gb j) (fittingSeries_normal gb j) (fun y hy => by
          show mkQ (fittingSeries ga j) (φ.invHom.toFun y) = mkQ (fittingSeries ga j) ga.one
          rw [mkQ_eq_iff]; change (fittingSeries ga j).carrier (ga.mul (ga.inv (φ.invHom.toFun y)) ga.one)
          rw [ga.mul_one]; apply (fittingSeries ga j).inv_mem
          rw [← ih] at hy; rcases hy with ⟨x, hx, rfl⟩; rw [φ.left_inv]; exact hx)
    let qφ : FinIso (quotFinGroup (fittingSeries ga j) (fittingSeries_normal ga j))
                    (quotFinGroup (fittingSeries gb j) (fittingSeries_normal gb j)) :=
      { toHom := qφ_to
        invHom := qφ_inv
        left_inv := fun q =>
          Quotient.ind (motive := fun u => qφ_inv.toFun (qφ_to.toFun u) = u)
            (fun x => congrArg (mkQ (fittingSeries ga j)) (φ.left_inv x)) q
        right_inv := fun q =>
          Quotient.ind (motive := fun u => qφ_to.toFun (qφ_inv.toFun u) = u)
            (fun y => congrArg (mkQ (fittingSeries gb j)) (φ.right_inv y)) q }
    have hFq := fittingSubgroup_map_iso qφ
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [fittingSeries_succ]
      show (fittingSubgroup (quotFinGroup (fittingSeries gb j) (fittingSeries_normal gb j))).carrier
        (qφ.toHom.toFun (mkQ (fittingSeries ga j) x))
      rw [← hFq]; exact ⟨mkQ (fittingSeries ga j) x, hx, rfl⟩
    · intro hy
      refine ⟨φ.invHom.toFun y, ?_, φ.right_inv y⟩
      rw [fittingSeries_succ]
      show (fittingSubgroup (quotFinGroup (fittingSeries ga j) (fittingSeries_normal ga j))).carrier
        (mkQ (fittingSeries ga j) (φ.invHom.toFun y))
      have h1 : (fittingSubgroup (quotFinGroup (fittingSeries gb j) (fittingSeries_normal gb j))).carrier
          (qφ.toHom.toFun (mkQ (fittingSeries ga j) (φ.invHom.toFun y))) := by
        show (fittingSubgroup (quotFinGroup (fittingSeries gb j) (fittingSeries_normal gb j))).carrier
          (mkQ (fittingSeries gb j) (φ.toHom.toFun (φ.invHom.toFun y)))
        rw [φ.right_inv]; exact hy
      rw [← hFq] at h1
      rcases h1 with ⟨q, hq, hqe⟩
      have hq_eq : q = mkQ (fittingSeries ga j) (φ.invHom.toFun y) := by
        have := congrArg qφ.invHom.toFun hqe
        rw [qφ.left_inv, qφ.left_inv] at this; exact this
      rw [← hq_eq]; exact hq

/-- `HasFittingHeight` is preserved by group isomorphisms. -/
theorem hasFittingHeight_of_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (φ : FinIso ga gb) {m : Nat} (ha : HasFittingHeight ga m) : HasFittingHeight gb m := by
  constructor
  · rw [← fittingSeries_map_iso φ m, ha.1]
    ext y; constructor <;> intro _
    · trivial
    · exact ⟨φ.invHom.toFun y, trivial, φ.right_inv y⟩
  · intro j hjm htop
    apply ha.2 j hjm
    ext x
    constructor
    · intro _; trivial
    · intro _
      have h1 : (fittingSeries gb j).carrier (φ.toHom.toFun x) := by rw [htop]; trivial
      rw [← fittingSeries_map_iso φ j] at h1
      rcases h1 with ⟨x', hx', hxx'⟩
      have : x' = x := by
        have := congrArg φ.invHom.toFun hxx'
        rw [φ.left_inv, φ.left_inv] at this; exact this
      rw [← this]; exact hx'

/-- **Theorem 1 (Truncation Lemma):**
    If a finite group `H` has Fitting height `k` and `m ≤ k`, then `F_m(H)` has exact Fitting height `m`. -/
theorem fittingHeight_truncation {G : Type} (g : FinGroup G) {k m : Nat}
    (hk : HasFittingHeight g k) (hmk : m ≤ k) :
    HasFittingHeight (fittingSeries g m).toFinGroup m := by
  let N := fittingSeries g m
  have hN := fittingSeries_normal g m
  constructor
  · ext ⟨x, hx⟩
    constructor
    · intro _; trivial
    · intro _
      have heq := fittingSeries_normal_sub_eq hN m (Subgroup.le_refl N)
      rw [← heq] at hx
      exact hx.2
  · intro j hjm htop
    have hle : fittingSeries g j ≤ N := fittingSeries_mono g (Nat.le_of_lt hjm)
    have heq := fittingSeries_normal_sub_eq hN j hle
    have hFj_eq_N : fittingSeries g j = N := by
      ext x
      constructor
      · exact hle x
      · intro hxN
        rw [← heq]
        refine ⟨hxN, ?_⟩
        rw [htop]; trivial
    have hstab : fittingSeries g j = fittingSeries g (j + 1) := by
      apply Subgroup.le_antisymm (fittingSeries_mono_step g j)
      rw [hFj_eq_N]
      exact fittingSeries_mono g hjm
    have hFk := fittingSeries_stabilizes g hstab k (Nat.le_trans (Nat.le_of_lt hjm) hmk)
    rw [hk.1] at hFk
    exact hk.2 j (Nat.lt_of_lt_of_le hjm hmk) hFk.symm

/-- **Theorem 1 (Truncation Equivalence for Kourovka 19.82):**
    A finite group `G` has a soluble subgroup of exact Fitting height `m`
    iff it has a soluble subgroup of Fitting height at least `m`. -/
theorem kourovka_19_82_truncation_equiv {G : Type} (g : FinGroup G) (m : Nat) :
    (∃ K : Subgroup g, HasFittingHeight K.toFinGroup m) ↔
    (∃ K : Subgroup g, ∃ k, m ≤ k ∧ HasFittingHeight K.toFinGroup k) := by
  constructor
  · rintro ⟨K, hK⟩; exact ⟨K, m, Nat.le_refl m, hK⟩
  · rintro ⟨K, k, hmk, hK⟩
    have htrunc := fittingHeight_truncation K.toFinGroup hK hmk
    let L : Subgroup g := Subgroup.liftSub (fittingSeries K.toFinGroup m)
    have e : FinIso (fittingSeries K.toFinGroup m).toFinGroup L.toFinGroup :=
      FinIso.ofBijective
        { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
          map_mul := fun _ _ => rfl }
        (fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hab)))
        (fun x => ⟨⟨⟨x.1, x.2.1⟩, x.2.2⟩, rfl⟩)
    exact ⟨L, hasFittingHeight_of_iso e htrunc⟩


/-! ## Section 4: Third Isomorphism Theorem, Theorem 2 (Constrained Lifting),
    Subgroup Generation, Direct Products & Generalized Fitting Height -/

/-- Third Isomorphism Theorem: for `N ◁ G`, `M ◁ G` with `N ≤ M`,
    `(G / N) / π(M) ≅ G / M`. -/
noncomputable def thirdIso {G : Type} {g : FinGroup G}
    {N M : Subgroup g} (hN : N.IsNormal) (hM : M.IsNormal) (hNM : N ≤ M) :
    FinIso (quotFinGroup ((mkQHom N hN).map M)
              ((mkQHom N hN).map_normal_of_surj (mkQHom_surj N hN) hM))
           (quotFinGroup M hM) := by
  let πN := mkQHom N hN
  let πM := mkQHom M hM
  let Mbar := πN.map M
  have hMbar : Mbar.IsNormal := πN.map_normal_of_surj (mkQHom_surj N hN) hM
  -- Factor `πM : G → G/M` through `G/N`:
  let f1 : FinHom (quotFinGroup N hN) (quotFinGroup M hM) :=
    quotLiftHom πM N hN (fun x hx => by
      show mkQ M x = mkQ M g.one
      rw [mkQ_eq_iff]; change M.carrier (g.mul (g.inv x) g.one)
      rw [g.mul_one]; exact M.inv_mem (hNM x hx))
  -- Factor `f1` through `(G/N)/Mbar`:
  have hker : Mbar ≤ f1.ker := by
    rintro q ⟨x, hxM, rfl⟩
    show mkQ M x = mkQ M g.one
    rw [mkQ_eq_iff]; change M.carrier (g.mul (g.inv x) g.one)
    rw [g.mul_one]; exact M.inv_mem hxM
  let f2 := quotLiftHom f1 Mbar hMbar hker
  refine FinIso.ofBijective f2 ?_ ?_
  · intro a b hab
    refine Quotient.ind (motive := fun u => f2.toFun u = f2.toFun b → u = b) (fun q1 => ?_) a hab
    refine Quotient.ind (motive := fun v => f2.toFun (mkQ Mbar q1) = f2.toFun v → mkQ Mbar q1 = v) (fun q2 => ?_) b
    refine Quotient.ind (motive := fun u1 => f2.toFun (mkQ Mbar u1) = f2.toFun (mkQ Mbar q2) → mkQ Mbar u1 = mkQ Mbar q2) (fun x => ?_) q1
    refine Quotient.ind (motive := fun u2 => f2.toFun (mkQ Mbar (mkQ N x)) = f2.toFun (mkQ Mbar u2) → mkQ Mbar (mkQ N x) = mkQ Mbar u2) (fun y => ?_) q2
    intro hxy
    have hMxy : M.carrier (g.mul (g.inv x) y) := (mkQ_eq_iff x y).mp hxy
    apply Quotient.sound
    exact ⟨g.mul (g.inv x) y, hMxy, rfl⟩
  · intro q
    refine Quotient.ind (motive := fun u => ∃ w, f2.toFun w = u) (fun x => ?_) q
    exact ⟨mkQ Mbar (mkQ N x), rfl⟩

/-- Key shift lemma: if `N ◁ G` and `N = F_1(G) = F(G)`, then for all `j`,
    `F_{j+1}(G) = π⁻¹(F_j(G / F(G)))`. -/
theorem fittingSeries_succ_eq_comap_quot {G : Type} (g : FinGroup G) :
    ∀ j, fittingSeries g (j + 1) =
      (mkQHom (fittingSubgroup g) (fittingSubgroup_normal g)).comap
        (fittingSeries (quotFinGroup (fittingSubgroup g) (fittingSubgroup_normal g)) j) := by
  let F := fittingSubgroup g
  have hF := fittingSubgroup_normal g
  let π := mkQHom F hF
  intro j
  induction j with
  | zero =>
    rw [fittingSeries_one]
    ext x
    constructor
    · intro hx
      show mkQ F x = mkQ F g.one
      rw [mkQ_eq_iff]; change F.carrier (g.mul (g.inv x) g.one)
      rw [g.mul_one]; exact F.inv_mem hx
    · intro hx
      have h1 : mkQ F x = mkQ F g.one := hx
      rw [mkQ_eq_iff] at h1
      change F.carrier (g.mul (g.inv x) g.one) at h1
      rw [g.mul_one] at h1
      have h2 := F.inv_mem h1; rw [g.inv_inv] at h2; exact h2
  | succ j ih =>
    have hF_le : F ≤ fittingSeries g (j + 1) := by
      change fittingSubgroup g ≤ fittingSeries g (j + 1)
      rw [← fittingSeries_one]; exact fittingSeries_mono g (Nat.succ_le_succ (Nat.zero_le j))
    have hmap_eq : π.map (fittingSeries g (j + 1)) =
        fittingSeries (quotFinGroup F hF) j := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [ih] at hx; exact hx
      · intro hq
        rcases mkQHom_surj F hF q with ⟨x, rfl⟩
        exact ⟨x, by rw [ih]; exact hq, rfl⟩
    let e := thirdIso hF (fittingSeries_normal g (j + 1)) hF_le
    -- Cast `e` along `hmap_eq`:
    let heF : ∀ (A B : Subgroup (quotFinGroup F hF)) (hA : A.IsNormal) (hB : B.IsNormal),
        A = B →
        FinIso (quotFinGroup A hA) (quotFinGroup B hB) := fun A B hA hB hAB =>
      match B, hB, hAB with
      | _, _, rfl =>
        { toHom := { toFun := id, map_mul := fun _ _ => rfl }
          invHom := { toFun := id, map_mul := fun _ _ => rfl }
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let e' : FinIso (quotFinGroup (fittingSeries (quotFinGroup F hF) j)
                                  (fittingSeries_normal (quotFinGroup F hF) j))
                    (quotFinGroup (fittingSeries g (j + 1)) (fittingSeries_normal g (j + 1))) :=
      (heF _ _ _ _ hmap_eq.symm).trans e
    have hFiso := fittingSubgroup_map_iso e'
    -- Verify `e'.toHom.toFun (mkQ (F_j(G/F)) (mkQ F x)) = mkQ (F_{j+1}(G)) x`:
    have he'_mk : ∀ x : G, e'.toHom.toFun (mkQ (fittingSeries (quotFinGroup F hF) j) (mkQ F x)) =
        mkQ (fittingSeries g (j + 1)) x := by
      intro x
      have hcast_mk : ∀ (A B : Subgroup (quotFinGroup F hF)) (hA : A.IsNormal) (hB : B.IsNormal)
          (hAB : A = B) (q : QuotType F),
          (heF A B hA hB hAB).toHom.toFun (mkQ A q) = mkQ B q := by
        intro A B hA hB hAB q; subst hAB; rfl
      show e.toHom.toFun ((heF _ _ _ _ hmap_eq.symm).toHom.toFun
        (mkQ (fittingSeries (quotFinGroup F hF) j) (mkQ F x))) = mkQ (fittingSeries g (j + 1)) x
      rw [hcast_mk]
      rfl
    ext x
    constructor
    · intro hx
      show (fittingSubgroup (quotFinGroup (fittingSeries (quotFinGroup F hF) j)
              (fittingSeries_normal (quotFinGroup F hF) j))).carrier
        (mkQ (fittingSeries (quotFinGroup F hF) j) (mkQ F x))
      have hx' : (fittingSubgroup (quotFinGroup (fittingSeries g (j + 1))
                    (fittingSeries_normal g (j + 1)))).carrier (mkQ (fittingSeries g (j + 1)) x) := hx
      rw [← hFiso] at hx'
      rcases hx' with ⟨q, hq, hqe⟩
      have hq_eq : q = mkQ (fittingSeries (quotFinGroup F hF) j) (mkQ F x) := by
        have h1 := congrArg e'.invHom.toFun hqe
        rw [e'.left_inv] at h1
        rw [← he'_mk x, e'.left_inv] at h1
        exact h1
      rw [← hq_eq]; exact hq
    · intro hx
      show (fittingSubgroup (quotFinGroup (fittingSeries g (j + 1))
              (fittingSeries_normal g (j + 1)))).carrier (mkQ (fittingSeries g (j + 1)) x)
      rw [← hFiso]
      exact ⟨mkQ (fittingSeries (quotFinGroup F hF) j) (mkQ F x), hx, he'_mk x⟩

/-- If `F(G) ≠ 1`, then `h(G) = d + 1 ↔ h(G / F(G)) = d`. -/
theorem hasFittingHeight_succ_iff_quot_fitting {G : Type} (g : FinGroup G)
    (hFne : fittingSubgroup g ≠ Subgroup.bot g) (d : Nat) :
    HasFittingHeight g (d + 1) ↔
    HasFittingHeight (quotFinGroup (fittingSubgroup g) (fittingSubgroup_normal g)) d := by
  let F := fittingSubgroup g
  have hF := fittingSubgroup_normal g
  have htop_iff : ∀ j, fittingSeries g (j + 1) = Subgroup.top g ↔
      fittingSeries (quotFinGroup F hF) j = Subgroup.top (quotFinGroup F hF) := by
    intro j
    rw [fittingSeries_succ_eq_comap_quot g j]
    constructor
    · intro htop
      ext q
      constructor
      · intro _; trivial
      · intro _
        rcases mkQHom_surj F hF q with ⟨x, rfl⟩
        have hx : ((mkQHom F hF).comap (fittingSeries (quotFinGroup F hF) j)).carrier x := by
          rw [htop]; trivial
        exact hx
    · intro htop
      ext x
      constructor
      · intro _; trivial
      · intro _
        show (fittingSeries (quotFinGroup F hF) j).carrier (mkQ F x)
        rw [htop]; trivial
  have h0_ne : fittingSeries g 0 ≠ Subgroup.top g := by
    intro h0
    apply hFne
    apply Subgroup.le_antisymm _ (fun x hx => by change x = g.one at hx; subst hx; exact F.one_mem)
    intro x _
    have : (Subgroup.bot g).carrier x := by rw [← fittingSeries_zero, h0]; trivial
    exact this
  constructor
  · rintro ⟨hd, hmin⟩
    refine ⟨(htop_iff d).mp hd, fun j hjd htop => ?_⟩
    exact hmin (j + 1) (Nat.succ_lt_succ hjd) ((htop_iff j).mpr htop)
  · rintro ⟨hd, hmin⟩
    refine ⟨(htop_iff d).mpr hd, fun j hj htop => ?_⟩
    cases j with
    | zero => exact h0_ne htop
    | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj) ((htop_iff j').mp htop)

/-- **Theorem 2 (Exact Constrained Lifting Formula):**
    Let `N ◁ G` be a nontrivial nilpotent normal subgroup (in particular `N = F(G) ≠ 1`),
    and let `K ≤ G` satisfy `N ≤ K`. Let `π : K → K/N` be the quotient map and `F̄ = π(F(K))`.
    Then `K` has Fitting height `d + 1` iff `(K / N) / F̄` has Fitting height `d`. -/
theorem kourovka_19_82_constrained_lifting {G : Type} {g : FinGroup G}
    {N K : Subgroup g} (hN : N.IsNormal) (hNnil : N.IsNilpotent)
    (hNne : N ≠ Subgroup.bot g) (hNK : N ≤ K) (d : Nat) :
    HasFittingHeight K.toFinGroup (d + 1) ↔
    HasFittingHeight
      (quotFinGroup ((mkQHom (K.restrictSub N) (K.restrictSub_normal hN)).map (fittingSubgroup K.toFinGroup))
        ((mkQHom (K.restrictSub N) (K.restrictSub_normal hN)).map_normal_of_surj
          (mkQHom_surj _ _) (fittingSubgroup_normal K.toFinGroup))) d := by
  have hNK_nil : (K.restrictSub N).IsNilpotent :=
    isNilpotent_of_inj
      { toFun := fun x => ⟨x.1.1, x.2⟩, map_mul := fun _ _ => rfl }
      (fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hab)))
      hNnil
  have hNK_le_F : K.restrictSub N ≤ fittingSubgroup K.toFinGroup :=
    le_fittingSubgroup (K.restrictSub_normal hN) hNK_nil
  have hFK_ne : fittingSubgroup K.toFinGroup ≠ Subgroup.bot K.toFinGroup := by
    intro hbot
    apply hNne
    ext x
    constructor
    · intro hxN
      have h1 : (fittingSubgroup K.toFinGroup).carrier ⟨x, hNK x hxN⟩ := hNK_le_F ⟨x, hNK x hxN⟩ hxN
      rw [hbot] at h1
      exact congrArg Subtype.val h1
    · intro hx1; change x = g.one at hx1; subst hx1; exact N.one_mem
  have e := thirdIso (K.restrictSub_normal hN) (fittingSubgroup_normal K.toFinGroup) hNK_le_F
  rw [hasFittingHeight_succ_iff_quot_fitting K.toFinGroup hFK_ne d]
  exact ⟨hasFittingHeight_of_iso e.symm, hasFittingHeight_of_iso e⟩

/-- Solubility of an extension `K` by a nilpotent normal subgroup `N ◁ K`:
    if `N` is nilpotent and `K / N` is solvable of height `d`, then `K` is solvable of height `≤ d + 1`. -/
theorem solvable_of_nilpotent_normal_quotient {G : Type} {g : FinGroup G}
    {N : Subgroup g} (hN : N.IsNormal) (hNnil : N.IsNilpotent)
    (hq : IsSolvable (quotFinGroup N hN)) : IsSolvable g := by
  rcases hq with ⟨d, hd⟩
  -- `N ≤ F(G)`, so `G / F(G)` is a quotient of `G / N`!
  -- Prove directly by induction on `k`: for any surjection `f : A → B`, `f(F_k(A)) ≤ F_k(B)`?
  -- Even cleaner: prove `N ≤ F_1(G)` and by induction `π⁻¹(F_k(G/N)) ≤ F_{k+1}(G)`!
  have hstep : ∀ k, (mkQHom N hN).comap (fittingSeries (quotFinGroup N hN) k) ≤
      fittingSeries g (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [fittingSeries_one]
      intro x hx
      have h1 : mkQ N x = mkQ N g.one := hx
      have hnx : N.carrier x := by
        have hker : (mkQHom N hN).ker.carrier x := h1
        rw [mkQHom_ker] at hker; exact hker
      exact le_fittingSubgroup hN hNnil x hnx
    | succ k ih =>
      -- Let `A = π⁻¹(F_k(G/N))` and `B = F_{k+1}(G)`; we have `A ≤ B`.
      -- Image of `F(G/N / F_k(G/N))` in `G/B` is a normal nilpotent subgroup of `G/B`, hence `≤ F(G/B)`!
      let π := mkQHom N hN
      let A := π.comap (fittingSeries (quotFinGroup N hN) k)
      let B := fittingSeries g (k + 1)
      have hA : A.IsNormal := π.comap_normal (fittingSeries_normal (quotFinGroup N hN) k)
      have hB : B.IsNormal := fittingSeries_normal g (k + 1)
      let A1 := π.comap (fittingSeries (quotFinGroup N hN) (k + 1))
      have hA1 : A1.IsNormal := π.comap_normal (fittingSeries_normal (quotFinGroup N hN) (k + 1))
      -- `A1 / A` is nilpotent (isomorphic to `F((G/N)/F_k(G/N))`)!
      -- Map `A1 → G/B` via `mkQHom B hB`: its image `(mkQHom B hB).map A1` is normal in `G/B` and nilpotent!
      have hA1_img_norm : ((mkQHom B hB).map A1).IsNormal :=
        (mkQHom B hB).map_normal_of_surj (mkQHom_surj B hB) hA1
      -- Build surjection `F((G/N)/F_k(G/N)) → ((mkQHom B hB).map A1).toFinGroup`:
      let Fq := fittingSubgroup (quotFinGroup (fittingSeries (quotFinGroup N hN) k)
                                              (fittingSeries_normal (quotFinGroup N hN) k))
      -- First map `A1 → (G/N)/F_k(G/N)` hits `Fq`, and `A ≤ B`:
      let fA1 : FinHom A1.toFinGroup ((mkQHom B hB).map A1).toFinGroup :=
        { toFun := fun x => ⟨mkQ B x.1, ⟨x.1, x.2, rfl⟩⟩
          map_mul := fun _ _ => rfl }
      -- Actually, easier: map `A1 → (G/N)/F_k(G/N)` has kernel `A`, and `A1/A ≅ Fq` is nilpotent,
      -- and `fA1` factors through `A1/A` since `A ≤ B`!
      let gA1 : FinHom A1.toFinGroup (quotFinGroup (fittingSeries (quotFinGroup N hN) k)
                                                   (fittingSeries_normal (quotFinGroup N hN) k)) :=
        { toFun := fun x => mkQ (fittingSeries (quotFinGroup N hN) k) (mkQ N x.1)
          map_mul := fun _ _ => rfl }
      have hker_g : A1.restrictSub A ≤ gA1.ker := by
        intro ⟨x, _⟩ hxA
        show mkQ (fittingSeries (quotFinGroup N hN) k) (mkQ N x) =
             mkQ (fittingSeries (quotFinGroup N hN) k) (mkQ N g.one)
        rw [mkQ_eq_iff]
        change (fittingSeries (quotFinGroup N hN) k).carrier
          ((quotFinGroup N hN).mul ((quotFinGroup N hN).inv (mkQ N x)) (mkQ N g.one))
        rw [← quotFinGroup_one N hN, (quotFinGroup N hN).mul_one]
        exact (fittingSeries (quotFinGroup N hN) k).inv_mem hxA
      let qg := quotLiftHom gA1 (A1.restrictSub A) (A1.restrictSub_normal hA) hker_g
      have hqg_inj : ∀ a b, qg.toFun a = qg.toFun b → a = b := by
        intro a b hab
        refine Quotient.ind (motive := fun u => qg.toFun u = qg.toFun b → u = b) (fun ⟨x, hx⟩ => ?_) a hab
        refine Quotient.ind (motive := fun v => qg.toFun (mkQ _ ⟨x, hx⟩) = qg.toFun v → mkQ _ ⟨x, hx⟩ = v) (fun ⟨y, hy⟩ => ?_) b
        intro hxy
        apply Quotient.sound
        exact (mkQ_eq_iff (mkQ N x) (mkQ N y)).mp hxy
      -- Image of `qg` lies in `Fq`, so `A1 / A` injects into `Fq`!
      let qg_sub : FinHom (quotFinGroup (A1.restrictSub A) (A1.restrictSub_normal hA)) Fq.toFinGroup :=
        { toFun := fun q => ⟨qg.toFun q, Quotient.ind (motive := fun u => Fq.carrier (qg.toFun u)) (fun ⟨x, hx⟩ => hx) q⟩
          map_mul := fun a b => Subtype.ext (qg.map_mul a b) }
      have hA1A_nil : IsNilpotent (quotFinGroup (A1.restrictSub A) (A1.restrictSub_normal hA)) :=
        isNilpotent_of_inj qg_sub
          (fun _ _ hab => hqg_inj _ _ (congrArg (fun z => z.1) hab))
          (fittingSubgroup_nilpotent _)
      -- Now factor `fA1 : A1 → ((mkQHom B hB).map A1)` through `A1 / A` (since `A ≤ B`):
      have hker_f : A1.restrictSub A ≤ fA1.ker := by
        intro ⟨x, _⟩ hxA
        apply Subtype.ext
        show mkQ B x = mkQ B g.one
        rw [mkQ_eq_iff]; change B.carrier (g.mul (g.inv x) g.one)
        rw [g.mul_one]; exact B.inv_mem (ih x hxA)
      let qf := quotLiftHom fA1 (A1.restrictSub A) (A1.restrictSub_normal hA) hker_f
      have hqf_surj : ∀ y : {u // ((mkQHom B hB).map A1).carrier u}, ∃ q, qf.toFun q = y := by
        rintro ⟨_, ⟨x, hx, rfl⟩⟩
        exact ⟨mkQ (A1.restrictSub A) ⟨x, hx⟩, rfl⟩
      have hA1_img_nil : ((mkQHom B hB).map A1).IsNilpotent :=
        isNilpotent_of_surj qf hqf_surj hA1A_nil
      have hle_FB : (mkQHom B hB).map A1 ≤ fittingSubgroup (quotFinGroup B hB) :=
        le_fittingSubgroup hA1_img_norm hA1_img_nil
      intro x hxA1
      exact hle_FB (mkQ B x) ⟨x, hxA1, rfl⟩
  refine ⟨d + 1, ?_⟩
  apply Subgroup.le_antisymm (fun _ _ => trivial)
  intro x _
  apply hstep d x
  show (fittingSeries (quotFinGroup N hN) d).carrier (mkQ N x)
  rw [hd]; trivial

/-- Center `Z(G)` of a finite group. -/
def center {G : Type} (g : FinGroup G) : Subgroup g where
  carrier x := ∀ y : G, g.mul x y = g.mul y x
  one_mem y := by rw [g.one_mul, g.mul_one]
  mul_mem {a b} ha hb y := by
    rw [g.mul_assoc, hb y, ← g.mul_assoc, ha y, g.mul_assoc]
  inv_mem {a} ha y := by
    apply g.mul_left_cancel (a := a)
    rw [← g.mul_assoc, g.mul_inv, g.one_mul, ← g.mul_assoc, ha y, g.mul_assoc, g.mul_inv, g.mul_one]

theorem center_normal {G : Type} (g : FinGroup G) : (center g).IsNormal := by
  intro x z hz y
  have hcz : g.conj x z = z := by
    unfold FinGroup.conj; rw [← hz x, g.mul_assoc, g.mul_inv, g.mul_one]
  rw [hcz]; exact hz y

theorem center_nilpotent {G : Type} (g : FinGroup G) : (center g).IsNilpotent := by
  refine ⟨1, fun ⟨a, ha⟩ ⟨b, _⟩ => ?_⟩
  apply Subtype.ext
  exact (g.comm_eq_one_iff a b).mpr (ha b)

/-- Inductive closure for subgroup generated by a predicate `S : G → Prop`. -/
inductive GenMem {G : Type} (g : FinGroup G) (S : G → Prop) : G → Prop
  | one : GenMem g S g.one
  | of_mem {x} : S x → GenMem g S x
  | mul {a b} : GenMem g S a → GenMem g S b → GenMem g S (g.mul a b)
  | inv {a} : GenMem g S a → GenMem g S (g.inv a)

def subgroupGen {G : Type} (g : FinGroup G) (S : G → Prop) : Subgroup g where
  carrier := GenMem g S
  one_mem := GenMem.one
  mul_mem := GenMem.mul
  inv_mem := GenMem.inv

theorem le_subgroupGen {G : Type} (g : FinGroup G) {S : G → Prop} {x : G} (hx : S x) :
    (subgroupGen g S).carrier x := GenMem.of_mem hx

theorem subgroupGen_le {G : Type} {g : FinGroup G} {S : G → Prop} {H : Subgroup g}
    (h : ∀ x, S x → H.carrier x) : subgroupGen g S ≤ H := by
  intro x hx
  induction hx with
  | one => exact H.one_mem
  | of_mem hs => exact h _ hs
  | mul _ _ iha ihb => exact H.mul_mem iha ihb
  | inv _ iha => exact H.inv_mem iha

theorem subgroupGen_normal {G : Type} {g : FinGroup G} {S : G → Prop}
    (hS : ∀ x s, S s → S (g.conj x s)) : (subgroupGen g S).IsNormal := by
  intro x y hy
  induction hy with
  | one => rw [g.conj_one]; exact GenMem.one
  | of_mem hs => exact GenMem.of_mem (hS x _ hs)
  | mul _ _ iha ihb => rw [g.conj_mul]; exact GenMem.mul iha ihb
  | inv _ iha => rw [g.conj_inv]; exact GenMem.inv iha

theorem subgroupGen_map_iso {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (e : FinIso g h) {S : G → Prop} {T : H → Prop}
    (hST : ∀ x, S x → T (e.toHom.toFun x))
    (hTS : ∀ y, T y → S (e.invHom.toFun y)) :
    e.toHom.map (subgroupGen g S) = subgroupGen h T := by
  apply Subgroup.le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    induction hx with
    | one => rw [e.toHom.map_one]; exact GenMem.one
    | of_mem hs => exact GenMem.of_mem (hST _ hs)
    | mul _ _ iha ihb => rw [e.toHom.map_mul]; exact GenMem.mul iha ihb
    | inv _ iha => rw [e.toHom.map_inv]; exact GenMem.inv iha
  · intro y hy
    refine ⟨e.invHom.toFun y, ?_, e.right_inv y⟩
    induction hy with
    | one => rw [e.invHom.map_one]; exact GenMem.one
    | of_mem ht => exact GenMem.of_mem (hTS _ ht)
    | mul _ _ iha ihb => rw [e.invHom.map_mul]; exact GenMem.mul iha ihb
    | inv _ iha => rw [e.invHom.map_inv]; exact GenMem.inv iha

/-- Cyclic subgroup `⟨a⟩` generated by a single element `a`. -/
def cyclicSubgroup {G : Type} (g : FinGroup G) (a : G) : Subgroup g :=
  subgroupGen g (fun x => x = a)

theorem cyclicSubgroup_abelian {G : Type} (g : FinGroup G) (a : G) :
    ∀ x y, (cyclicSubgroup g a).carrier x → (cyclicSubgroup g a).carrier y →
      g.mul x y = g.mul y x := by
  -- First show every element of `⟨a⟩` commutes with `a`:
  have hcomm_a : ∀ x, (cyclicSubgroup g a).carrier x → g.mul x a = g.mul a x := by
    intro x hx
    induction hx with
    | one => rw [g.one_mul, g.mul_one]
    | of_mem h => subst h; rfl
    | mul _ _ iha ihb => rw [g.mul_assoc, ihb, ← g.mul_assoc, iha, g.mul_assoc]
    | inv _ iha =>
      rename_i u _
      apply g.mul_left_cancel (a := u)
      rw [← g.mul_assoc, g.mul_inv, g.one_mul, ← g.mul_assoc, iha, g.mul_assoc, g.mul_inv, g.mul_one]
  intro x y hx hy
  induction hx with
  | one => rw [g.one_mul, g.mul_one]
  | of_mem h => subst h; exact (hcomm_a y hy).symm
  | mul _ _ iha ihb => rw [g.mul_assoc, ihb, ← g.mul_assoc, iha, g.mul_assoc]
  | inv _ iha =>
    rename_i u _
    apply g.mul_left_cancel (a := u)
    rw [← g.mul_assoc, g.mul_inv, g.one_mul, ← g.mul_assoc, iha, g.mul_assoc, g.mul_inv, g.mul_one]

theorem cyclicSubgroup_nilpotent {G : Type} (g : FinGroup G) (a : G) :
    (cyclicSubgroup g a).IsNilpotent := by
  refine ⟨1, fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  apply Subtype.ext
  exact (g.comm_eq_one_iff x y).mpr (cyclicSubgroup_abelian g a x y hx hy)

/-- Direct product `G₁ × G₂` of two finite groups. -/
def prodFinGroup {G1 G2 : Type} (g1 : FinGroup G1) (g2 : FinGroup G2) :
    FinGroup (G1 × G2) where
  one := (g1.one, g2.one)
  mul a b := (g1.mul a.1 b.1, g2.mul a.2 b.2)
  inv a := (g1.inv a.1, g2.inv a.2)
  mul_assoc a b c := Prod.ext (g1.mul_assoc a.1 b.1 c.1) (g2.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (g1.one_mul a.1) (g2.one_mul a.2)
  mul_one a := Prod.ext (g1.mul_one a.1) (g2.mul_one a.2)
  inv_mul a := Prod.ext (g1.inv_mul a.1) (g2.inv_mul a.2)
  mul_inv a := Prod.ext (g1.mul_inv a.1) (g2.mul_inv a.2)
  elems := g1.elems.flatMap (fun a => g2.elems.map (fun b => (a, b)))
  elems_nodup := by
    have hnodup_flat : ∀ (l1 : List G1) (l2 : List G2), l1.Nodup → l2.Nodup →
        (l1.flatMap (fun a => l2.map (fun b => (a, b)))).Nodup := by
      intro l1 l2 h1 h2
      induction l1 with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at h1
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨?_, ih h1.2, ?_⟩
        · exact nodup_map_inj (fun _ _ hab => congrArg Prod.snd hab) h2
        · intro p hp1 q hp2 hpq
          subst hpq
          rcases List.mem_map.mp hp1 with ⟨b, _, rfl⟩
          rcases List.mem_flatMap.mp hp2 with ⟨a', ha', hp'⟩
          rcases List.mem_map.mp hp' with ⟨_, _, heq⟩
          have haeq : a' = a := congrArg Prod.fst heq
          exact h1.1 (haeq ▸ ha')
    exact hnodup_flat g1.elems g2.elems g1.elems_nodup g2.elems_nodup
  elems_complete p := by
    rw [List.mem_flatMap]
    exact ⟨p.1, g1.elems_complete p.1, List.mem_map.mpr ⟨p.2, g2.elems_complete p.2, rfl⟩⟩

/-- Abelian, simple, perfect, quasisimple, subnormal, component, layer `E(G)`,
    generalized Fitting subgroup `F*(G)`, and generalized Fitting height `h*(G)`. -/
def IsAbelian {G : Type} (g : FinGroup G) : Prop :=
  ∀ a b : G, g.mul a b = g.mul b a

def IsSimple {G : Type} (g : FinGroup G) : Prop :=
  Subgroup.bot g ≠ Subgroup.top g ∧
  ∀ N : Subgroup g, N.IsNormal → N = Subgroup.bot g ∨ N = Subgroup.top g

def IsPerfect {G : Type} (g : FinGroup G) : Prop :=
  ∀ N : Subgroup g, (hN : N.IsNormal) → IsAbelian (quotFinGroup N hN) → N = Subgroup.top g

def IsQuasisimple {G : Type} (g : FinGroup G) : Prop :=
  IsPerfect g ∧ IsSimple (quotFinGroup (center g) (center_normal g))

/-- Subnormal series of length `k`: `H ◁◁ G`. -/
def IsSubnormalIn {G : Type} (g : FinGroup G) : Nat → Subgroup g → Prop
  | 0, H => H = Subgroup.top g
  | k + 1, H => ∃ M : Subgroup g, IsSubnormalIn g k M ∧ H ≤ M ∧ (M.restrictSub H).IsNormal

def IsSubnormal {G : Type} (g : FinGroup G) (H : Subgroup g) : Prop :=
  ∃ k : Nat, IsSubnormalIn g k H

def IsComponent {G : Type} (g : FinGroup G) (Q : Subgroup g) : Prop :=
  IsSubnormal g Q ∧ IsQuasisimple Q.toFinGroup

theorem isAbelian_of_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) (h : IsAbelian ga) : IsAbelian gb := by
  intro x y
  rw [← e.right_inv x, ← e.right_inv y, ← e.toHom.map_mul, ← e.toHom.map_mul, h]

theorem isSimple_of_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) (h : IsSimple ga) : IsSimple gb := by
  constructor
  · intro hbot
    apply h.1
    ext x
    constructor
    · intro _; trivial
    · intro _
      have : (Subgroup.bot gb).carrier (e.toHom.toFun x) := by rw [hbot]; trivial
      change e.toHom.toFun x = gb.one at this
      have h1 := congrArg e.invHom.toFun this
      rw [e.left_inv, e.invHom.map_one] at h1
      exact h1
  · intro N hN
    have hpre_norm : (e.toHom.comap N).IsNormal := e.toHom.comap_normal hN
    cases h.2 (e.toHom.comap N) hpre_norm with
    | inl hbot =>
      left; ext y; constructor
      · intro hy
        have : (e.toHom.comap N).carrier (e.invHom.toFun y) := by
          show N.carrier (e.toHom.toFun (e.invHom.toFun y)); rw [e.right_inv]; exact hy
        rw [hbot] at this
        change e.invHom.toFun y = ga.one at this
        have h1 := congrArg e.toHom.toFun this
        rw [e.right_inv, e.toHom.map_one] at h1; exact h1
      · intro hy; change y = gb.one at hy; subst hy; exact N.one_mem
    | inr htop =>
      right; ext y; constructor
      · intro _; trivial
      · intro _
        have : (e.toHom.comap N).carrier (e.invHom.toFun y) := by rw [htop]; trivial
        show N.carrier y
        rw [← e.right_inv y]; exact this

theorem isPerfect_of_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) (h : IsPerfect ga) : IsPerfect gb := by
  intro N hN hab
  let M := e.toHom.comap N
  have hM : M.IsNormal := e.toHom.comap_normal hN
  have hMab : IsAbelian (quotFinGroup M hM) := by
    intro q1 q2
    refine Quotient.ind (motive := fun u => (quotFinGroup M hM).mul u q2 = (quotFinGroup M hM).mul q2 u) (fun x => ?_) q1
    refine Quotient.ind (motive := fun v => (quotFinGroup M hM).mul (mkQ M x) v = (quotFinGroup M hM).mul v (mkQ M x)) (fun y => ?_) q2
    apply Quotient.sound
    show N.carrier (e.toHom.toFun (ga.mul (ga.inv (ga.mul x y)) (ga.mul y x)))
    rw [e.toHom.map_mul, e.toHom.map_inv, e.toHom.map_mul, e.toHom.map_mul]
    have hq := hab (mkQ N (e.toHom.toFun x)) (mkQ N (e.toHom.toFun y))
    exact (mkQ_eq_iff _ _).mp hq
  have hMtop := h M hM hMab
  ext y; constructor
  · intro _; trivial
  · intro _
    have : M.carrier (e.invHom.toFun y) := by rw [hMtop]; trivial
    rw [← e.right_inv y]; exact this

theorem center_map_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) : e.toHom.map (center ga) = center gb := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ w
    rw [← e.right_inv w, ← e.toHom.map_mul, ← e.toHom.map_mul, hx]
  · intro hy
    refine ⟨e.invHom.toFun y, fun x => ?_, e.right_inv y⟩
    have h1 := hy (e.toHom.toFun x)
    have h2 := congrArg e.invHom.toFun h1
    rw [e.invHom.map_mul, e.invHom.map_mul, e.left_inv] at h2
    exact h2

theorem isQuasisimple_of_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) (h : IsQuasisimple ga) : IsQuasisimple gb := by
  refine ⟨isPerfect_of_iso e h.1, ?_⟩
  let q_to : FinHom (quotFinGroup (center ga) (center_normal ga))
                    (quotFinGroup (center gb) (center_normal gb)) :=
    quotLiftHom ((mkQHom (center gb) (center_normal gb)).comp e.toHom) (center ga) (center_normal ga)
      (fun x hx => by
        show mkQ (center gb) (e.toHom.toFun x) = mkQ (center gb) gb.one
        rw [mkQ_eq_iff]; change (center gb).carrier (gb.mul (gb.inv (e.toHom.toFun x)) gb.one)
        rw [gb.mul_one]; apply (center gb).inv_mem
        rw [← center_map_iso e]; exact ⟨x, hx, rfl⟩)
  let q_inv : FinHom (quotFinGroup (center gb) (center_normal gb))
                     (quotFinGroup (center ga) (center_normal ga)) :=
    quotLiftHom ((mkQHom (center ga) (center_normal ga)).comp e.invHom) (center gb) (center_normal gb)
      (fun y hy => by
        show mkQ (center ga) (e.invHom.toFun y) = mkQ (center ga) ga.one
        rw [mkQ_eq_iff]; change (center ga).carrier (ga.mul (ga.inv (e.invHom.toFun y)) ga.one)
        rw [ga.mul_one]; apply (center ga).inv_mem
        rw [← center_map_iso e] at hy; rcases hy with ⟨x, hx, rfl⟩; rw [e.left_inv]; exact hx)
  let qe : FinIso (quotFinGroup (center ga) (center_normal ga))
                  (quotFinGroup (center gb) (center_normal gb)) :=
    { toHom := q_to, invHom := q_inv
      left_inv := fun q => Quotient.ind (motive := fun u => q_inv.toFun (q_to.toFun u) = u)
        (fun x => congrArg (mkQ (center ga)) (e.left_inv x)) q
      right_inv := fun q => Quotient.ind (motive := fun u => q_to.toFun (q_inv.toFun u) = u)
        (fun y => congrArg (mkQ (center gb)) (e.right_inv y)) q }
  exact isSimple_of_iso qe h.2

theorem isSubnormalIn_map_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) : ∀ k (H : Subgroup ga),
    IsSubnormalIn ga k H → IsSubnormalIn gb k (e.toHom.map H) := by
  intro k
  induction k with
  | zero =>
    intro H hH
    change H = Subgroup.top ga at hH; subst hH
    ext y; constructor <;> intro _
    · trivial
    · exact ⟨e.invHom.toFun y, trivial, e.right_inv y⟩
  | succ k ih =>
    intro H ⟨M, hMsub, hHM, hHnorm⟩
    refine ⟨e.toHom.map M, ih M hMsub, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hHM x hx, rfl⟩
    · intro ⟨y, hy⟩ ⟨w, hwM⟩ hw
      rcases hy with ⟨m, hm, rfl⟩
      rcases hwM with ⟨x, _, rfl⟩
      rcases hw with ⟨x', hx', hxx'⟩
      have hxeq : x' = x := by
        have := congrArg e.invHom.toFun hxx'
        rw [e.left_inv, e.left_inv] at this; exact this
      subst hxeq
      have hconj := hHnorm ⟨m, hm⟩ ⟨x', hHM x' hx'⟩ hx'
      exact ⟨ga.conj m x', hconj, e.toHom.map_conj m x'⟩

theorem isComponent_map_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) {Q : Subgroup ga} (hQ : IsComponent ga Q) :
    IsComponent gb (e.toHom.map Q) := by
  rcases hQ with ⟨⟨k, hk⟩, hqs⟩
  refine ⟨⟨k, isSubnormalIn_map_iso e k Q hk⟩, ?_⟩
  let eQ : FinIso Q.toFinGroup (e.toHom.map Q).toFinGroup :=
    FinIso.ofBijective
      { toFun := fun x => ⟨e.toHom.toFun x.1, ⟨x.1, x.2, rfl⟩⟩
        map_mul := fun a b => Subtype.ext (e.toHom.map_mul a.1 b.1) }
      (fun a b hab => by
        have h1 : e.toHom.toFun a.1 = e.toHom.toFun b.1 := congrArg (fun z => z.1) hab
        have h2 := congrArg e.invHom.toFun h1
        rw [e.left_inv, e.left_inv] at h2
        exact Subtype.ext h2)
      (fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩)
  exact isQuasisimple_of_iso eQ hqs

/-- The layer `E(G)`: subgroup generated by all components of `G`. -/
def layer {G : Type} (g : FinGroup G) : Subgroup g :=
  subgroupGen g (fun x => ∃ Q : Subgroup g, IsComponent g Q ∧ Q.carrier x)

theorem layer_normal {G : Type} (g : FinGroup G) : (layer g).IsNormal := by
  apply subgroupGen_normal
  intro x s ⟨Q, hQ, hs⟩
  let conjIso : FinIso g g :=
    { toHom := { toFun := g.conj x, map_mul := g.conj_mul x }
      invHom := { toFun := g.conj (g.inv x), map_mul := g.conj_mul (g.inv x) }
      left_inv := g.conj_inv_cancel x
      right_inv := g.conj_cancel_inv x }
  exact ⟨conjIso.toHom.map Q, isComponent_map_iso conjIso hQ, ⟨s, hs, rfl⟩⟩

theorem layer_map_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) : e.toHom.map (layer ga) = layer gb := by
  apply subgroupGen_map_iso e
  · rintro x ⟨Q, hQ, hx⟩
    exact ⟨e.toHom.map Q, isComponent_map_iso e hQ, ⟨x, hx, rfl⟩⟩
  · rintro y ⟨Q, hQ, hy⟩
    exact ⟨e.invHom.map Q, isComponent_map_iso e.symm hQ, ⟨y, hy, rfl⟩⟩

/-- The generalized Fitting subgroup `F*(G) = F(G) * E(G)`. -/
def genFittingSubgroup {G : Type} (g : FinGroup G) : Subgroup g :=
  (fittingSubgroup g).mulNormal (layer g) (layer_normal g)

theorem genFittingSubgroup_normal {G : Type} (g : FinGroup G) :
    (genFittingSubgroup g).IsNormal :=
  Subgroup.mulNormal_normal (fittingSubgroup_normal g) (layer_normal g)

theorem fittingSubgroup_le_genFittingSubgroup {G : Type} (g : FinGroup G) :
    fittingSubgroup g ≤ genFittingSubgroup g :=
  Subgroup.le_mulNormal_left (layer_normal g)

theorem layer_le_genFittingSubgroup {G : Type} (g : FinGroup G) :
    layer g ≤ genFittingSubgroup g :=
  Subgroup.le_mulNormal_right (layer_normal g)

theorem genFittingSubgroup_map_iso {A B : Type} {ga : FinGroup A} {gb : FinGroup B}
    (e : FinIso ga gb) : e.toHom.map (genFittingSubgroup ga) = genFittingSubgroup gb := by
  have hF := fittingSubgroup_map_iso e
  have hE := layer_map_iso e
  ext y; constructor
  · intro hy
    rcases hy with ⟨_, ⟨m, n, hm, hn, rfl⟩, rfl⟩
    refine ⟨e.toHom.toFun m, e.toHom.toFun n, ?_, ?_, e.toHom.map_mul m n⟩
    · rw [← hF]; exact ⟨m, hm, rfl⟩
    · rw [← hE]; exact ⟨n, hn, rfl⟩
  · intro hy
    rcases hy with ⟨m, n, hm, hn, rfl⟩
    rw [← hF] at hm; rcases hm with ⟨m', hm', rfl⟩
    rw [← hE] at hn; rcases hn with ⟨n', hn', rfl⟩
    exact ⟨ga.mul m' n', ⟨m', n', hm', hn', rfl⟩, e.toHom.map_mul m' n'⟩

/-- The generalized Fitting series `F*_k(G)`. -/
noncomputable def genFittingSeriesBundle {G : Type} (g : FinGroup G) :
    Nat → { N : Subgroup g // N.IsNormal }
  | 0 => ⟨Subgroup.bot g, Subgroup.bot_normal g⟩
  | k + 1 =>
    let prev := genFittingSeriesBundle g k
    let qg := quotFinGroup prev.1 prev.2
    let π := mkQHom prev.1 prev.2
    ⟨π.comap (genFittingSubgroup qg), π.comap_normal (genFittingSubgroup_normal qg)⟩

noncomputable def genFittingSeries {G : Type} (g : FinGroup G) (k : Nat) : Subgroup g :=
  (genFittingSeriesBundle g k).1

theorem genFittingSeries_normal {G : Type} (g : FinGroup G) (k : Nat) :
    (genFittingSeries g k).IsNormal :=
  (genFittingSeriesBundle g k).2

theorem genFittingSeries_zero {G : Type} (g : FinGroup G) :
    genFittingSeries g 0 = Subgroup.bot g := rfl

theorem genFittingSeries_succ {G : Type} (g : FinGroup G) (k : Nat) :
    genFittingSeries g (k + 1) =
      (mkQHom (genFittingSeries g k) (genFittingSeries_normal g k)).comap
        (genFittingSubgroup (quotFinGroup (genFittingSeries g k) (genFittingSeries_normal g k))) := rfl

theorem genFittingSeries_one {G : Type} (g : FinGroup G) :
    genFittingSeries g 1 = genFittingSubgroup g := by
  let e : FinIso g (quotFinGroup (Subgroup.bot g) (Subgroup.bot_normal g)) :=
    FinIso.ofBijective (mkQHom (Subgroup.bot g) (Subgroup.bot_normal g))
      (fun a b hab => by
        have hab' : mkQ (Subgroup.bot g) a = mkQ (Subgroup.bot g) b := hab
        rw [mkQ_eq_iff] at hab'
        change g.mul (g.inv a) b = g.one at hab'
        have := congrArg (g.mul a) hab'
        rw [← g.mul_assoc, g.mul_inv, g.one_mul, g.mul_one] at this
        exact this.symm)
      (mkQHom_surj _ _)
  have hmap := genFittingSubgroup_map_iso e
  ext x; constructor
  · intro hx
    have hx' : (genFittingSubgroup (quotFinGroup (Subgroup.bot g) (Subgroup.bot_normal g))).carrier (e.toHom.toFun x) := hx
    rw [← hmap] at hx'
    rcases hx' with ⟨y, hy, hyx⟩
    have hxy : y = x := by
      have := congrArg e.invHom.toFun hyx
      rw [e.left_inv, e.left_inv] at this; exact this
    rw [← hxy]; exact hy
  · intro hx
    show (genFittingSubgroup (quotFinGroup (Subgroup.bot g) (Subgroup.bot_normal g))).carrier (e.toHom.toFun x)
    rw [← hmap]; exact ⟨x, hx, rfl⟩

/-- `G` has exact generalized Fitting height `h*(G) = h`. -/
def HasGenFittingHeight {G : Type} (g : FinGroup G) (h : Nat) : Prop :=
  genFittingSeries g h = Subgroup.top g ∧ ∀ k < h, genFittingSeries g k ≠ Subgroup.top g

/-- **Kourovka Notebook Problem 19.82 (P. Shumyatsky):**
    Does every finite group `G` have a soluble subgroup `K` with `h(K) = h*(G)`? -/
def Kourovka19_82_Holds {G : Type} (g : FinGroup G) : Prop :=
  ∀ m : Nat, HasGenFittingHeight g m → ∃ K : Subgroup g, HasFittingHeight K.toFinGroup m


/-! ## Section 5: Lagrange's Theorem, Normalizer Condition & Theorem 3
    (Zero-Sylow Schmidt Solubility & Unconditional `h*(G) ≤ 2` Resolution) -/

/-- Count elements of a list satisfying a predicate `P`. -/
noncomputable def countP {α : Type} (l : List α) (P : α → Prop) : Nat :=
  (l.filter (fun x => decide (P x))).length

theorem countP_congr {α : Type} {l : List α} {P Q : α → Prop}
    (h : ∀ x ∈ l, P x ↔ Q x) : countP l P = countP l Q := by
  unfold countP
  induction l with
  | nil => rfl
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a List.mem_cons_self
    simp only [List.filter]
    by_cases hp : P a
    · have hq : Q a := ha.mp hp
      simp [hp, hq, iht]
    · have hq : ¬ Q a := fun hq => hp (ha.mpr hq)
      simp [hp, hq, iht]

theorem countP_le {α : Type} {l : List α} {P Q : α → Prop}
    (h : ∀ x ∈ l, P x → Q x) : countP l P ≤ countP l Q := by
  unfold countP
  apply Subgroup.list_length_filter_le
  intro x hx hp
  exact decide_eq_true (h x hx (of_decide_eq_true hp))

theorem countP_cons {α : Type} (a : α) (t : List α) (P : α → Prop) :
    countP (a :: t) P = (if P a then 1 else 0) + countP t P := by
  unfold countP; simp only [List.filter]
  by_cases h : P a
  · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
  · simp only [h, decide_false, ↓reduceIte, Nat.zero_add]

theorem countP_disjoint_add {α : Type} (l : List α) {P Q : α → Prop}
    (hdisj : ∀ x ∈ l, ¬ (P x ∧ Q x)) :
    countP l (fun x => P x ∨ Q x) = countP l P + countP l Q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have iht := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    have ha := hdisj a List.mem_cons_self
    rw [countP_cons, countP_cons, countP_cons]
    by_cases hp : P a
    · have hq : ¬ Q a := fun hq => ha ⟨hp, hq⟩
      rw [if_pos (Or.inl hp), if_pos hp, if_neg hq, iht]; omega
    · by_cases hq : Q a
      · rw [if_pos (Or.inr hq), if_neg hp, if_pos hq, iht]; omega
      · rw [if_neg (fun h => h.elim hp hq), if_neg hp, if_neg hq, iht]; omega

theorem countP_false {α : Type} (l : List α) : countP l (fun _ => False) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [countP_cons]; simp [ih]

theorem countP_true {α : Type} (l : List α) : countP l (fun _ => True) = l.length := by
  unfold countP; simp

/-- Two `Nodup` lists with the same elements have the same length. -/
theorem nodup_length_le_of_subset {α : Type} : ∀ (l1 l2 : List α),
    l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    -- Split `l2` around `a` by removing `a` (filter `≠ a`):
    let l2' := l2.filter (fun x => decide (x ≠ a))
    have hlt : l2'.length < l2.length := by
      have h1 : l2'.length < (l2.filter (fun _ => true)).length :=
        Subgroup.list_length_filter_lt (fun _ _ _ => rfl) a ha (by simp) rfl
      have h2 : l2.filter (fun _ => true) = l2 := by
        induction l2 with
        | nil => rfl
        | cons b ts _ => simp [List.filter]
      rw [h2] at h1; exact h1
    have hsub' : ∀ x, x ∈ t → x ∈ l2' := by
      intro x hx
      rw [List.mem_filter]
      exact ⟨hsub x (List.mem_cons_of_mem a hx), decide_eq_true (fun hxa => hnd.1 (hxa ▸ hx))⟩
    have iht := ih l2' hnd.2 hsub'
    simp only [List.length_cons]
    omega

theorem nodup_length_eq_of_mem_iff {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (h : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset l1 l2 h1 (fun x hx => (h x).mp hx))
    (nodup_length_le_of_subset l2 l1 h2 (fun x hx => (h x).mpr hx))

/-- Bijection between two predicates on `g.elems` preserves `countP`. -/
theorem countP_eq_of_bij {α β : Type} {l1 : List α} {l2 : List β}
    (h1 : l1.Nodup) (h2 : l2.Nodup) {P : α → Prop} {Q : β → Prop}
    (f : α → β)
    (hmap : ∀ x ∈ l1, P x → f x ∈ l2 ∧ Q (f x))
    (hinj : ∀ x1 ∈ l1, ∀ x2 ∈ l1, P x1 → P x2 → f x1 = f x2 → x1 = x2)
    (hsurj : ∀ y ∈ l2, Q y → ∃ x ∈ l1, P x ∧ f x = y) :
    countP l1 P = countP l2 Q := by
  unfold countP
  let fl1 := l1.filter (fun x => decide (P x))
  let fl2 := l2.filter (fun y => decide (Q y))
  have hfl1_nd : fl1.Nodup := h1.filter _
  have hfl2_nd : fl2.Nodup := h2.filter _
  have hmap_nd : (fl1.map f).Nodup := by
    have haux : ∀ (s : List α), s.Nodup → (∀ x ∈ s, x ∈ l1 ∧ P x) → (s.map f).Nodup := by
      intro s
      induction s with
      | nil => intro _ _; simp
      | cons a t ih =>
        intro hs hall
        rw [List.nodup_cons] at hs
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hs.2 (fun x hx => hall x (List.mem_cons_of_mem a hx))⟩
        rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
        have ha := hall a List.mem_cons_self
        have hb' := hall b (List.mem_cons_of_mem a hb)
        exact hs.1 (hinj b hb'.1 a ha.1 hb'.2 ha.2 hfb ▸ hb)
    exact haux fl1 hfl1_nd (fun x hx => by
      have hm := List.mem_filter.mp hx
      exact ⟨hm.1, of_decide_eq_true hm.2⟩)
  have hmem_iff : ∀ y, y ∈ fl1.map f ↔ y ∈ fl2 := by
    intro y; constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hm := List.mem_filter.mp hx
      have hfx := hmap x hm.1 (of_decide_eq_true hm.2)
      exact List.mem_filter.mpr ⟨hfx.1, decide_eq_true hfx.2⟩
    · intro hy
      have hm := List.mem_filter.mp hy
      rcases hsurj y hm.1 (of_decide_eq_true hm.2) with ⟨x, hxl, hpx, rfl⟩
      exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hxl, decide_eq_true hpx⟩, rfl⟩
  rw [← List.length_map (f := f)]
  exact nodup_length_eq_of_mem_iff hmap_nd hfl2_nd hmem_iff

/-- **Lagrange's Theorem:** for any subgroup `H ≤ G`, `|G| = [G : H] * |H|`. -/
theorem lagrange_index_mul_card {G : Type} {g : FinGroup G} (H : Subgroup g) :
    (dedup (g.elems.map (mkQ H))).length * H.card = g.order := by
  have hcoset : ∀ a : G, countP g.elems (fun x => mkQ H x = mkQ H a) = H.card := by
    intro a
    change countP g.elems (fun x => mkQ H x = mkQ H a) = countP g.elems H.carrier
    symm
    apply countP_eq_of_bij g.elems_nodup g.elems_nodup (fun h => g.mul a h)
    · intro h _ hh
      refine ⟨g.elems_complete _, ?_⟩
      rw [mkQ_eq_iff]; change H.carrier (g.mul (g.inv (g.mul a h)) a)
      rw [g.inv_mul_rev, g.mul_assoc, g.inv_mul, g.mul_one]
      exact H.inv_mem hh
    · intro h1 _ h2 _ _ _ heq; exact g.mul_left_cancel heq
    · intro x _ hx
      rw [mkQ_eq_iff] at hx
      refine ⟨g.mul (g.inv a) x, g.elems_complete _, ?_, g.mul_inv_cancel_left a x⟩
      exact leftRel_symm hx
  have hsum : ∀ cs : List (QuotType H), cs.Nodup →
      countP g.elems (fun x => mkQ H x ∈ cs) = cs.length * H.card := by
    intro cs
    induction cs with
    | nil =>
      intro _; simp only [List.not_mem_nil, List.length_nil, Nat.zero_mul]
      exact countP_false g.elems
    | cons c t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have hcongr : countP g.elems (fun x => mkQ H x ∈ c :: t) =
          countP g.elems (fun x => mkQ H x = c ∨ mkQ H x ∈ t) :=
        countP_congr (fun x _ => List.mem_cons)
      rw [hcongr, countP_disjoint_add g.elems (fun x _ ⟨h1, h2⟩ => hnd.1 (h1 ▸ h2))]
      rw [ih hnd.2]
      have hc : countP g.elems (fun x => mkQ H x = c) = H.card :=
        Quotient.ind (motive := fun u => countP g.elems (fun x => mkQ H x = u) = H.card) hcoset c
      rw [hc, List.length_cons, Nat.succ_mul]; omega
  have h1 := hsum (dedup (g.elems.map (mkQ H))) (nodup_dedup _)
  have h2 : countP g.elems (fun x => mkQ H x ∈ dedup (g.elems.map (mkQ H))) = g.order := by
    have htr : countP g.elems (fun x => mkQ H x ∈ dedup (g.elems.map (mkQ H))) =
        countP g.elems (fun _ => True) :=
      countP_congr (fun x hx => ⟨fun _ => trivial, fun _ =>
        mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩)
    rw [htr, countP_true]; rfl
  omega

/-- Order of a quotient group `G / N` satisfies `|G / N| * |N| = |G|`. -/
theorem quot_order_mul_card {G : Type} {g : FinGroup G} (N : Subgroup g) (hN : N.IsNormal) :
    (quotFinGroup N hN).order * N.card = g.order :=
  lagrange_index_mul_card N

/-- Conjugate subgroup `x H x⁻¹`. -/
def conjSubgroup {G : Type} {g : FinGroup G} (x : G) (H : Subgroup g) : Subgroup g where
  carrier y := H.carrier (g.conj (g.inv x) y)
  one_mem := by rw [g.conj_one]; exact H.one_mem
  mul_mem ha hb := by rw [g.conj_mul]; exact H.mul_mem ha hb
  inv_mem ha := by rw [g.conj_inv]; exact H.inv_mem ha

theorem conjSubgroup_card {G : Type} {g : FinGroup G} (x : G) (H : Subgroup g) :
    (conjSubgroup x H).card = H.card := by
  change countP g.elems (conjSubgroup x H).carrier = countP g.elems H.carrier
  symm
  apply countP_eq_of_bij g.elems_nodup g.elems_nodup (g.conj x)
  · intro h _ hh
    refine ⟨g.elems_complete _, ?_⟩
    change H.carrier (g.conj (g.inv x) (g.conj x h))
    rw [g.conj_inv_cancel]; exact hh
  · intro a _ b _ _ _ hab
    have := congrArg (g.conj (g.inv x)) hab
    rw [g.conj_inv_cancel, g.conj_inv_cancel] at this; exact this
  · intro y _ hy
    exact ⟨g.conj (g.inv x) y, g.elems_complete _, hy, g.conj_cancel_inv x y⟩

/-- Normalizer `N_G(H)` of a subgroup `H ≤ G`. -/
def normalizer {G : Type} {g : FinGroup G} (H : Subgroup g) : Subgroup g where
  carrier x := conjSubgroup x H = H
  one_mem := by
    ext y; change H.carrier (g.conj (g.inv g.one) y) ↔ H.carrier y
    rw [g.inv_one, g.conj_one_left]
  mul_mem {a b} ha hb := by
    ext y; change H.carrier (g.conj (g.inv (g.mul a b)) y) ↔ H.carrier y
    rw [g.inv_mul_rev, ← g.conj_conj]
    have h1 : H.carrier (g.conj (g.inv b) (g.conj (g.inv a) y)) ↔ H.carrier (g.conj (g.inv a) y) := by
      have := congrArg (fun S : Subgroup g => S.carrier (g.conj (g.inv a) y)) hb
      exact iff_of_eq this
    have h2 : H.carrier (g.conj (g.inv a) y) ↔ H.carrier y := by
      have := congrArg (fun S : Subgroup g => S.carrier y) ha
      exact iff_of_eq this
    exact h1.trans h2
  inv_mem {a} ha := by
    ext y; change H.carrier (g.conj (g.inv (g.inv a)) y) ↔ H.carrier y
    rw [g.inv_inv]
    have h2 := congrArg (fun S : Subgroup g => S.carrier (g.conj a y)) ha
    have h3 : (conjSubgroup a H).carrier (g.conj a y) ↔ H.carrier (g.conj a y) := iff_of_eq h2
    have h4 : (conjSubgroup a H).carrier (g.conj a y) ↔ H.carrier y := by
      change H.carrier (g.conj (g.inv a) (g.conj a y)) ↔ H.carrier y
      rw [g.conj_inv_cancel]
    exact h3.symm.trans h4

theorem le_normalizer {G : Type} {g : FinGroup G} (H : Subgroup g) : H ≤ normalizer H := by
  intro x hx
  ext y; change H.carrier (g.conj (g.inv x) y) ↔ H.carrier y
  constructor
  · intro hy
    have h1 := H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)
    have heq : g.mul (g.mul x (g.conj (g.inv x) y)) (g.inv x) = y := g.conj_cancel_inv x y
    rw [heq] at h1; exact h1
  · intro hy
    exact H.mul_mem (H.mul_mem (H.inv_mem hx) hy) (by rw [g.inv_inv]; exact hx)

theorem normal_iff_normalizer_eq_top {G : Type} {g : FinGroup G} (H : Subgroup g) :
    H.IsNormal ↔ normalizer H = Subgroup.top g := by
  constructor
  · intro hN
    ext x; constructor
    · intro _; trivial
    · intro _
      ext y; change H.carrier (g.conj (g.inv x) y) ↔ H.carrier y
      constructor
      · intro hy; have := hN x _ hy; rw [g.conj_cancel_inv] at this; exact this
      · intro hy; exact hN (g.inv x) y hy
  · intro htop x n hn
    have hx : (normalizer H).carrier (g.inv x) := by rw [htop]; trivial
    have h1 := congrArg (fun S : Subgroup g => S.carrier n) hx
    have h2 : H.carrier (g.conj (g.inv (g.inv x)) n) = H.carrier n := h1
    rw [g.inv_inv] at h2
    exact h2.mpr hn

theorem conjSubgroup_eq_iff {G : Type} {g : FinGroup G} (H : Subgroup g) (a b : G) :
    conjSubgroup a H = conjSubgroup b H ↔ leftRel (normalizer H) a b := by
  constructor
  · intro heq
    ext y; change H.carrier (g.conj (g.inv (g.mul (g.inv a) b)) y) ↔ H.carrier y
    rw [g.inv_mul_rev, g.inv_inv, ← g.conj_conj]
    have h1 := congrArg (fun S : Subgroup g => S.carrier (g.conj a y)) heq
    have h2 : (conjSubgroup a H).carrier (g.conj a y) = (conjSubgroup b H).carrier (g.conj a y) := h1
    change H.carrier (g.conj (g.inv a) (g.conj a y)) = H.carrier (g.conj (g.inv b) (g.conj a y)) at h2
    rw [g.conj_inv_cancel] at h2
    exact iff_of_eq h2.symm
  · intro hrel
    ext y
    change H.carrier (g.conj (g.inv a) y) ↔ H.carrier (g.conj (g.inv b) y)
    have h1 := congrArg (fun S : Subgroup g => S.carrier (g.conj (g.inv a) y)) hrel
    have h2 : H.carrier (g.conj (g.inv (g.mul (g.inv a) b)) (g.conj (g.inv a) y)) =
        H.carrier (g.conj (g.inv a) y) := h1
    rw [g.inv_mul_rev, g.inv_inv, g.conj_conj, g.mul_assoc, g.mul_inv, g.mul_one] at h2
    exact iff_of_eq h2.symm

/-- **Normalizer Condition:** every proper subgroup of a finite nilpotent group is strictly
    contained in its normalizer. -/
theorem normalizer_gt_of_nilpotent {G : Type} {g : FinGroup G}
    (hnil : IsNilpotent g) {H : Subgroup g} (hH : H ≠ Subgroup.top g) :
    H ≠ normalizer H := by
  have hex : ∃ k, ∃ x, inUpperCentral g k x ∧ ¬ H.carrier x := by
    rcases hnil with ⟨n, hn⟩
    have hex_x : ∃ x, ¬ H.carrier x := by
      apply Classical.byContradiction; intro hall; apply hH
      ext x; constructor
      · intro _; trivial
      · intro _; apply Classical.byContradiction; intro hnx; exact hall ⟨x, hnx⟩
    rcases hex_x with ⟨x, hnx⟩
    exact ⟨n, x, hn x, hnx⟩
  rcases exists_min_nat hex with ⟨k, ⟨x, hxk, hnx⟩, hmin⟩
  cases k with
  | zero =>
    change x = g.one at hxk; subst hxk; exact absurd H.one_mem hnx
  | succ k' =>
    have hle : ∀ u, inUpperCentral g k' u → H.carrier u := by
      intro u hu
      apply Classical.byContradiction
      intro hnu
      exact hmin k' (Nat.lt_succ_self k') ⟨u, hu, hnu⟩
    -- Show `x ∈ normalizer H`:
    have hxN : (normalizer H).carrier x := by
      ext y; change H.carrier (g.conj (g.inv x) y) ↔ H.carrier y
      constructor
      · intro hy
        -- `y = conj x (conj x⁻¹ y) = (conj x⁻¹ y) * [conj x⁻¹ y, x⁻¹]`?
        -- Simpler: `y = conj x⁻¹ y * [conj x⁻¹ y, x⁻¹]`:
        -- Wait: `g.mul (g.conj (g.inv x) y) (g.comm (g.inv x) (g.conj (g.inv x) y))`?
        -- Direct identity: `y = g.mul (g.conj (g.inv x) y) (g.inv (g.comm x (g.conj (g.inv x) y)))`?
        -- Let's check: `conj (inv x) y = x⁻¹ y x`. And `[x, y] = x⁻¹ y⁻¹ x y`, so `x⁻¹ y x = y * [y, x⁻¹]`,
        -- and `y = (x⁻¹ y x) * (x⁻¹ y⁻¹ x y) = (conj x⁻¹ y) * [x, y]`!
        -- WAIT: `(x⁻¹ y x) * (x⁻¹ y⁻¹ x y)`? NO: `(x⁻¹ y x) * (x⁻¹ y⁻¹ x y) = x⁻¹ y y⁻¹ x y = y`! YES!!
        -- Wait: `[x, conj x⁻¹ y]` has `conj x⁻¹ y ∈ H`, and `x ∈ Z_{k'+1}(G)`, so `[x, conj x⁻¹ y] ∈ Z_{k'}(G) ≤ H`!
        -- Check `g.mul (g.conj (g.inv x) y) (g.comm x (g.inv (g.conj (g.inv x) y)))`? No, check:
        -- `g.mul (g.comm x (g.conj (g.inv x) y)) ...`:
        -- Actually `[x, y] ∈ Z_{k'}(G) ≤ H` for ALL `y ∈ G`! We don't even need `y ∈ H`!
        have hcommH : H.carrier (g.comm x y) := hle _ (hxk y)
        have hmul := H.mul_mem hy hcommH
        have heq : g.mul (g.conj (g.inv x) y) (g.comm x y) = y := by
          simp only [FinGroup.conj, FinGroup.comm, g.inv_inv]
          calc
            g.mul (g.mul (g.mul (g.inv x) y) x) (g.mul (g.mul (g.inv x) (g.inv y)) (g.mul x y))
              = g.mul (g.inv x) (g.mul y (g.mul (g.mul x (g.inv x)) (g.mul (g.inv y) (g.mul x y)))) := by
                  simp only [g.mul_assoc]
            _ = g.mul (g.inv x) (g.mul (g.mul y (g.inv y)) (g.mul x y)) := by
                  rw [g.mul_inv, g.one_mul]; simp only [g.mul_assoc]
            _ = g.mul (g.mul (g.inv x) x) y := by
                  rw [g.mul_inv, g.one_mul]; simp only [g.mul_assoc]
            _ = y := by rw [g.inv_mul, g.one_mul]
        rw [heq] at hmul; exact hmul
      · intro hy
        have hcommH : H.carrier (g.comm x y) := hle _ (hxk y)
        have hmul := H.mul_mem hy (H.inv_mem hcommH)
        have heq : g.mul y (g.inv (g.comm x y)) = g.conj (g.inv x) y := by
          simp only [FinGroup.conj, FinGroup.comm, g.inv_mul_rev, g.inv_inv]
          calc
            g.mul y (g.mul (g.mul (g.inv y) (g.inv x)) (g.mul y x))
              = g.mul (g.mul y (g.inv y)) (g.mul (g.inv x) (g.mul y x)) := by simp only [g.mul_assoc]
            _ = g.mul (g.mul (g.inv x) y) x := by rw [g.mul_inv, g.one_mul]; simp only [g.mul_assoc]
        rw [heq] at hmul; exact hmul
    intro heq
    rw [← heq] at hxN
    exact hnx hxN

/-- A maximal proper subgroup of `G`. -/
def IsMaximalSubgroup {G : Type} {g : FinGroup G} (M : Subgroup g) : Prop :=
  M ≠ Subgroup.top g ∧ ∀ K : Subgroup g, M ≤ K → K = M ∨ K = Subgroup.top g

/-- Every proper subgroup is contained in a maximal proper subgroup. -/
theorem exists_maximal_subgroup {G : Type} {g : FinGroup G} {H : Subgroup g}
    (hH : H ≠ Subgroup.top g) : ∃ M : Subgroup g, H ≤ M ∧ IsMaximalSubgroup M := by
  have hex : ∃ d, ∃ M : Subgroup g, H ≤ M ∧ M ≠ Subgroup.top g ∧ g.order - M.card = d :=
    ⟨g.order - H.card, H, Subgroup.le_refl H, hH, rfl⟩
  rcases exists_min_nat hex with ⟨d, ⟨M, hHM, hMne, hMd⟩, hmin⟩
  refine ⟨M, hHM, hMne, fun K hMK => ?_⟩
  by_cases hKtop : K = Subgroup.top g
  · exact Or.inr hKtop
  · left
    apply Classical.byContradiction
    intro hKM
    have hlt := Subgroup.card_lt_of_lt hMK (Ne.symm hKM)
    have hKle := Subgroup.card_le_order K
    have hMle := Subgroup.card_le_order M
    exact hmin (g.order - K.card) (by omega) ⟨K, Subgroup.le_trans hHM hMK, hKtop, rfl⟩

/-- **No Minimal Non-Nilpotent Finite Simple Group (Zero-Sylow Counting Proof):**
    A finite simple group in which every proper subgroup is nilpotent cannot be non-nilpotent. -/
theorem not_simple_minimal_non_nilpotent {G : Type} (g : FinGroup G)
    (hsimp : IsSimple g) (hnnil : ¬ IsNilpotent g)
    (hprop : ∀ H : Subgroup g, H ≠ Subgroup.top g → H.IsNilpotent) : False := by
  -- Every maximal subgroup `M` satisfies `M ≠ bot` and `normalizer M = M`:
  have hmax_props : ∀ M : Subgroup g, IsMaximalSubgroup M →
      M ≠ Subgroup.bot g ∧ normalizer M = M ∧ 2 ≤ M.card := by
    intro M hM
    have hMne_bot : M ≠ Subgroup.bot g := by
      intro hbot
      subst hbot
      -- If `bot` is maximal, pick `a ≠ 1`; then `cyclicSubgroup g a = top`, so `G` is abelian hence nilpotent!
      have hex_a : ∃ a : G, a ≠ g.one := by
        apply Classical.byContradiction; intro hall; apply hsimp.1
        ext x; constructor
        · intro _; trivial
        · intro _; apply Classical.byContradiction; intro hne; exact hall ⟨x, hne⟩
      rcases hex_a with ⟨a, ha⟩
      have hC_top : cyclicSubgroup g a = Subgroup.top g := by
        cases hM.2 (cyclicSubgroup g a) (fun x hx => by change x = g.one at hx; subst hx; exact (cyclicSubgroup g a).one_mem) with
        | inl hbot' =>
          have hmem : (cyclicSubgroup g a).carrier a := le_subgroupGen g rfl
          rw [hbot'] at hmem; exact absurd hmem ha
        | inr htop => exact htop
      have hnilC := cyclicSubgroup_nilpotent g a
      rw [hC_top] at hnilC
      exact hnnil (isNilpotent_of_surj (FinHom.incl (Subgroup.top g)) (fun y => ⟨⟨y, trivial⟩, rfl⟩) hnilC)
    have hMnorm : normalizer M = M := by
      cases hM.2 (normalizer M) (le_normalizer M) with
      | inl heq => exact heq
      | inr htop =>
        have hMn : M.IsNormal := (normal_iff_normalizer_eq_top M).mpr htop
        cases hsimp.2 M hMn with
        | inl hb => exact absurd hb hMne_bot
        | inr ht => exact absurd ht hM.1
    have hcard : 2 ≤ M.card := by
      have hlt := Subgroup.card_lt_of_lt (H := Subgroup.bot g) (K := M)
        (fun x hx => by change x = g.one at hx; subst hx; exact M.one_mem) (Ne.symm hMne_bot)
      have hbot_pos := Subgroup.card_pos (Subgroup.bot g)
      omega
    exact ⟨hMne_bot, hMnorm, hcard⟩
  -- Step 1: Any two distinct maximal subgroups intersect trivially!
  have hdisj_max : ∀ M1 M2 : Subgroup g, IsMaximalSubgroup M1 → IsMaximalSubgroup M2 →
      M1 ≠ M2 → M1.inter M2 = Subgroup.bot g := by
    apply Classical.byContradiction
    intro hnot
    -- Find a pair `(M1, M2)` of distinct maximal subgroups maximizing `(M1.inter M2).card`:
    have hex_pair : ∃ d, ∃ M1 M2 : Subgroup g, IsMaximalSubgroup M1 ∧ IsMaximalSubgroup M2 ∧
        M1 ≠ M2 ∧ M1.inter M2 ≠ Subgroup.bot g ∧ g.order - (M1.inter M2).card = d := by
      apply Classical.byContradiction
      intro hnone
      apply hnot
      intro M1 M2 hM1 hM2 hne
      apply Classical.byContradiction
      intro hnbot
      exact hnone ⟨g.order - (M1.inter M2).card, M1, M2, hM1, hM2, hne, hnbot, rfl⟩
    rcases exists_min_nat hex_pair with ⟨d, ⟨M1, M2, hM1, hM2, hne, hDne, hDd⟩, hmin⟩
    let D := M1.inter M2
    -- `D < M1` and `M1` is nilpotent, so `D < N_{M1}(D) ≤ N_G(D)`:
    have hD_lt_M1 : D ≠ M1 := by
      intro heq
      have hle : M1 ≤ M2 := fun x hx => (heq ▸ hx).2
      cases hM1.2 M2 hle with
      | inl h => exact hne h.symm
      | inr h => exact hM2.1 h
    have hD_lt_M2 : D ≠ M2 := by
      intro heq
      have hle : M2 ≤ M1 := fun x hx => (heq ▸ hx).1
      cases hM2.2 M1 hle with
      | inl h => exact hne h
      | inr h => exact hM1.1 h
    have hND_ne_top : normalizer D ≠ Subgroup.top g := by
      intro htop
      have hDn : D.IsNormal := (normal_iff_normalizer_eq_top D).mpr htop
      cases hsimp.2 D hDn with
      | inl hb => exact hDne hb
      | inr ht =>
        apply hM1.1
        apply Subgroup.le_antisymm (fun _ _ => trivial)
        intro x _; exact (ht ▸ trivial : D.carrier x).1
    rcases exists_maximal_subgroup hND_ne_top with ⟨M3, hND_le_M3, hM3⟩
    -- Show `M3 = M1` via `D < N_{M1}(D) ≤ M1 ∩ M3`:
    have hM3_eq : ∀ M : Subgroup g, IsMaximalSubgroup M → D ≤ M → D ≠ M → M3 = M := by
      intro M hM hDM hDneM
      have hres_ne_top : M.restrictSub D ≠ Subgroup.top M.toFinGroup := by
        intro htop; apply hDneM
        apply Subgroup.le_antisymm hDM
        intro x hxM; exact (htop ▸ trivial : (M.restrictSub D).carrier ⟨x, hxM⟩)
      have hnorm_gt := normalizer_gt_of_nilpotent (hprop M hM.1) hres_ne_top
      have hex_u : ∃ u : {x : G // M.carrier x},
          (normalizer (M.restrictSub D)).carrier u ∧ ¬ D.carrier u.1 := by
        apply Classical.byContradiction; intro hall; apply hnorm_gt
        apply Subgroup.le_antisymm (le_normalizer _)
        intro u hu; apply Classical.byContradiction; intro hnd; exact hall ⟨u, hu, hnd⟩
      rcases hex_u with ⟨⟨u, huM⟩, huN, hnuD⟩
      -- `u ∈ normalizer D`:
      have huND : (normalizer D).carrier u := by
        ext y; change D.carrier (g.conj (g.inv u) y) ↔ D.carrier y
        constructor
        · intro hy
          have hyM : M.carrier (g.conj (g.inv u) y) := hDM _ hy
          have hyM' : M.carrier y := by
            have := M.mul_mem (M.mul_mem huM hyM) (M.inv_mem huM)
            rw [show g.mul (g.mul u (g.conj (g.inv u) y)) (g.inv u) = y from g.conj_cancel_inv u y] at this
            exact this
          have h1 := congrArg (fun S : Subgroup M.toFinGroup => S.carrier ⟨y, hyM'⟩) huN
          exact (iff_of_eq h1).mp hy
        · intro hy
          have hyM : M.carrier y := hDM _ hy
          have h1 := congrArg (fun S : Subgroup M.toFinGroup => S.carrier ⟨y, hyM⟩) huN
          exact (iff_of_eq h1).mpr hy
      have huM3 : M3.carrier u := hND_le_M3 u huND
      -- So `D < M.inter M3`:
      have hD_le_MM3 : D ≤ M.inter M3 := fun x hx => ⟨hDM x hx, hND_le_M3 x (le_normalizer D x hx)⟩
      have hD_lt_MM3 : D ≠ M.inter M3 := fun heq => hnuD (heq ▸ ⟨huM, huM3⟩)
      have hlt_card := Subgroup.card_lt_of_lt hD_le_MM3 hD_lt_MM3
      apply Classical.byContradiction
      intro hM3neM
      have hMM3_ne_bot : M.inter M3 ≠ Subgroup.bot g := by
        intro hbot; apply hDne
        apply Subgroup.le_antisymm _ (fun x hx => by change x = g.one at hx; subst hx; exact D.one_mem)
        intro x hx; rw [← hbot]; exact hD_le_MM3 x hx
      have hle1 := Subgroup.card_le_order (M.inter M3)
      have hle2 := Subgroup.card_le_order D
      have hDcard : D.card = (M1.inter M2).card := rfl
      exact hmin (g.order - (M.inter M3).card) (by omega)
        ⟨M, M3, hM, hM3, Ne.symm hM3neM, hMM3_ne_bot, rfl⟩
    have h1 := hM3_eq M1 hM1 (fun _ hx => hx.1) hD_lt_M1
    have h2 := hM3_eq M2 hM2 (fun _ hx => hx.2) hD_lt_M2
    exact hne (h1.symm.trans h2)
  -- Step 2: Count non-identity elements in the union of conjugates of any maximal subgroup `M`.
  let inConjUnion (M : Subgroup g) (x : G) : Prop :=
    x ≠ g.one ∧ ∃ a : G, (conjSubgroup a M).carrier x
  have hcount_conj : ∀ M : Subgroup g, IsMaximalSubgroup M →
      let k := (dedup (g.elems.map (mkQ (normalizer M)))).length
      k * M.card = g.order ∧ countP g.elems (inConjUnion M) = k * (M.card - 1) := by
    intro M hM
    have ⟨_, hMn, _⟩ := hmax_props M hM
    have hlag : (dedup (g.elems.map (mkQ (normalizer M)))).length * M.card = g.order := by
      have h1 := lagrange_index_mul_card (normalizer M)
      have h2 : (normalizer M).card = M.card := congrArg Subgroup.card hMn
      rw [h2] at h1; exact h1
    refine ⟨hlag, ?_⟩
    -- Define `conjAt` well-defined on `QuotType (normalizer M)`:
    let conjAt : QuotType (normalizer M) → Subgroup g :=
      Quotient.lift (fun a => conjSubgroup a M) (fun a b hab => (conjSubgroup_eq_iff M a b).mpr hab)
    have hconjAt_max : ∀ q : QuotType (normalizer M), IsMaximalSubgroup (conjAt q) :=
      Quotient.ind (motive := fun q => IsMaximalSubgroup (conjAt q)) (fun a => by
        refine ⟨?_, fun K hK => ?_⟩
        · intro htop; apply hM.1
          change conjSubgroup a M = Subgroup.top g at htop
          have h1 := conjSubgroup_card a M
          rw [htop, Subgroup.card_top] at h1
          exact Subgroup.eq_top_of_card_eq h1.symm
        · have hK' : M ≤ conjSubgroup (g.inv a) K := by
            intro x hx
            change K.carrier (g.conj (g.inv (g.inv a)) x)
            rw [g.inv_inv]
            apply hK
            change M.carrier (g.conj (g.inv a) (g.conj a x))
            rw [g.conj_inv_cancel]; exact hx
          cases hM.2 (conjSubgroup (g.inv a) K) hK' with
          | inl heq =>
            left; ext y; constructor
            · intro hy
              have h1 : (conjSubgroup (g.inv a) K).carrier (g.conj (g.inv a) y) := by
                change K.carrier (g.conj (g.inv (g.inv a)) (g.conj (g.inv a) y))
                rw [g.inv_inv, g.conj_cancel_inv]; exact hy
              rw [heq] at h1; exact h1
            · exact hK y
          | inr htop =>
            right
            have h1 := conjSubgroup_card (g.inv a) K
            rw [htop, Subgroup.card_top] at h1
            exact Subgroup.eq_top_of_card_eq h1.symm)
    have hconjAt_inj : ∀ q1 q2 : QuotType (normalizer M), conjAt q1 = conjAt q2 → q1 = q2 := by
      intro q1 q2
      refine Quotient.ind (motive := fun u => conjAt u = conjAt q2 → u = q2) (fun a => ?_) q1
      refine Quotient.ind (motive := fun v => conjAt (mkQ (normalizer M) a) = conjAt v → mkQ (normalizer M) a = v) (fun b => ?_) q2
      intro heq
      exact Quotient.sound ((conjSubgroup_eq_iff M a b).mp heq)
    have hcard_nonone : ∀ q : QuotType (normalizer M),
        countP g.elems (fun x => x ≠ g.one ∧ (conjAt q).carrier x) = M.card - 1 :=
      Quotient.ind (motive := fun q => countP g.elems (fun x => x ≠ g.one ∧ (conjAt q).carrier x) = M.card - 1) (fun a => by
        have hsplit : countP g.elems (fun x => x = g.one ∨ (x ≠ g.one ∧ (conjSubgroup a M).carrier x)) =
            countP g.elems (conjSubgroup a M).carrier :=
          countP_congr (fun x _ => ⟨fun h => by rcases h with rfl | ⟨_, hx⟩; exact (conjSubgroup a M).one_mem; exact hx,
            fun hx => by by_cases h1 : x = g.one; exact Or.inl h1; exact Or.inr ⟨h1, hx⟩⟩)
        have hdisj : countP g.elems (fun x => x = g.one ∨ (x ≠ g.one ∧ (conjSubgroup a M).carrier x)) =
            countP g.elems (fun x => x = g.one) + countP g.elems (fun x => x ≠ g.one ∧ (conjSubgroup a M).carrier x) :=
          countP_disjoint_add g.elems (fun x _ ⟨h1, h2, _⟩ => h2 h1)
        have hone : countP g.elems (fun x => x = g.one) = 1 := by
          have haux : ∀ (l : List G), l.Nodup → g.one ∈ l → countP l (fun x => x = g.one) = 1 := by
            intro l
            induction l with
            | nil => intro _ h; simp at h
            | cons b t ih =>
              intro hnd hmem
              rw [List.nodup_cons] at hnd
              unfold countP; simp only [List.filter]
              cases List.mem_cons.mp hmem with
              | inl hb =>
                subst hb
                have ht0 : countP t (fun x => x = g.one) = 0 := by
                  have := countP_congr (l := t) (P := fun x => x = g.one) (Q := fun _ => False)
                    (fun x hx => ⟨fun h => hnd.1 (h ▸ hx), False.elim⟩)
                  rw [this, countP_false]
                unfold countP at ht0; simp [ht0]
              | inr ht =>
                have hne : b ≠ g.one := fun h => hnd.1 (h ▸ ht)
                simp [hne]; exact ih hnd.2 ht
          exact haux g.elems g.elems_nodup (g.elems_complete g.one)
        have hcard : countP g.elems (conjSubgroup a M).carrier = M.card := conjSubgroup_card a M
        show countP g.elems (fun x => x ≠ g.one ∧ (conjSubgroup a M).carrier x) = M.card - 1
        omega)
    have hsum : ∀ cs : List (QuotType (normalizer M)), cs.Nodup →
        countP g.elems (fun x => x ≠ g.one ∧ ∃ q ∈ cs, (conjAt q).carrier x) = cs.length * (M.card - 1) := by
      intro cs
      induction cs with
      | nil =>
        intro _
        have : countP g.elems (fun x => x ≠ g.one ∧ ∃ q ∈ ([] : List _), (conjAt q).carrier x) =
            countP g.elems (fun _ => False) :=
          countP_congr (fun _ _ => ⟨fun ⟨_, _, h, _⟩ => by simp at h, False.elim⟩)
        rw [this, countP_false]; simp
      | cons c t ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        have hcongr : countP g.elems (fun x => x ≠ g.one ∧ ∃ q ∈ c :: t, (conjAt q).carrier x) =
            countP g.elems (fun x => (x ≠ g.one ∧ (conjAt c).carrier x) ∨
                                     (x ≠ g.one ∧ ∃ q ∈ t, (conjAt q).carrier x)) :=
          countP_congr (fun x _ => ⟨fun ⟨hne, q, hq, hqx⟩ => by
            cases List.mem_cons.mp hq with
            | inl h => subst h; exact Or.inl ⟨hne, hqx⟩
            | inr h => exact Or.inr ⟨hne, q, h, hqx⟩,
            fun h => by rcases h with ⟨hne, hc⟩ | ⟨hne, q, hqt, hqx⟩
                        · exact ⟨hne, c, List.mem_cons_self, hc⟩
                        · exact ⟨hne, q, List.mem_cons_of_mem c hqt, hqx⟩⟩)
        rw [hcongr, countP_disjoint_add g.elems]
        · rw [hcard_nonone c, ih hnd.2, List.length_cons, Nat.succ_mul]; omega
        · intro x _ ⟨⟨hne, hxc⟩, ⟨_, q, hqt, hxq⟩⟩
          have hcq : conjAt c ≠ conjAt q := fun heq => hnd.1 (hconjAt_inj c q heq ▸ hqt)
          have hbot := hdisj_max (conjAt c) (conjAt q) (hconjAt_max c) (hconjAt_max q) hcq
          have hxbot : (Subgroup.bot g).carrier x := hbot ▸ ⟨hxc, hxq⟩
          exact hne hxbot
    have hfin := hsum (dedup (g.elems.map (mkQ (normalizer M)))) (nodup_dedup _)
    have heq : countP g.elems (inConjUnion M) =
        countP g.elems (fun x => x ≠ g.one ∧ ∃ q ∈ dedup (g.elems.map (mkQ (normalizer M))), (conjAt q).carrier x) :=
      countP_congr (fun x _ => ⟨fun ⟨hne, a, ha⟩ =>
        ⟨hne, mkQ (normalizer M) a, mem_dedup.mpr (List.mem_map.mpr ⟨a, g.elems_complete a, rfl⟩), ha⟩,
        fun ⟨hne, q, _, hq⟩ =>
          ⟨hne, Quotient.ind (motive := fun u => (conjAt u).carrier x → ∃ a, (conjSubgroup a M).carrier x)
            (fun a ha => ⟨a, ha⟩) q hq⟩⟩)
    rw [heq, hfin]
  -- Step 3: Pick a maximal subgroup `M1`, find an element `y ≠ 1` outside `inConjUnion M1`,
  -- pick a maximal subgroup `M2` containing `⟨y⟩`, and derive the counting contradiction!
  rcases exists_maximal_subgroup hsimp.1 with ⟨M1, _, hM1⟩
  have ⟨hM1_nbot, hM1_norm, hM1_card⟩ := hmax_props M1 hM1
  have ⟨hk1_mul, hk1_cnt⟩ := hcount_conj M1 hM1
  generalize hk1_def : (dedup (g.elems.map (mkQ (normalizer M1)))).length = k1 at hk1_mul hk1_cnt
  have hk1_ge2 : 2 ≤ k1 := by
    by_cases h0 : k1 = 0
    · rw [h0, Nat.zero_mul] at hk1_mul; have := g.order_pos; omega
    · by_cases h1 : k1 = 1
      · rw [h1, Nat.one_mul] at hk1_mul
        exact absurd (Subgroup.eq_top_of_card_eq hk1_mul) hM1.1
      · omega
  -- Count non-identity elements in `G`: `g.order - 1`
  have hnonone_G : countP g.elems (fun x => x ≠ g.one) = g.order - 1 := by
    have h1 := countP_disjoint_add g.elems (P := fun x => x = g.one) (Q := fun x => x ≠ g.one)
      (fun x _ ⟨a, b⟩ => b a)
    have h2 : countP g.elems (fun x => x = g.one ∨ x ≠ g.one) = g.order := by
      have := countP_congr (l := g.elems) (P := fun x => x = g.one ∨ x ≠ g.one) (Q := fun _ => True)
        (fun x _ => ⟨fun _ => trivial, fun _ => Classical.em (x = g.one)⟩)
      rw [this, countP_true]; rfl
    have hone : countP g.elems (fun x => x = g.one) = 1 := by
      have haux : ∀ (l : List G), l.Nodup → g.one ∈ l → countP l (fun x => x = g.one) = 1 := by
        intro l
        induction l with
        | nil => intro _ h; simp at h
        | cons b t ih =>
          intro hnd hmem
          rw [List.nodup_cons] at hnd
          unfold countP; simp only [List.filter]
          cases List.mem_cons.mp hmem with
          | inl hb =>
            subst hb
            have ht0 : countP t (fun x => x = g.one) = 0 := by
              have := countP_congr (l := t) (P := fun x => x = g.one) (Q := fun _ => False)
                (fun x hx => ⟨fun h => hnd.1 (h ▸ hx), False.elim⟩)
              rw [this, countP_false]
            unfold countP at ht0; simp [ht0]
          | inr ht =>
            have hne : b ≠ g.one := fun h => hnd.1 (h ▸ ht)
            simp [hne]; exact ih hnd.2 ht
      exact haux g.elems g.elems_nodup (g.elems_complete g.one)
    omega
  -- `k1 * (M1.card - 1) = g.order - k1 < g.order - 1`, so `∃ y ≠ 1, ¬ inConjUnion M1 y`:
  have hex_y : ∃ y : G, y ≠ g.one ∧ ¬ inConjUnion M1 y := by
    apply Classical.byContradiction
    intro hall
    have hge : g.order - 1 ≤ countP g.elems (inConjUnion M1) := by
      rw [← hnonone_G]
      apply countP_le
      intro x _ hne
      apply Classical.byContradiction
      intro hnin
      exact hall ⟨x, hne, hnin⟩
    have hmul_sub : k1 * (M1.card - 1) + k1 = k1 * M1.card := by
      have h1 : M1.card = (M1.card - 1) + 1 := by omega
      calc k1 * (M1.card - 1) + k1
          = k1 * (M1.card - 1) + k1 * 1 := by rw [Nat.mul_one]
        _ = k1 * ((M1.card - 1) + 1) := (Nat.mul_add k1 (M1.card - 1) 1).symm
        _ = k1 * M1.card := by rw [← h1]
    rw [hk1_cnt] at hge
    omega
  rcases hex_y with ⟨y, hyne, hynin⟩
  have hCy_ne_top : cyclicSubgroup g y ≠ Subgroup.top g := by
    intro htop
    have hnilC := cyclicSubgroup_nilpotent g y
    rw [htop] at hnilC
    exact hnnil (isNilpotent_of_surj (FinHom.incl (Subgroup.top g)) (fun z => ⟨⟨z, trivial⟩, rfl⟩) hnilC)
  rcases exists_maximal_subgroup hCy_ne_top with ⟨M2, hCy_le_M2, hM2⟩
  have ⟨_, _, hM2_card⟩ := hmax_props M2 hM2
  have ⟨hk2_mul, hk2_cnt⟩ := hcount_conj M2 hM2
  generalize hk2_def : (dedup (g.elems.map (mkQ (normalizer M2)))).length = k2 at hk2_mul hk2_cnt
  -- `inConjUnion M1` and `inConjUnion M2` are disjoint!
  have hdisj_unions : ∀ x ∈ g.elems, ¬ (inConjUnion M1 x ∧ inConjUnion M2 x) := by
    intro x _ ⟨⟨hne, a, ha⟩, ⟨_, b, hb⟩⟩
    -- If `conjSubgroup a M1 = conjSubgroup b M2`, then `y ∈ M2 = conjSubgroup (b⁻¹ a) M1`, contradicting `hynin`!
    have hM12_ne : conjSubgroup a M1 ≠ conjSubgroup b M2 := by
      intro heq
      apply hynin
      refine ⟨hyne, g.mul (g.inv b) a, ?_⟩
      change M1.carrier (g.conj (g.inv (g.mul (g.inv b) a)) y)
      rw [g.inv_mul_rev, g.inv_inv, ← g.conj_conj]
      have hyM2 : M2.carrier y := hCy_le_M2 y (le_subgroupGen g rfl)
      have h1 := congrArg (fun S : Subgroup g => S.carrier (g.conj b y)) heq
      have h2 : M1.carrier (g.conj (g.inv a) (g.conj b y)) = M2.carrier (g.conj (g.inv b) (g.conj b y)) := h1
      rw [g.conj_inv_cancel] at h2
      exact h2.mpr hyM2
    have hmax_a : IsMaximalSubgroup (conjSubgroup a M1) := by
      refine ⟨fun htop => hM1.1 (Subgroup.eq_top_of_card_eq ((conjSubgroup_card a M1).symm.trans (htop ▸ Subgroup.card_top g))),
        fun K hK => ?_⟩
      have hK' : M1 ≤ conjSubgroup (g.inv a) K := by
        intro z hz; change K.carrier (g.conj (g.inv (g.inv a)) z); rw [g.inv_inv]
        apply hK; change M1.carrier (g.conj (g.inv a) (g.conj a z)); rw [g.conj_inv_cancel]; exact hz
      cases hM1.2 (conjSubgroup (g.inv a) K) hK' with
      | inl heq =>
        left; ext z; constructor
        · intro hz
          have h1 : (conjSubgroup (g.inv a) K).carrier (g.conj (g.inv a) z) := by
            change K.carrier (g.conj (g.inv (g.inv a)) (g.conj (g.inv a) z))
            rw [g.inv_inv, g.conj_cancel_inv]; exact hz
          rw [heq] at h1; exact h1
        · exact hK z
      | inr htop =>
        right; exact Subgroup.eq_top_of_card_eq ((conjSubgroup_card (g.inv a) K).symm.trans (htop ▸ Subgroup.card_top g))
    have hmax_b : IsMaximalSubgroup (conjSubgroup b M2) := by
      refine ⟨fun htop => hM2.1 (Subgroup.eq_top_of_card_eq ((conjSubgroup_card b M2).symm.trans (htop ▸ Subgroup.card_top g))),
        fun K hK => ?_⟩
      have hK' : M2 ≤ conjSubgroup (g.inv b) K := by
        intro z hz; change K.carrier (g.conj (g.inv (g.inv b)) z); rw [g.inv_inv]
        apply hK; change M2.carrier (g.conj (g.inv b) (g.conj b z)); rw [g.conj_inv_cancel]; exact hz
      cases hM2.2 (conjSubgroup (g.inv b) K) hK' with
      | inl heq =>
        left; ext z; constructor
        · intro hz
          have h1 : (conjSubgroup (g.inv b) K).carrier (g.conj (g.inv b) z) := by
            change K.carrier (g.conj (g.inv (g.inv b)) (g.conj (g.inv b) z))
            rw [g.inv_inv, g.conj_cancel_inv]; exact hz
          rw [heq] at h1; exact h1
        · exact hK z
      | inr htop =>
        right; exact Subgroup.eq_top_of_card_eq ((conjSubgroup_card (g.inv b) K).symm.trans (htop ▸ Subgroup.card_top g))
    have hbot := hdisj_max (conjSubgroup a M1) (conjSubgroup b M2) hmax_a hmax_b hM12_ne
    have hxbot : (Subgroup.bot g).carrier x := hbot ▸ ⟨ha, hb⟩
    exact hne hxbot
  -- Final counting contradiction:
  have hsum_le : countP g.elems (inConjUnion M1) + countP g.elems (inConjUnion M2) ≤ g.order - 1 := by
    rw [← countP_disjoint_add g.elems hdisj_unions, ← hnonone_G]
    apply countP_le
    intro x _ hx
    rcases hx with ⟨hne, _⟩ | ⟨hne, _⟩ <;> exact hne
  rw [hk1_cnt, hk2_cnt] at hsum_le
  have h2M1 : M1.card ≤ 2 * (M1.card - 1) := by omega
  have h2M2 : M2.card ≤ 2 * (M2.card - 1) := by omega
  have h1 : g.order ≤ 2 * (k1 * (M1.card - 1)) := by
    calc g.order = k1 * M1.card := hk1_mul.symm
      _ ≤ k1 * (2 * (M1.card - 1)) := Nat.mul_le_mul_left k1 h2M1
      _ = 2 * (k1 * (M1.card - 1)) := by rw [Nat.mul_left_comm]
  have h2 : g.order ≤ 2 * (k2 * (M2.card - 1)) := by
    calc g.order = k2 * M2.card := hk2_mul.symm
      _ ≤ k2 * (2 * (M2.card - 1)) := Nat.mul_le_mul_left k2 h2M2
      _ = 2 * (k2 * (M2.card - 1)) := by rw [Nat.mul_left_comm]
  have hord_pos := g.order_pos
  omega

/-- **Schmidt's Solubility Theorem (Zero-Sylow):**
    Every minimal non-nilpotent finite group is solvable. -/
theorem minimal_non_nilpotent_solvable : ∀ (n : Nat) {G : Type} (g : FinGroup G),
    g.order ≤ n → ¬ IsNilpotent g →
    (∀ H : Subgroup g, H ≠ Subgroup.top g → H.IsNilpotent) → IsSolvable g := by
  intro n
  induction n with
  | zero =>
    intro G g hord _ _
    have := g.order_pos; omega
  | succ n ih =>
    intro G g hord hnnil hprop
    by_cases hsimp : IsSimple g
    · exact False.elim (not_simple_minimal_non_nilpotent g hsimp hnnil hprop)
    · -- Since `g` is not nilpotent, `bot ≠ top`, so there exists a proper nontrivial normal subgroup `N`:
      have hne : Subgroup.bot g ≠ Subgroup.top g := by
        intro heq; apply hnnil
        refine ⟨0, fun x => ?_⟩
        have hx : (Subgroup.bot g).carrier x := by rw [heq]; trivial
        exact hx
      have hexN : ∃ N : Subgroup g, N.IsNormal ∧ N ≠ Subgroup.bot g ∧ N ≠ Subgroup.top g := by
        apply Classical.byContradiction; intro hnone
        apply hsimp; refine ⟨hne, fun N hN => ?_⟩
        by_cases hb : N = Subgroup.bot g
        · exact Or.inl hb
        · by_cases ht : N = Subgroup.top g
          · exact Or.inr ht
          · exact False.elim (hnone ⟨N, hN, hb, ht⟩)
      rcases hexN with ⟨N, hN, hNnbot, hNntop⟩
      have hNnil : N.IsNilpotent := hprop N hNntop
      -- `|G / N| < |G| ≤ n + 1`, so `|G / N| ≤ n`:
      have hNcard : 2 ≤ N.card := by
        have hlt := Subgroup.card_lt_of_lt (H := Subgroup.bot g) (K := N)
          (fun x hx => by change x = g.one at hx; subst hx; exact N.one_mem) (Ne.symm hNnbot)
        have hpos := Subgroup.card_pos (Subgroup.bot g)
        omega
      have hqord : (quotFinGroup N hN).order ≤ n := by
        have hmul := quot_order_mul_card N hN
        have hqpos := (quotFinGroup N hN).order_pos
        have h1 : (quotFinGroup N hN).order * 2 ≤ (quotFinGroup N hN).order * N.card :=
          Nat.mul_le_mul_left _ hNcard
        omega
      -- Either `G / N` is nilpotent (hence solvable of height ≤ 1) or minimal non-nilpotent (hence solvable by IH):
      have hqsol : IsSolvable (quotFinGroup N hN) := by
        by_cases hqnil : IsNilpotent (quotFinGroup N hN)
        · exact ⟨1, by rw [fittingSeries_one]; exact (fittingSubgroup_eq_top_iff _).mpr hqnil⟩
        · apply ih (quotFinGroup N hN) hqord hqnil
          intro Q hQntop
          let H := (mkQHom N hN).comap Q
          have hHntop : H ≠ Subgroup.top g := by
            intro htop; apply hQntop
            ext q; constructor
            · intro _; trivial
            · intro _; rcases mkQHom_surj N hN q with ⟨x, rfl⟩
              have hx : H.carrier x := by rw [htop]; trivial
              exact hx
          have hHnil : H.IsNilpotent := hprop H hHntop
          exact isNilpotent_of_surj
            { toFun := fun x => ⟨mkQ N x.1, x.2⟩
              map_mul := fun _ _ => rfl }
            (fun y => by
              rcases mkQHom_surj N hN y.1 with ⟨x, hx⟩
              have hxH : H.carrier x := by
                show Q.carrier ((mkQHom N hN).toFun x); rw [hx]; exact y.2
              exact ⟨⟨x, hxH⟩, Subtype.ext hx⟩)
            hHnil
      exact solvable_of_nilpotent_normal_quotient hN hNnil hqsol

/-- **Theorem 3a (Zero-Sylow Schmidt Height-2 Theorem):**
    Every non-nilpotent finite group `G` has a soluble subgroup `K` of exact Fitting height `2`. -/
theorem non_nilpotent_has_solvable_height_two {G : Type} (g : FinGroup G)
    (hnnil : ¬ IsNilpotent g) : ∃ K : Subgroup g, HasFittingHeight K.toFinGroup 2 := by
  have hex : ∃ n, ∃ S : Subgroup g, ¬ S.IsNilpotent ∧ S.card = n :=
    ⟨g.order, Subgroup.top g,
      fun htop => hnnil (isNilpotent_of_surj (FinHom.incl (Subgroup.top g)) (fun y => ⟨⟨y, trivial⟩, rfl⟩) htop),
      Subgroup.card_top g⟩
  rcases exists_min_nat hex with ⟨n, ⟨S, hSnnil, hScard⟩, hmin⟩
  have hSprop : ∀ H : Subgroup S.toFinGroup, H ≠ Subgroup.top S.toFinGroup → H.IsNilpotent := by
    intro H hHntop
    let H' : Subgroup g := Subgroup.liftSub H
    have hH'_lt : H'.card < S.card := by
      have hle : H' ≤ S := fun _ hx => hx.1
      have hne : H' ≠ S := by
        intro heq; apply hHntop
        ext ⟨x, hxS⟩; constructor
        · intro _; trivial
        · intro _; have : H'.carrier x := heq ▸ hxS; exact this.2
      exact Subgroup.card_lt_of_lt hle hne
    have hH'_nil : H'.IsNilpotent := by
      apply Classical.byContradiction
      intro hnn
      exact hmin H'.card (by omega) ⟨H', hnn, rfl⟩
    exact isNilpotent_of_inj
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, map_mul := fun _ _ => rfl }
      (fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hab)))
      hH'_nil
  have hSsol : IsSolvable S.toFinGroup :=
    minimal_non_nilpotent_solvable S.toFinGroup.order S.toFinGroup (Nat.le_refl _) hSnnil hSprop
  rcases exists_hasFittingHeight_of_solvable hSsol with ⟨k, hk⟩
  have hk_ge2 : 2 ≤ k := by
    cases k with
    | zero =>
      exfalso; apply hSnnil
      refine ⟨0, fun x => ?_⟩
      have hx : (fittingSeries S.toFinGroup 0).carrier x := by rw [hk.1]; trivial
      exact hx
    | succ k' =>
      cases k' with
      | zero =>
        exfalso; apply hSnnil
        have h1 := hk.1
        rw [fittingSeries_one] at h1
        exact (fittingSubgroup_eq_top_iff S.toFinGroup).mp h1
      | succ _ => omega
  exact (kourovka_19_82_truncation_equiv g 2).mpr ⟨S, k, hk_ge2, hk⟩

/-- **Theorem 3b (Unconditional Resolution of Kourovka 19.82 for `h*(G) ≤ 2`):**
    For every finite group `G` and every `m ≤ 2`, if `h*(G) = m`, then `G` has a soluble
    subgroup `K` with `h(K) = m`. -/
theorem kourovka_19_82_height_le_two {G : Type} (g : FinGroup G) {m : Nat} (hm : m ≤ 2)
    (hh : HasGenFittingHeight g m) : ∃ K : Subgroup g, HasFittingHeight K.toFinGroup m := by
  cases m with
  | zero =>
    refine ⟨Subgroup.bot g, ?_, fun k hk => by omega⟩
    ext ⟨x, hx⟩; constructor
    · intro _; trivial
    · intro _; exact Subtype.ext hx
  | succ m' =>
    cases m' with
    | zero =>
      -- `h*(G) = 1`: `G ≠ 1`, so pick `a ≠ 1`; `K = ⟨a⟩` is nontrivial abelian, hence `h(K) = 1`!
      have hne_top : Subgroup.bot g ≠ Subgroup.top g := hh.2 0 (by omega)
      have hex_a : ∃ a : G, a ≠ g.one := by
        apply Classical.byContradiction; intro hall; apply hne_top
        ext x; constructor
        · intro _; trivial
        · intro _; apply Classical.byContradiction; intro hne; exact hall ⟨x, hne⟩
      rcases hex_a with ⟨a, ha⟩
      let K := cyclicSubgroup g a
      refine ⟨K, ?_, ?_⟩
      · rw [fittingSeries_one]
        exact (fittingSubgroup_eq_top_iff K.toFinGroup).mpr (cyclicSubgroup_nilpotent g a)
      · intro k hk htop
        have hk0 : k = 0 := by omega
        subst hk0
        have hmem : (fittingSeries K.toFinGroup 0).carrier ⟨a, le_subgroupGen g rfl⟩ := by
          rw [htop]; trivial
        exact ha (congrArg Subtype.val hmem)
    | succ m'' =>
      have hm0 : m'' = 0 := by omega
      subst hm0
      -- `h*(G) = 2`: `F*(G) ≠ G`, hence `F(G) ≠ G`, so `G` is not nilpotent!
      have hnnil : ¬ IsNilpotent g := by
        intro hnil
        have hFtop : fittingSubgroup g = Subgroup.top g := (fittingSubgroup_eq_top_iff g).mpr hnil
        have hFs_top : genFittingSeries g 1 = Subgroup.top g := by
          rw [genFittingSeries_one]
          apply Subgroup.le_antisymm (fun _ _ => trivial)
          rw [← hFtop]; exact fittingSubgroup_le_genFittingSubgroup g
        exact hh.2 1 (by omega) hFs_top
      exact non_nilpotent_has_solvable_height_two g hnnil


/-! ## Section 6: Theorems 4, 5 & 6 — Constrained `h*(G) = 3`, Minimal Counterexample
    Reductions, and Semisimple Non-Trivial Component-Permutation Theorem -/

/-- Surjective homomorphism preserves the Fitting series: `f(F_k(G)) ≤ F_k(H)`. -/
theorem fittingSeries_map_le_of_surj {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (f : FinHom g h) (hsurj : ∀ y, ∃ x, f.toFun x = y) :
    ∀ k, f.map (fittingSeries g k) ≤ fittingSeries h k := by
  intro k
  induction k with
  | zero =>
    rintro _ ⟨x, hx, rfl⟩
    change x = g.one at hx; subst hx; exact f.map_one
  | succ k ih =>
    let Mg := fittingSeries g k
    let Mh := fittingSeries h k
    have hMg := fittingSeries_normal g k
    have hMh := fittingSeries_normal h k
    -- Induced surjection `qf : G / Mg → H / Mh`:
    let qf : FinHom (quotFinGroup Mg hMg) (quotFinGroup Mh hMh) :=
      quotLiftHom ((mkQHom Mh hMh).comp f) Mg hMg (fun x hx => by
        show mkQ Mh (f.toFun x) = mkQ Mh h.one
        rw [mkQ_eq_iff]; change Mh.carrier (h.mul (h.inv (f.toFun x)) h.one)
        rw [h.mul_one]; exact Mh.inv_mem (ih (f.toFun x) ⟨x, hx, rfl⟩))
    have hqf_surj : ∀ q, ∃ p, qf.toFun p = q := by
      intro q
      rcases mkQHom_surj Mh hMh q with ⟨y, rfl⟩
      rcases hsurj y with ⟨x, rfl⟩
      exact ⟨mkQ Mg x, rfl⟩
    have himg_norm : (qf.map (fittingSubgroup (quotFinGroup Mg hMg))).IsNormal :=
      qf.map_normal_of_surj hqf_surj (fittingSubgroup_normal _)
    have himg_nil : (qf.map (fittingSubgroup (quotFinGroup Mg hMg))).IsNilpotent :=
      isNilpotent_of_surj
        { toFun := fun x => ⟨qf.toFun x.1, ⟨x.1, x.2, rfl⟩⟩
          map_mul := fun a b => Subtype.ext (qf.map_mul a.1 b.1) }
        (fun y => by rcases y.2 with ⟨p, hp, hpe⟩; exact ⟨⟨p, hp⟩, Subtype.ext hpe⟩)
        (fittingSubgroup_nilpotent _)
    have hle := le_fittingSubgroup himg_norm himg_nil
    rintro _ ⟨x, hx, rfl⟩
    exact hle (mkQ Mh (f.toFun x)) ⟨mkQ Mg x, hx, rfl⟩

/-- Surjective homomorphisms cannot increase Fitting height: `h(H) ≤ h(G)`. -/
theorem fittingHeight_le_of_surj {G H : Type} {g : FinGroup G} {h : FinGroup H}
    (f : FinHom g h) (hsurj : ∀ y, ∃ x, f.toFun x = y)
    {k m : Nat} (hg : HasFittingHeight g k) (hh : HasFittingHeight h m) : m ≤ k := by
  by_cases hlt : k < m
  · exfalso
    apply hh.2 k hlt
    apply Subgroup.le_antisymm (fun _ _ => trivial)
    intro y _
    rcases hsurj y with ⟨x, rfl⟩
    apply fittingSeries_map_le_of_surj f hsurj k
    have hx : (fittingSeries g k).carrier x := by rw [hg.1]; trivial
    exact ⟨x, hx, rfl⟩
  · omega

/-- If `G` is solvable, `F(G) ≠ 1`, and `G / F(G)` is not nilpotent, then `G` has Fitting height `≥ 3`. -/
theorem fittingHeight_ge_three_of_nonnilpotent_quot_fitting {G : Type} (g : FinGroup G)
    (hsol : IsSolvable g) (hFne : fittingSubgroup g ≠ Subgroup.bot g)
    (hqnnil : ¬ IsNilpotent (quotFinGroup (fittingSubgroup g) (fittingSubgroup_normal g))) :
    ∃ k, 3 ≤ k ∧ HasFittingHeight g k := by
  rcases exists_hasFittingHeight_of_solvable hsol with ⟨k, hk⟩
  cases k with
  | zero =>
    exfalso; apply hFne
    apply Subgroup.le_antisymm _ (fun x hx => by change x = g.one at hx; subst hx; exact (fittingSubgroup g).one_mem)
    intro x _
    have : (fittingSeries g 0).carrier x := by rw [hk.1]; trivial
    exact this
  | succ d =>
    have hd := (hasFittingHeight_succ_iff_quot_fitting g hFne d).mp hk
    have hd_ge2 : 2 ≤ d := by
      cases d with
      | zero =>
        exfalso; apply hqnnil
        refine ⟨0, fun q => ?_⟩
        have : (fittingSeries (quotFinGroup (fittingSubgroup g) (fittingSubgroup_normal g)) 0).carrier q := by
          rw [hd.1]; trivial
        exact this
      | succ d' =>
        cases d' with
        | zero =>
          exfalso; apply hqnnil
          have h1 := hd.1
          rw [fittingSeries_one] at h1
          exact (fittingSubgroup_eq_top_iff _).mp h1
        | succ _ => omega
    exact ⟨d + 1, by omega, hk⟩

/-- Every subgroup of a solvable group is solvable. -/
theorem isSolvable_subgroup {G : Type} {g : FinGroup G} (H : Subgroup g) (hsol : IsSolvable g) :
    IsSolvable H.toFinGroup := by
  rcases hsol with ⟨k, hk⟩
  -- Prove by induction on `j`: `H.restrictSub (F_j(G)) ≤ F_j(H)`!
  have hsub : ∀ j, H.restrictSub (fittingSeries g j) ≤ fittingSeries H.toFinGroup j := by
    intro j
    induction j with
    | zero => intro ⟨_, hx⟩ hx0; exact Subtype.ext hx0
    | succ j ih =>
      -- `H ∩ F_{j+1}(G)` modulo `F_j(H)` is a normal nilpotent subgroup of `H / F_j(H)`!
      let A := H.restrictSub (fittingSeries g (j + 1))
      have hA : A.IsNormal := H.restrictSub_normal (fittingSeries_normal g (j + 1))
      let Mh := fittingSeries H.toFinGroup j
      have hMh := fittingSeries_normal H.toFinGroup j
      let πh := mkQHom Mh hMh
      let Abar := πh.map A
      have hAbar_norm : Abar.IsNormal := πh.map_normal_of_surj (mkQHom_surj Mh hMh) hA
      -- Map `A → G / F_j(G)` lands in `F(G / F_j(G))` (nilpotent), with kernel `H ∩ F_j(G) ≤ Mh`!
      let Mg := fittingSeries g j
      have hMg := fittingSeries_normal g j
      let φ : FinHom A.toFinGroup (fittingSubgroup (quotFinGroup Mg hMg)).toFinGroup :=
        { toFun := fun x => ⟨mkQ Mg x.1.1, x.2⟩
          map_mul := fun _ _ => rfl }
      let K := A.restrictSub (H.restrictSub Mg)
      have hK_norm : K.IsNormal := A.restrictSub_normal (H.restrictSub_normal hMg)
      have hker_φ : K ≤ φ.ker := by
        intro ⟨⟨x, _⟩, _⟩ hxMg
        apply Subtype.ext
        show mkQ Mg x = mkQ Mg g.one
        rw [mkQ_eq_iff]; change Mg.carrier (g.mul (g.inv x) g.one)
        rw [g.mul_one]; exact Mg.inv_mem hxMg
      let qφ := quotLiftHom φ K hK_norm hker_φ
      have hqφ_inj : ∀ a b, qφ.toFun a = qφ.toFun b → a = b := by
        intro a b hab
        refine Quotient.ind (motive := fun u => qφ.toFun u = qφ.toFun b → u = b) (fun ⟨⟨x, hx⟩, hxA⟩ => ?_) a hab
        refine Quotient.ind (motive := fun v => qφ.toFun (mkQ K ⟨⟨x, hx⟩, hxA⟩) = qφ.toFun v → mkQ K ⟨⟨x, hx⟩, hxA⟩ = v) (fun ⟨⟨y, hy⟩, hyA⟩ => ?_) b
        intro hxy
        apply Quotient.sound
        have h1 : mkQ Mg x = mkQ Mg y := congrArg (fun z => z.1) hxy
        exact (mkQ_eq_iff x y).mp h1
      have hAK_nil : IsNilpotent (quotFinGroup K hK_norm) :=
        isNilpotent_of_inj qφ hqφ_inj (fittingSubgroup_nilpotent _)
      -- Now surject `A / K → Abar` (since `K = A ∩ (H ∩ Mg) ≤ A ∩ Mh` by `ih`):
      let ψ : FinHom A.toFinGroup Abar.toFinGroup :=
        { toFun := fun x => ⟨mkQ Mh x.1, ⟨x.1, x.2, rfl⟩⟩
          map_mul := fun _ _ => rfl }
      have hker_ψ : K ≤ ψ.ker := by
        intro ⟨x, _⟩ hxMg
        apply Subtype.ext
        show mkQ Mh x = mkQ Mh H.toFinGroup.one
        rw [mkQ_eq_iff]; change Mh.carrier (H.toFinGroup.mul (H.toFinGroup.inv x) H.toFinGroup.one)
        rw [H.toFinGroup.mul_one]; exact Mh.inv_mem (ih x hxMg)
      let qψ := quotLiftHom ψ K hK_norm hker_ψ
      have hqψ_surj : ∀ y : {u // Abar.carrier u}, ∃ q, qψ.toFun q = y := by
        rintro ⟨_, ⟨x, hxA, rfl⟩⟩
        exact ⟨mkQ K ⟨x, hxA⟩, rfl⟩
      have hAbar_nil : Abar.IsNilpotent := isNilpotent_of_surj qψ hqψ_surj hAK_nil
      have hle := le_fittingSubgroup hAbar_norm hAbar_nil
      intro x hxA
      exact hle (mkQ Mh x) ⟨x, hxA, rfl⟩
  refine ⟨k, ?_⟩
  apply Subgroup.le_antisymm (fun _ _ => trivial)
  intro x _
  apply hsub k x
  show (fittingSeries g k).carrier x.1
  rw [hk]; trivial

/-- Extension of a solvable normal subgroup `N ◁ G` by a solvable quotient `G / N` is solvable. -/
theorem solvable_of_solvable_normal_quotient : ∀ (d : Nat) {G : Type} {g : FinGroup G}
    {N : Subgroup g} (hN : N.IsNormal),
    fittingSeries N.toFinGroup d = Subgroup.top N.toFinGroup →
    IsSolvable (quotFinGroup N hN) → IsSolvable g := by
  intro d
  induction d with
  | zero =>
    intro G g N hN hN0 hq
    have hNnil : N.IsNilpotent := ⟨0, fun x => by
      have : (fittingSeries N.toFinGroup 0).carrier x := by rw [hN0]; trivial
      exact this⟩
    exact solvable_of_nilpotent_normal_quotient hN hNnil hq
  | succ d ih =>
    intro G g N hN hNd1 hq
    -- `F(N) = F(G) ∩ N` is normal and nilpotent in `G`!
    let M : Subgroup g := (fittingSubgroup g).inter N
    have hM : M.IsNormal := Subgroup.inter_normal (fittingSubgroup_normal g) hN
    have hMnil : M.IsNilpotent := isNilpotent_subgroup (fun _ hx => hx.1) (fittingSubgroup_nilpotent g)
    -- Show `G / M` is solvable by IH on `N / M`:
    let πM := mkQHom M hM
    let Nbar := πM.map N
    have hNbar : Nbar.IsNormal := πM.map_normal_of_surj (mkQHom_surj M hM) hN
    -- `(G / M) / Nbar ≅ G / N` is solvable:
    have hMN : M ≤ N := fun _ hx => hx.2
    have e3 := thirdIso hM hN hMN
    have hq_Nbar : IsSolvable (quotFinGroup Nbar hNbar) := by
      rcases exists_hasFittingHeight_of_solvable hq with ⟨m, hm⟩
      exact ⟨m, (hasFittingHeight_of_iso e3.symm hm).1⟩
    -- `Nbar ≅ N / (N ∩ M) = N / F(N)` has `F_d(Nbar) = top`!
    have eN := quotSubgroupIso hM hN hMN
    have hM_eq_FN : N.restrictSub M = fittingSubgroup N.toFinGroup := by
      have h1 := fittingSubgroup_normal_sub hN
      ext ⟨x, hxN⟩; constructor
      · intro hxM
        have : (Subgroup.liftSub (fittingSubgroup N.toFinGroup)).carrier x := by rw [h1]; exact hxM
        exact this.2
      · intro hxF
        have : ((fittingSubgroup g).inter N).carrier x := by rw [← h1]; exact ⟨hxN, hxF⟩
        exact this
    have hNd_quot : fittingSeries (quotFinGroup (N.restrictSub M) (N.restrictSub_normal hM)) d =
        Subgroup.top _ := by
      have hshift := fittingSeries_succ_eq_comap_quot N.toFinGroup d
      have hcast : ∀ (A B : Subgroup N.toFinGroup) (hA : A.IsNormal) (hB : B.IsNormal),
          A = B →
          fittingSeries (quotFinGroup B hB) d = Subgroup.top _ →
          fittingSeries (quotFinGroup A hA) d = Subgroup.top _ := by
        intro A B hA hB hAB htop; subst hAB; exact htop
      apply hcast _ _ (N.restrictSub_normal hM) (fittingSubgroup_normal N.toFinGroup) hM_eq_FN
      ext q; constructor
      · intro _; trivial
      · intro _
        rcases mkQHom_surj (fittingSubgroup N.toFinGroup) (fittingSubgroup_normal N.toFinGroup) q with ⟨x, rfl⟩
        have hx : (fittingSeries N.toFinGroup (d + 1)).carrier x := by rw [hNd1]; trivial
        rw [hshift] at hx; exact hx
    have hNbar_d : fittingSeries Nbar.toFinGroup d = Subgroup.top Nbar.toFinGroup := by
      rw [← fittingSeries_map_iso eN d, hNd_quot]
      ext y; constructor <;> intro _
      · trivial
      · exact ⟨eN.invHom.toFun y, trivial, eN.right_inv y⟩
    have hGM_sol : IsSolvable (quotFinGroup M hM) := ih hNbar hNbar_d hq_Nbar
    exact solvable_of_nilpotent_normal_quotient hM hMnil hGM_sol

/-- A solvable group cannot be quasisimple (every nontrivial solvable group has a nontrivial abelian quotient). -/
theorem not_isQuasisimple_of_solvable {G : Type} (g : FinGroup G)
    (hsol : IsSolvable g) : ¬ IsQuasisimple g := by
  rintro ⟨hperf, hsimp⟩
  rcases exists_hasFittingHeight_of_solvable hsol with ⟨k, hk⟩
  cases k with
  | zero =>
    -- `G = 1`, contradicting `IsSimple (G / Z(G))`:
    apply hsimp.1
    ext q; constructor
    · intro _; trivial
    · intro _
      rcases mkQHom_surj (center g) (center_normal g) q with ⟨x, rfl⟩
      have hx : x = g.one := by
        have : (fittingSeries g 0).carrier x := by rw [hk.1]; trivial
        exact this
      subst hx; rfl
  | succ k' =>
    -- `G / F_{k'}(G)` is nontrivial nilpotent, hence has nontrivial center `Z(G/F_{k'}(G))`?
    -- Even simpler: `G / F_{k'}(G)` is nontrivial nilpotent of class `c ≥ 1`, so `G / F_{k'}(G)` modulo `Z_{c-1}`?
    -- Wait: in any nontrivial nilpotent group `H`, `H / [H, H]` is nontrivial abelian!
    -- Even simpler: if `H` is nontrivial nilpotent, take `n` minimal with `Z_n(H) = H` (so `n ≥ 1`);
    -- Wait: we only need `Z_1(H) ≠ 1`, which gives `H` not simple unless `H` is abelian!
    -- In fact, in `G`, `G / F_{k'}(G)` is nontrivial and nilpotent; let `H = G / F_{k'}(G)`.
    -- Wait: `H` has a maximal proper subgroup `M` (since `H ≠ 1`); by `normalizer_gt_of_nilpotent`,
    -- `M` is NORMAL in `H`, and `H / M` has no proper nontrivial subgroups, hence `H / M` is cyclic (abelian)!
    let M0 := fittingSeries g k'
    have hM0 := fittingSeries_normal g k'
    have hM0_ntop : M0 ≠ Subgroup.top g := hk.2 k' (Nat.lt_succ_self k')
    let H := quotFinGroup M0 hM0
    have hH_nil : IsNilpotent H := by
      rw [← fittingSubgroup_eq_top_iff]
      apply Subgroup.le_antisymm (fun _ _ => trivial)
      intro q _
      rcases mkQHom_surj M0 hM0 q with ⟨x, rfl⟩
      have hx : (fittingSeries g (k' + 1)).carrier x := by rw [hk.1]; trivial
      exact hx
    have hH_ntriv : Subgroup.bot H ≠ Subgroup.top H := by
      intro heq; apply hM0_ntop
      ext x; constructor
      · intro _; trivial
      · intro _
        have hq : mkQ M0 x = mkQ M0 g.one := by
          have : (Subgroup.bot H).carrier (mkQ M0 x) := by rw [heq]; trivial
          exact this
        have hker : (mkQHom M0 hM0).ker.carrier x := hq
        rw [mkQHom_ker] at hker; exact hker
    rcases exists_maximal_subgroup hH_ntriv with ⟨M, _, hM⟩
    have hM_norm : M.IsNormal := by
      rw [normal_iff_normalizer_eq_top]
      cases hM.2 (normalizer M) (le_normalizer M) with
      | inl heq => exact absurd heq.symm (normalizer_gt_of_nilpotent hH_nil hM.1)
      | inr htop => exact htop
    -- `H / M` has no proper nontrivial subgroups, so it is cyclic, hence abelian!
    have hHM_ab : IsAbelian (quotFinGroup M hM_norm) := by
      have hHM_ntriv : Subgroup.bot (quotFinGroup M hM_norm) ≠ Subgroup.top (quotFinGroup M hM_norm) := by
        intro heq; apply hM.1
        ext y; constructor
        · intro _; trivial
        · intro _
          have hq : mkQ M y = mkQ M H.one := by
            have : (Subgroup.bot (quotFinGroup M hM_norm)).carrier (mkQ M y) := by rw [heq]; trivial
            exact this
          have hker : (mkQHom M hM_norm).ker.carrier y := hq
          rw [mkQHom_ker] at hker; exact hker
      have hex_a : ∃ a : QuotType M, a ≠ (quotFinGroup M hM_norm).one := by
        apply Classical.byContradiction; intro hall; apply hHM_ntriv
        ext a; constructor
        · intro _; trivial
        · intro _; apply Classical.byContradiction; intro hne; exact hall ⟨a, hne⟩
      rcases hex_a with ⟨a, ha⟩
      let C := cyclicSubgroup (quotFinGroup M hM_norm) a
      have hC_top : C = Subgroup.top (quotFinGroup M hM_norm) := by
        let preC := (mkQHom M hM_norm).comap C
        have hM_le_preC : M ≤ preC := fun x hx => by
          show C.carrier (mkQ M x)
          have h1 : mkQ M x = mkQ M H.one := by
            rw [mkQ_eq_iff]; change M.carrier (H.mul (H.inv x) H.one)
            rw [H.mul_one]; exact M.inv_mem hx
          rw [h1]; exact C.one_mem
        cases hM.2 preC hM_le_preC with
        | inl heq =>
          exfalso; apply ha
          rcases mkQHom_surj M hM_norm a with ⟨x, rfl⟩
          have hx : preC.carrier x := le_subgroupGen (quotFinGroup M hM_norm) rfl
          rw [heq] at hx
          show mkQ M x = mkQ M H.one
          rw [mkQ_eq_iff]; change M.carrier (H.mul (H.inv x) H.one)
          rw [H.mul_one]; exact M.inv_mem hx
        | inr htop =>
          ext q; constructor
          · intro _; trivial
          · intro _; rcases mkQHom_surj M hM_norm q with ⟨x, rfl⟩
            have : preC.carrier x := by rw [htop]; trivial
            exact this
      intro x y
      have hxC : C.carrier x := by rw [hC_top]; trivial
      have hyC : C.carrier y := by rw [hC_top]; trivial
      exact cyclicSubgroup_abelian (quotFinGroup M hM_norm) a x y hxC hyC
    -- Pull `M` back to `G`: `N = (mkQHom M0 hM0).comap M` is a proper normal subgroup of `G` with abelian quotient!
    let N := (mkQHom M0 hM0).comap M
    have hN : N.IsNormal := (mkQHom M0 hM0).comap_normal hM_norm
    have hGN_ab : IsAbelian (quotFinGroup N hN) := by
      intro q1 q2
      refine Quotient.ind (motive := fun u => (quotFinGroup N hN).mul u q2 = (quotFinGroup N hN).mul q2 u) (fun x => ?_) q1
      refine Quotient.ind (motive := fun v => (quotFinGroup N hN).mul (mkQ N x) v = (quotFinGroup N hN).mul v (mkQ N x)) (fun y => ?_) q2
      apply Quotient.sound
      have hab := hHM_ab (mkQ M (mkQ M0 x)) (mkQ M (mkQ M0 y))
      exact (mkQ_eq_iff (mkQ M0 (g.mul x y)) (mkQ M0 (g.mul y x))).mp hab
    have hNtop := hperf N hN hGN_ab
    apply hM.1
    ext q; constructor
    · intro _; trivial
    · intro _; rcases mkQHom_surj M0 hM0 q with ⟨x, rfl⟩
      have : N.carrier x := by rw [hNtop]; trivial
      exact this

/-- In any solvable group `G`, `E(G) = 1`, `F*(G) = F(G)`, and `F*_k(G) = F_k(G)`. -/
theorem layer_eq_bot_of_solvable {G : Type} (g : FinGroup G) (hsol : IsSolvable g) :
    layer g = Subgroup.bot g := by
  apply Subgroup.le_antisymm _ (fun x hx => by change x = g.one at hx; subst hx; exact (layer g).one_mem)
  apply subgroupGen_le
  rintro x ⟨Q, ⟨_, hqs⟩, _⟩
  exact False.elim (not_isQuasisimple_of_solvable Q.toFinGroup (isSolvable_subgroup Q hsol) hqs)

theorem genFittingSubgroup_eq_fittingSubgroup_of_solvable {G : Type} (g : FinGroup G)
    (hsol : IsSolvable g) : genFittingSubgroup g = fittingSubgroup g := by
  have hE := layer_eq_bot_of_solvable g hsol
  ext x; constructor
  · rintro ⟨m, n, hm, hn, rfl⟩
    rw [hE] at hn; change n = g.one at hn; subst hn; rw [g.mul_one]; exact hm
  · exact fittingSubgroup_le_genFittingSubgroup g x

theorem genFittingSeries_eq_fittingSeries_of_solvable {G : Type} (g : FinGroup G)
    (hsol : IsSolvable g) : ∀ k, genFittingSeries g k = fittingSeries g k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hq_sol : IsSolvable (quotFinGroup (fittingSeries g k) (fittingSeries_normal g k)) := by
      rcases hsol with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      apply Subgroup.le_antisymm (fun _ _ => trivial)
      intro q _
      rcases mkQHom_surj (fittingSeries g k) (fittingSeries_normal g k) q with ⟨x, rfl⟩
      apply fittingSeries_map_le_of_surj (mkQHom (fittingSeries g k) (fittingSeries_normal g k))
        (mkQHom_surj _ _) d
      exact ⟨x, hd ▸ trivial, rfl⟩
    have hstep : ∀ (A B : Subgroup g) (hA : A.IsNormal) (hB : B.IsNormal), A = B →
        IsSolvable (quotFinGroup B hB) →
        (mkQHom A hA).comap (genFittingSubgroup (quotFinGroup A hA)) =
        (mkQHom B hB).comap (fittingSubgroup (quotFinGroup B hB)) := by
      intro A B hA hB hAB hBsol
      subst hAB
      rw [genFittingSubgroup_eq_fittingSubgroup_of_solvable _ hBsol]
    exact hstep (genFittingSeries g k) (fittingSeries g k)
      (genFittingSeries_normal g k) (fittingSeries_normal g k) ih hq_sol

/-- **Theorem 4a (Constrained `h*(G) = 3` with Solvable Quotient `G / F(G)`):**
    If `G` is constrained (`F*(G) = F(G)`), `h*(G) = 3`, and `G / F(G)` is solvable,
    then `G` itself is solvable with `h(G) = 3` (taking `K = G`). -/
theorem kourovka_19_82_constrained_h3_solvable_quotient {G : Type} (g : FinGroup G)
    (hh3 : HasGenFittingHeight g 3)
    (hqsol : IsSolvable (quotFinGroup (fittingSubgroup g) (fittingSubgroup_normal g))) :
    ∃ K : Subgroup g, HasFittingHeight K.toFinGroup 3 := by
  have hgsol : IsSolvable g :=
    solvable_of_nilpotent_normal_quotient (fittingSubgroup_normal g) (fittingSubgroup_nilpotent g) hqsol
  have hfg : HasFittingHeight g 3 := by
    constructor
    · rw [← genFittingSeries_eq_fittingSeries_of_solvable g hgsol 3]; exact hh3.1
    · intro k hk; rw [← genFittingSeries_eq_fittingSeries_of_solvable g hgsol k]; exact hh3.2 k hk
  refine ⟨Subgroup.top g, ?_⟩
  let e : FinIso g (Subgroup.top g).toFinGroup :=
    FinIso.ofBijective
      { toFun := fun x => ⟨x, trivial⟩, map_mul := fun _ _ => rfl }
      (fun _ _ hab => congrArg (fun z => z.1) hab)
      (fun ⟨x, _⟩ => ⟨x, rfl⟩)
  exact hasFittingHeight_of_iso e hfg

/-- **Theorem 4b (Constrained `h*(G) = 3` via Lifted Schmidt Subgroup):**
    If `F(G) ≠ 1` and `K ≤ G` contains `F(G)` with `K / F(G)` solvable and `(K / F(G)) / π(F(K))`
    non-nilpotent (as obtained by lifting a Schmidt subgroup `R̃ ⋊ Q̃ ≤ G / C_G(O_p(G))` with `r ≠ p`),
    then `G` has a soluble subgroup of exact Fitting height `3`. -/
theorem kourovka_19_82_constrained_h3_of_lifted_schmidt {G : Type} (g : FinGroup G)
    (hFne : fittingSubgroup g ≠ Subgroup.bot g)
    (K : Subgroup g) (hFK : fittingSubgroup g ≤ K)
    (hKbar_sol : IsSolvable (quotFinGroup (K.restrictSub (fittingSubgroup g))
                              (K.restrictSub_normal (fittingSubgroup_normal g))))
    (hKbar_nonnil : ¬ IsNilpotent (quotFinGroup
        ((mkQHom (K.restrictSub (fittingSubgroup g))
            (K.restrictSub_normal (fittingSubgroup_normal g))).map (fittingSubgroup K.toFinGroup))
        ((mkQHom (K.restrictSub (fittingSubgroup g))
            (K.restrictSub_normal (fittingSubgroup_normal g))).map_normal_of_surj
          (mkQHom_surj _ _) (fittingSubgroup_normal K.toFinGroup)))) :
    ∃ L : Subgroup g, HasFittingHeight L.toFinGroup 3 := by
  have hFK_nil : (K.restrictSub (fittingSubgroup g)).IsNilpotent :=
    isNilpotent_of_inj
      { toFun := fun x => ⟨x.1.1, x.2⟩, map_mul := fun _ _ => rfl }
      (fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hab)))
      (fittingSubgroup_nilpotent g)
  have hKsol : IsSolvable K.toFinGroup :=
    solvable_of_nilpotent_normal_quotient
      (K.restrictSub_normal (fittingSubgroup_normal g)) hFK_nil hKbar_sol
  have hFK_le : K.restrictSub (fittingSubgroup g) ≤ fittingSubgroup K.toFinGroup :=
    le_fittingSubgroup (K.restrictSub_normal (fittingSubgroup_normal g)) hFK_nil
  have hFK_ne : fittingSubgroup K.toFinGroup ≠ Subgroup.bot K.toFinGroup := by
    intro hbot; apply hFne
    ext x; constructor
    · intro hxF
      have h1 : (fittingSubgroup K.toFinGroup).carrier ⟨x, hFK x hxF⟩ := hFK_le ⟨x, hFK x hxF⟩ hxF
      rw [hbot] at h1; exact congrArg Subtype.val h1
    · intro hx1; change x = g.one at hx1; subst hx1; exact (fittingSubgroup g).one_mem
  have e := thirdIso (K.restrictSub_normal (fittingSubgroup_normal g))
    (fittingSubgroup_normal K.toFinGroup) hFK_le
  have hKq_nnil : ¬ IsNilpotent (quotFinGroup (fittingSubgroup K.toFinGroup) (fittingSubgroup_normal K.toFinGroup)) :=
    fun hnil => hKbar_nonnil (isNilpotent_of_iso e.symm hnil)
  rcases fittingHeight_ge_three_of_nonnilpotent_quot_fitting K.toFinGroup hKsol hFK_ne hKq_nnil with ⟨k, hk3, hk⟩
  exact (kourovka_19_82_truncation_equiv g 3).mpr ⟨K, k, hk3, hk⟩

/-- Definition of a minimal-order counterexample to Kourovka Notebook Problem 19.82. -/
def IsMinimalCounterexample {G : Type} (g : FinGroup G) : Prop :=
  ¬ Kourovka19_82_Holds g ∧
  ∀ {H : Type} (h : FinGroup H), h.order < g.order → Kourovka19_82_Holds h

/-- **Theorem 5a (Minimal Counterexample Height Bound):**
    Any minimal-order counterexample `G` to Kourovka 19.82 has `h*(G) ≥ 3`. -/
theorem kourovka_19_82_minimal_counterexample_h_ge_3 {G : Type} (g : FinGroup G)
    (_hmin : IsMinimalCounterexample g) {m : Nat} (hm : HasGenFittingHeight g m)
    (hno : ¬ ∃ K : Subgroup g, HasFittingHeight K.toFinGroup m) : 3 ≤ m := by
  by_cases hle : m ≤ 2
  · exact False.elim (hno (kourovka_19_82_height_le_two g hle hm))
  · omega

/-- **Theorem 5b (Minimal Counterexample Solvable Quotient Drop):**
    In a minimal-order counterexample `G` with witness-free `h*(G) = m`, no nontrivial
    solvable normal subgroup `N ◁ G` can satisfy `h*(G / N) ≥ m`. -/
theorem kourovka_19_82_minimal_counterexample_soluble_quotient {G : Type} (g : FinGroup G)
    (hmin : IsMinimalCounterexample g) {m : Nat}
    (hno : ¬ ∃ K : Subgroup g, HasFittingHeight K.toFinGroup m)
    {N : Subgroup g} (hN : N.IsNormal) (hNne : N ≠ Subgroup.bot g) (hNsol : IsSolvable N.toFinGroup)
    {k : Nat} (hkm : m ≤ k) :
    ¬ HasGenFittingHeight (quotFinGroup N hN) k := by
  intro hqk
  have hNcard : 2 ≤ N.card := by
    have hlt := Subgroup.card_lt_of_lt (H := Subgroup.bot g) (K := N)
      (fun x hx => by change x = g.one at hx; subst hx; exact N.one_mem) (Ne.symm hNne)
    have hpos := Subgroup.card_pos (Subgroup.bot g)
    omega
  have hqord : (quotFinGroup N hN).order < g.order := by
    have hmul := quot_order_mul_card N hN
    have hqpos := (quotFinGroup N hN).order_pos
    have h1 : (quotFinGroup N hN).order * 2 ≤ (quotFinGroup N hN).order * N.card :=
      Nat.mul_le_mul_left _ hNcard
    omega
  rcases hmin.2 (quotFinGroup N hN) hqord k hqk with ⟨Kbar, hKbar⟩
  let K := (mkQHom N hN).comap Kbar
  have hNK : N ≤ K := fun x hx => by
    show Kbar.carrier (mkQ N x)
    have h1 : mkQ N x = mkQ N g.one := by
      rw [mkQ_eq_iff]; change N.carrier (g.mul (g.inv x) g.one)
      rw [g.mul_one]; exact N.inv_mem hx
    rw [h1]; exact Kbar.one_mem
  -- `K / N ≅ Kbar` is solvable, and `N` is solvable, so `K` is solvable!
  let πK : FinHom K.toFinGroup Kbar.toFinGroup :=
    { toFun := fun x => ⟨mkQ N x.1, x.2⟩
      map_mul := fun _ _ => rfl }
  have hπK_surj : ∀ y : {q // Kbar.carrier q}, ∃ x : {u // K.carrier u}, πK.toFun x = y := by
    intro ⟨q, hq⟩
    rcases mkQHom_surj N hN q with ⟨x, hx⟩
    have hxK : K.carrier x := by show Kbar.carrier ((mkQHom N hN).toFun x); rw [hx]; exact hq
    exact ⟨⟨x, hxK⟩, Subtype.ext hx⟩
  have hker_πK : K.restrictSub N ≤ πK.ker := by
    intro ⟨x, _⟩ hxN
    apply Subtype.ext
    show mkQ N x = mkQ N g.one
    rw [mkQ_eq_iff]; change N.carrier (g.mul (g.inv x) g.one)
    rw [g.mul_one]; exact N.inv_mem hxN
  let qπK := quotLiftHom πK (K.restrictSub N) (K.restrictSub_normal hN) hker_πK
  have eK : FinIso (quotFinGroup (K.restrictSub N) (K.restrictSub_normal hN)) Kbar.toFinGroup :=
    FinIso.ofBijective qπK
      (fun a b hab => by
        refine Quotient.ind (motive := fun u => qπK.toFun u = qπK.toFun b → u = b) (fun ⟨x, hx⟩ => ?_) a hab
        refine Quotient.ind (motive := fun v => qπK.toFun (mkQ _ ⟨x, hx⟩) = qπK.toFun v → mkQ _ ⟨x, hx⟩ = v) (fun ⟨y, hy⟩ => ?_) b
        intro hxy
        apply Quotient.sound
        exact (mkQ_eq_iff x y).mp (congrArg (fun z => z.1) hxy))
      (fun y => by rcases hπK_surj y with ⟨x, rfl⟩; exact ⟨mkQ _ x, rfl⟩)
  have hKN_sol : IsSolvable (quotFinGroup (K.restrictSub N) (K.restrictSub_normal hN)) :=
    ⟨k, (hasFittingHeight_of_iso eK.symm hKbar).1⟩
  have hN_res_sol : IsSolvable (K.restrictSub N).toFinGroup := by
    let eN : FinIso N.toFinGroup (K.restrictSub N).toFinGroup :=
      FinIso.ofBijective
        { toFun := fun x => ⟨⟨x.1, hNK x.1 x.2⟩, x.2⟩, map_mul := fun _ _ => rfl }
        (fun _ _ hab => Subtype.ext (congrArg (fun z => z.1.1) hab))
        (fun ⟨⟨x, _⟩, hxN⟩ => ⟨⟨x, hxN⟩, rfl⟩)
    rcases exists_hasFittingHeight_of_solvable hNsol with ⟨d, hd⟩
    exact ⟨d, (hasFittingHeight_of_iso eN hd).1⟩
  rcases hN_res_sol with ⟨d, hd⟩
  have hKsol : IsSolvable K.toFinGroup :=
    solvable_of_solvable_normal_quotient d (K.restrictSub_normal hN) hd hKN_sol
  rcases exists_hasFittingHeight_of_solvable hKsol with ⟨r, hr⟩
  have hkr : k ≤ r := fittingHeight_le_of_surj πK hπK_surj hr hKbar
  exact hno ((kourovka_19_82_truncation_equiv g m).mpr ⟨K, r, Nat.le_trans hkm hkr, hr⟩)

/-- **Theorem 5c (Minimal Counterexample Has Trivial Center):**
    If `G` is a minimal-order counterexample with witness-free `h*(G) = m` and
    `Z(G) ≠ 1 → h*(G / Z(G)) = m` (which follows from `F*(G/Z(G)) = F*(G)/Z(G)` for `m ≥ 2`),
    then `Z(G) = 1`. -/
theorem kourovka_19_82_minimal_counterexample_center_trivial {G : Type} (g : FinGroup G)
    (hmin : IsMinimalCounterexample g) {m : Nat}
    (hno : ¬ ∃ K : Subgroup g, HasFittingHeight K.toFinGroup m)
    (hZ_pres : center g ≠ Subgroup.bot g →
      HasGenFittingHeight (quotFinGroup (center g) (center_normal g)) m) :
    center g = Subgroup.bot g := by
  apply Classical.byContradiction
  intro hZne
  have hZsol : IsSolvable (center g).toFinGroup :=
    ⟨1, by rw [fittingSeries_one]; exact (fittingSubgroup_eq_top_iff _).mpr (center_nilpotent g)⟩
  exact kourovka_19_82_minimal_counterexample_soluble_quotient g hmin hno
    (center_normal g) hZne hZsol (Nat.le_refl m) (hZ_pres hZne)

/-- **Theorem 5d (Minimal Counterexample Is Directly Indecomposable):**
    A minimal-order counterexample `G` with witness-free `h*(G) = m` cannot decompose as a
    nontrivial direct product `A × B` whose factors satisfy `h*(A) = m ∨ h*(B) = m`. -/
theorem kourovka_19_82_minimal_counterexample_indecomposable {G A B : Type}
    (g : FinGroup G) (ga : FinGroup A) (gb : FinGroup B)
    (hmin : IsMinimalCounterexample g) {m : Nat}
    (hno : ¬ ∃ K : Subgroup g, HasFittingHeight K.toFinGroup m)
    (e : FinIso g (prodFinGroup ga gb))
    (ha_lt : ga.order < g.order) (hb_lt : gb.order < g.order)
    (hmax : HasGenFittingHeight ga m ∨ HasGenFittingHeight gb m) : False := by
  cases hmax with
  | inl ham =>
    rcases hmin.2 ga ha_lt m ham with ⟨KA, hKA⟩
    -- Embed `KA` into `A × B` via `a ↦ (a, 1)`, then pull back via `e.invHom`:
    let embA : FinHom ga (prodFinGroup ga gb) :=
      { toFun := fun a => (a, gb.one)
        map_mul := fun a1 a2 => Prod.ext rfl (gb.one_mul gb.one).symm }
    let K : Subgroup g := (e.invHom.comp embA).map KA
    let eK : FinIso KA.toFinGroup K.toFinGroup :=
      FinIso.ofBijective
        { toFun := fun x => ⟨e.invHom.toFun (x.1, gb.one), ⟨x.1, x.2, rfl⟩⟩
          map_mul := fun x y => Subtype.ext (by
            have := (e.invHom.comp embA).map_mul x.1 y.1; exact this) }
        (fun x y hxy => by
          have h1 : e.invHom.toFun (x.1, gb.one) = e.invHom.toFun (y.1, gb.one) :=
            congrArg (fun z => z.1) hxy
          have h2 := congrArg e.toHom.toFun h1
          rw [e.right_inv, e.right_inv] at h2
          exact Subtype.ext (congrArg Prod.fst h2))
        (fun ⟨_, ⟨a, ha, rfl⟩⟩ => ⟨⟨a, ha⟩, rfl⟩)
    exact hno ⟨K, hasFittingHeight_of_iso eK hKA⟩
  | inr hbm =>
    rcases hmin.2 gb hb_lt m hbm with ⟨KB, hKB⟩
    let embB : FinHom gb (prodFinGroup ga gb) :=
      { toFun := fun b => (ga.one, b)
        map_mul := fun b1 b2 => Prod.ext (ga.one_mul ga.one).symm rfl }
    let K : Subgroup g := (e.invHom.comp embB).map KB
    let eK : FinIso KB.toFinGroup K.toFinGroup :=
      FinIso.ofBijective
        { toFun := fun x => ⟨e.invHom.toFun (ga.one, x.1), ⟨x.1, x.2, rfl⟩⟩
          map_mul := fun x y => Subtype.ext (by
            have := (e.invHom.comp embB).map_mul x.1 y.1; exact this) }
        (fun x y hxy => by
          have h1 : e.invHom.toFun (ga.one, x.1) = e.invHom.toFun (ga.one, y.1) :=
            congrArg (fun z => z.1) hxy
          have h2 := congrArg e.toHom.toFun h1
          rw [e.right_inv, e.right_inv] at h2
          exact Subtype.ext (congrArg Prod.snd h2))
        (fun ⟨_, ⟨b, hb, rfl⟩⟩ => ⟨⟨b, hb⟩, rfl⟩)
    exact hno ⟨K, hasFittingHeight_of_iso eK hKB⟩

/-- **Coprime Commutation in Nilpotent Groups (Zero-Sylow):**
    In any finite nilpotent group `H`, if `R ◁ H` has exponent dividing `m`, `b^n = 1`,
    and `m, n` satisfy Bézout coprimality (`∃ u v, u*m = v*n + 1 ∨ v*n = u*m + 1`),
    then `b` centralizes every element of `R`. -/
theorem coprime_commute_in_nilpotent {H : Type} (h : FinGroup H) (hnil : IsNilpotent h)
    {R : Subgroup h} (hR : R.IsNormal) {m n : Nat}
    (hexpR : ∀ r, R.carrier r → h.pow r m = h.one)
    {b : H} (hbn : h.pow b n = h.one)
    (hcop : ∃ u v : Nat, u * m = v * n + 1 ∨ v * n = u * m + 1) :
    ∀ r, R.carrier r → h.mul r b = h.mul b r := by
  have hpow_mul : ∀ (x : H) (a c : Nat), h.pow x (a * c) = h.pow (h.pow x c) a := by
    intro x a c
    induction a with
    | zero => simp [FinGroup.pow]
    | succ a ih =>
      rw [Nat.succ_mul, h.pow_add, ih, FinGroup.pow_succ]
  have hpow_one_base : ∀ (c : Nat), h.pow h.one c = h.one := by
    intro c; induction c with
    | zero => rfl
    | succ c ih => rw [FinGroup.pow_succ, ih, h.one_mul]
  have heq_one_of_coprime : ∀ x : H, h.pow x m = h.one → h.pow x n = h.one → x = h.one := by
    intro x hxm hxn
    rcases hcop with ⟨u, v, huv | hvu⟩
    · have h1 : h.pow x (u * m) = h.one := by rw [hpow_mul, hxm, hpow_one_base]
      rw [huv, FinGroup.pow_succ, hpow_mul, hxn, hpow_one_base, h.one_mul] at h1
      exact h1
    · have h1 : h.pow x (v * n) = h.one := by rw [hpow_mul, hxn, hpow_one_base]
      rw [hvu, FinGroup.pow_succ, hpow_mul, hxm, hpow_one_base, h.one_mul] at h1
      exact h1
  have hcomm_pow : ∀ (a : H), h.mul (h.comm a b) b = h.mul b (h.comm a b) →
      ∀ t, h.comm a (h.pow b t) = h.pow (h.comm a b) t := by
    intro a hcb t
    induction t with
    | zero => exact h.comm_one_right a
    | succ t ih =>
      rw [FinGroup.pow_succ, h.comm_mul_right, ih]
      have hconj : h.conj (h.inv b) (h.pow (h.comm a b) t) = h.pow (h.comm a b) t := by
        have hcb_pow : ∀ s, h.mul (h.pow (h.comm a b) s) b = h.mul b (h.pow (h.comm a b) s) := by
          intro s; induction s with
          | zero => rw [FinGroup.pow_zero, h.one_mul, h.mul_one]
          | succ s ihs => rw [FinGroup.pow_succ, h.mul_assoc, hcb, ← h.mul_assoc, ihs, h.mul_assoc]
        unfold FinGroup.conj
        rw [h.inv_inv, h.mul_assoc, hcb_pow t, ← h.mul_assoc, h.inv_mul, h.one_mul]
      rw [hconj, FinGroup.pow_succ]
      -- `comm a b * (comm a b)^t = (comm a b)^t * comm a b`:
      have hself : ∀ s, h.mul (h.comm a b) (h.pow (h.comm a b) s) = h.mul (h.pow (h.comm a b) s) (h.comm a b) := by
        intro s; induction s with
        | zero => rw [FinGroup.pow_zero, h.mul_one, h.one_mul]
        | succ s ihs => rw [FinGroup.pow_succ, ← h.mul_assoc, ihs, h.mul_assoc]
      exact hself t
  have hind : ∀ k r, R.carrier r → inUpperCentral h k r → h.mul r b = h.mul b r := by
    intro k
    induction k with
    | zero =>
      intro r _ hr0; change r = h.one at hr0; subst hr0; rw [h.one_mul, h.mul_one]
    | succ k ih =>
      intro r hr hrk
      have hrb_R : R.carrier (h.comm r b) := Subgroup.comm_mem_of_normal_left hR hr b
      have hrb_comm : h.mul (h.comm r b) b = h.mul b (h.comm r b) := ih _ hrb_R (hrk b)
      have hpow_n : h.pow (h.comm r b) n = h.one := by
        rw [← hcomm_pow r hrb_comm n, hbn, h.comm_one_right]
      have hpow_m : h.pow (h.comm r b) m = h.one := hexpR _ hrb_R
      exact (h.comm_eq_one_iff r b).mp (heq_one_of_coprime _ hpow_m hpow_n)
  rcases hnil with ⟨c, hc⟩
  intro r hr
  exact hind c r hr (hc r)

/-- **Theorem 6 (NEW Semisimple Non-Trivial Component-Permutation Theorem, Zero-CFSG):**
    Let `K ≤ G` be a soluble subgroup with a nilpotent normal subgroup `R ◁ K` of exponent
    dividing `m` (in the application, `R ∈ Syl_s(E(G))` and `K = R L` for a minimal supplement
    `L` to `N_{E(G)}(R)` in `N_G(R)`), and let `φ : K → Q` be a surjective homomorphism onto
    a finite group `Q` (in the application, `Q = P ⋊ Q_0` is a Schmidt subgroup of `G / E(G)`).
    If there exists `p ∈ K` such that:
      (1) `p^n = 1` with `gcd(m, n) = 1` (Bézout coprimality),
      (2) `p` does not centralize `R` (e.g. `P` permutes components of `E(G)` non-trivially), and
      (3) for every normal subgroup `N ◁ K` with `p ∉ N`, the quotient `Q / φ(N)` is non-nilpotent,
    then `K` has Fitting height `≥ 3`, and by Theorem 1, `G` has a soluble subgroup of exact
    Fitting height `3`. -/
theorem kourovka_19_82_semisimple_component_perm {G Q : Type} (g : FinGroup G) (gq : FinGroup Q)
    (K : Subgroup g) (hKsol : IsSolvable K.toFinGroup)
    (R : Subgroup K.toFinGroup) (hRnorm : R.IsNormal) (hRnil : R.IsNilpotent)
    {m n : Nat} (hexpR : ∀ r, R.carrier r → K.toFinGroup.pow r m = K.toFinGroup.one)
    (φ : FinHom K.toFinGroup gq) (hφ_surj : ∀ y, ∃ x, φ.toFun x = y)
    (p : {x : G // K.carrier x}) (hpn : K.toFinGroup.pow p n = K.toFinGroup.one)
    (hcop : ∃ u v : Nat, u * m = v * n + 1 ∨ v * n = u * m + 1)
    (hnoncomm : ∃ r, R.carrier r ∧ K.toFinGroup.mul r p ≠ K.toFinGroup.mul p r)
    (hschmidt_quot : ∀ N : Subgroup K.toFinGroup, (hN : N.IsNormal) → ¬ N.carrier p →
      ¬ IsNilpotent (quotFinGroup (φ.map N) (φ.map_normal_of_surj hφ_surj hN))) :
    ∃ L : Subgroup g, HasFittingHeight L.toFinGroup 3 := by
  let FK := fittingSubgroup K.toFinGroup
  have hFK_norm := fittingSubgroup_normal K.toFinGroup
  have hFK_nil := fittingSubgroup_nilpotent K.toFinGroup
  have hR_le_FK : R ≤ FK := le_fittingSubgroup hRnorm hRnil
  -- Step 1: `R ≠ 1`, so `F(K) ≠ 1`.
  have hFK_ne : FK ≠ Subgroup.bot K.toFinGroup := by
    intro hbot
    rcases hnoncomm with ⟨r, hr, hne⟩
    have hr1 : r = K.toFinGroup.one := by
      have : (Subgroup.bot K.toFinGroup).carrier r := by rw [← hbot]; exact hR_le_FK r hr
      exact this
    subst hr1
    exact hne (by rw [K.toFinGroup.one_mul, K.toFinGroup.mul_one])
  -- Step 2: `p ∉ F(K)` by `coprime_commute_in_nilpotent`!
  have hp_not_FK : ¬ FK.carrier p := by
    intro hpFK
    let RFK : Subgroup FK.toFinGroup := FK.restrictSub R
    have hRFK_norm : RFK.IsNormal := FK.restrictSub_normal hRnorm
    have hpow_sub : ∀ (x : {u // FK.carrier u}) (t : Nat),
        (FK.toFinGroup.pow x t).1 = K.toFinGroup.pow x.1 t := by
      intro x t
      induction t with
      | zero => rfl
      | succ t ih =>
        show K.toFinGroup.mul (FK.toFinGroup.pow x t).1 x.1 = K.toFinGroup.mul (K.toFinGroup.pow x.1 t) x.1
        rw [ih]
    have hexp_RFK : ∀ r : {u // FK.carrier u}, RFK.carrier r → FK.toFinGroup.pow r m = FK.toFinGroup.one := by
      intro r hr
      apply Subtype.ext
      rw [hpow_sub]; exact hexpR r.1 hr
    have hpn_FK : FK.toFinGroup.pow ⟨p, hpFK⟩ n = FK.toFinGroup.one := by
      apply Subtype.ext; rw [hpow_sub]; exact hpn
    have hcomm := coprime_commute_in_nilpotent FK.toFinGroup hFK_nil hRFK_norm hexp_RFK hpn_FK hcop
    rcases hnoncomm with ⟨r, hr, hne⟩
    have h1 := hcomm ⟨r, hR_le_FK r hr⟩ hr
    exact hne (congrArg Subtype.val h1)
  -- Step 3: `K / F(K)` surjects onto `Q / φ(F(K))`, which is non-nilpotent, so `K / F(K)` is non-nilpotent!
  have hKq_nnil : ¬ IsNilpotent (quotFinGroup FK hFK_norm) := by
    intro hqnil
    let Nbar := φ.map FK
    have hNbar_norm := φ.map_normal_of_surj hφ_surj hFK_norm
    let ψ : FinHom (quotFinGroup FK hFK_norm) (quotFinGroup Nbar hNbar_norm) :=
      quotLiftHom ((mkQHom Nbar hNbar_norm).comp φ) FK hFK_norm (fun x hx => by
        show mkQ Nbar (φ.toFun x) = mkQ Nbar gq.one
        rw [mkQ_eq_iff]; change Nbar.carrier (gq.mul (gq.inv (φ.toFun x)) gq.one)
        rw [gq.mul_one]; exact Nbar.inv_mem ⟨x, hx, rfl⟩)
    have hψ_surj : ∀ y, ∃ x, ψ.toFun x = y := by
      intro y
      rcases mkQHom_surj Nbar hNbar_norm y with ⟨q, rfl⟩
      rcases hφ_surj q with ⟨x, rfl⟩
      exact ⟨mkQ FK x, rfl⟩
    exact hschmidt_quot FK hFK_norm hp_not_FK (isNilpotent_of_surj ψ hψ_surj hqnil)
  -- Step 4: `h(K) ≥ 3`, hence by Theorem 1, `G` has a soluble subgroup of exact Fitting height `3`!
  rcases fittingHeight_ge_three_of_nonnilpotent_quot_fitting K.toFinGroup hKsol hFK_ne hKq_nnil with ⟨k, hk3, hk⟩
  exact (kourovka_19_82_truncation_equiv g 3).mpr ⟨K, k, hk3, hk⟩

end Kourovka19_82

/-! ## Axiom Verification Receipt -/
#print axioms Kourovka19_82.fitting_mulNormal
#print axioms Kourovka19_82.kourovka_19_82_truncation_equiv
#print axioms Kourovka19_82.kourovka_19_82_constrained_lifting
#print axioms Kourovka19_82.isNilpotent_of_central_quotient
#print axioms Kourovka19_82.non_nilpotent_has_solvable_height_two
#print axioms Kourovka19_82.kourovka_19_82_height_le_two
#print axioms Kourovka19_82.kourovka_19_82_constrained_h3_solvable_quotient
#print axioms Kourovka19_82.kourovka_19_82_constrained_h3_of_lifted_schmidt
#print axioms Kourovka19_82.kourovka_19_82_minimal_counterexample_h_ge_3
#print axioms Kourovka19_82.kourovka_19_82_minimal_counterexample_soluble_quotient
#print axioms Kourovka19_82.kourovka_19_82_minimal_counterexample_center_trivial
#print axioms Kourovka19_82.kourovka_19_82_minimal_counterexample_indecomposable
#print axioms Kourovka19_82.coprime_commute_in_nilpotent
#print axioms Kourovka19_82.kourovka_19_82_semisimple_component_perm

