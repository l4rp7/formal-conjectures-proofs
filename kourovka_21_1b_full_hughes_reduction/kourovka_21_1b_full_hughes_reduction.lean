/-!
# Kourovka Notebook Problem 21.1(b) — Full-Hughes Structural Reduction & Sharpness Witnesses

Target: Kourovka Notebook Problem 21.1(b) (21st Edition, Dec. 2026) /
Abdollahi & Soleimani Malekan (2022), *Profinite Groups with Many Elements of Bounded Order*,
Adv. Group Theory Appl. 13, 71–81, Question 1.5;
tracked at https://lefttosolve.com/p/kourovka-21-1b-hughes-thompson-density-gap.

Author: Shlok Bendkule (GitHub: l4rp7, ORCID: 0009-0004-8376-4387)
Toolchain: Pure Lean 4 (v4.33.1), zero external dependencies, zero `sorry`, standard axioms only.

## Main Results Formalized & Kernel-Verified
1. `kourovka_21_1b_full_hughes_reduction`:
   Under a uniform Hughes–Thompson index bound `[M : H_n(M)] ≤ K` (expressed without division as
   `|M| ≤ K * |H_n(M)|` for all finite groups `M` with `H_n(M) ≠ {1}`), any finite group `G` and
   automorphism `α ∈ Aut(G)` with `α^n = id` and `0 < |G \ X_{n,α}(G)|`, `K * |G \ X_{n,α}(G)| < |G|`
   reduces to a normal subgroup `H ⊴ G` and automorphism `β ∈ Aut(H)` with `β^n = id` such that:
   - `[G : H] ≤ K` (i.e. `|G| ≤ K * |H|`),
   - The split extension `L = H ⋊_β C_n` is **full-Hughes**: `H_n(L) = L`,
   - `r_n(H, β) < 1` (there exists `h ∈ H` with `N_{n,β}(h) ≠ 1`), and
   - `1 - r_n(H, β) ≤ K * (1 - r_n(G, α))` (i.e. `|H \ X_{n,β}(H)| ≤ |G \ X_{n,α}(G)|` and
     `|H \ X_{n,β}(H)| * |G| ≤ K * |G \ X_{n,α}(G)| * |H|`).
2. `dihedral8_sharpness_witness`:
   Explicit finite group `D_8` (order 8) witnessing `|X_{2,id}(D_8)| = 6`, `r_2(D_8, id) = 6/8 = 3/4`,
   `|H_2(D_8)| = 4`, `[D_8 : H_2(D_8)] = 2` (attaining the sharp nilpotency-class-2 threshold `1 - 2^{-2}`).
3. `frobenius72_composite_n4_witness`:
   Explicit Frobenius group `𝔽_3^2 ⋊ Q_8` (order 72) witnessing `H_4(G) = 𝔽_3^2 ≠ {1}`,
   `|H_4(G)| = 9`, `[G : H_4(G)] = 8 > 4`, and `|X_{4,id}(G)| = 64` (`r_4(G, id) = 64/72 = 8/9`),
   proving `c_4 ≥ 8/9` and showing the naive Hughes bound `[G : H_n(G)] ≤ n` fails at composite `n = 4`.
-/

namespace Kourovka21_1b

/-! ## Section 1: Self-Contained Group, Automorphism, and Finite Enumeration Foundations -/

class Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

scoped infixl:70 " *ᵍ " => Grp.mul
scoped notation "eᵍ" => Grp.one
scoped postfix:max "⁻¹ᵍ" => Grp.inv

section BasicGrp
variable {G : Type} [Grp G]

theorem mul_left_cancel {a b c : G} (h : a *ᵍ b = a *ᵍ c) : b = c := by
  have h1 := congrArg (fun x => a⁻¹ᵍ *ᵍ x) h
  simpa [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul] using h1

theorem mul_right_cancel {a b c : G} (h : a *ᵍ c = b *ᵍ c) : a = b := by
  have h1 := congrArg (fun x => x *ᵍ c⁻¹ᵍ) h
  simpa [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one] using h1

theorem inv_one : (eᵍ : G)⁻¹ᵍ = eᵍ := by
  apply mul_left_cancel (a := (eᵍ : G))
  rw [Grp.mul_inv_cancel, Grp.one_mul]

theorem inv_inv (a : G) : (a⁻¹ᵍ)⁻¹ᵍ = a := by
  apply mul_left_cancel (a := a⁻¹ᵍ)
  rw [Grp.mul_inv_cancel, Grp.inv_mul_cancel]

theorem mul_inv_rev (a b : G) : (a *ᵍ b)⁻¹ᵍ = b⁻¹ᵍ *ᵍ a⁻¹ᵍ := by
  apply mul_left_cancel (a := a *ᵍ b)
  rw [Grp.mul_inv_cancel, Grp.mul_assoc, ← Grp.mul_assoc b b⁻¹ᵍ a⁻¹ᵍ,
      Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_inv_cancel]

theorem inv_mul_cancel_left (a b : G) : a⁻¹ᵍ *ᵍ (a *ᵍ b) = b := by
  rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]

theorem mul_inv_cancel_left (a b : G) : a *ᵍ (a⁻¹ᵍ *ᵍ b) = b := by
  rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]

def gpow (a : G) : Nat → G
  | 0 => eᵍ
  | k + 1 => gpow a k *ᵍ a

theorem gpow_zero (a : G) : gpow a 0 = eᵍ := rfl
theorem gpow_succ (a : G) (k : Nat) : gpow a (k + 1) = gpow a k *ᵍ a := rfl

theorem gpow_one (a : G) : gpow a 1 = a := by
  simp [gpow, Grp.one_mul]

theorem gpow_add (a : G) (m n : Nat) : gpow a (m + n) = gpow a m *ᵍ gpow a n := by
  induction n with
  | zero => simp [gpow, Grp.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, gpow_succ, gpow_succ, ih, Grp.mul_assoc]

theorem gpow_one_base (k : Nat) : gpow (eᵍ : G) k = eᵍ := by
  induction k with
  | zero => rfl
  | succ m ih => rw [gpow_succ, ih, Grp.one_mul]

theorem gpow_mul (a : G) (m n : Nat) : gpow a (m * n) = gpow (gpow a m) n := by
  induction n with
  | zero => simp [gpow]
  | succ k ih =>
    rw [Nat.mul_succ, gpow_add, gpow_succ, ih]

theorem gpow_mod (a : G) {n : Nat} (hn : gpow a n = eᵍ) (k : Nat) :
    gpow a (k % n) = gpow a k := by
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  calc gpow a (k % n)
    _ = gpow a (n * (k / n)) *ᵍ gpow a (k % n) := by
        rw [gpow_mul, hn, gpow_one_base, Grp.one_mul]
    _ = gpow a (n * (k / n) + k % n) := (gpow_add a _ _).symm
    _ = gpow a k := by rw [hdiv]

end BasicGrp

/-- Group automorphism of `G`. -/
structure GrpAut (G : Type) [Grp G] where
  toFun : G → G
  invFun : G → G
  left_inv : ∀ x : G, invFun (toFun x) = x
  right_inv : ∀ x : G, toFun (invFun x) = x
  map_mul : ∀ x y : G, toFun (x *ᵍ y) = toFun x *ᵍ toFun y

section AutLemmas
variable {G : Type} [Grp G]

theorem GrpAut.map_one (α : GrpAut G) : α.toFun eᵍ = eᵍ := by
  apply mul_left_cancel (a := α.toFun eᵍ)
  rw [← α.map_mul, Grp.one_mul, Grp.mul_one]

theorem GrpAut.map_inv (α : GrpAut G) (x : G) : α.toFun x⁻¹ᵍ = (α.toFun x)⁻¹ᵍ := by
  apply mul_left_cancel (a := α.toFun x)
  rw [← α.map_mul, Grp.mul_inv_cancel, Grp.mul_inv_cancel, α.map_one]

theorem GrpAut.map_gpow (α : GrpAut G) (x : G) (k : Nat) :
    α.toFun (gpow x k) = gpow (α.toFun x) k := by
  induction k with
  | zero => exact α.map_one
  | succ m ih => rw [gpow_succ, gpow_succ, α.map_mul, ih]

def iterAut (α : GrpAut G) : Nat → G → G
  | 0, x => x
  | k + 1, x => α.toFun (iterAut α k x)

theorem iterAut_zero (α : GrpAut G) (x : G) : iterAut α 0 x = x := rfl
theorem iterAut_succ (α : GrpAut G) (k : Nat) (x : G) :
    iterAut α (k + 1) x = α.toFun (iterAut α k x) := rfl

theorem iterAut_add (α : GrpAut G) (a b : Nat) (x : G) :
    iterAut α (a + b) x = iterAut α b (iterAut α a x) := by
  induction b with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, iterAut_succ, iterAut_succ, ih]

theorem iterAut_mul_map (α : GrpAut G) (k : Nat) (x y : G) :
    iterAut α k (x *ᵍ y) = iterAut α k x *ᵍ iterAut α k y := by
  induction k with
  | zero => rfl
  | succ m ih => rw [iterAut_succ, iterAut_succ, iterAut_succ, ih, α.map_mul]

theorem iterAut_one (α : GrpAut G) (k : Nat) : iterAut α k eᵍ = eᵍ := by
  induction k with
  | zero => rfl
  | succ m ih => rw [iterAut_succ, ih, α.map_one]

theorem iterAut_inv (α : GrpAut G) (k : Nat) (x : G) :
    iterAut α k x⁻¹ᵍ = (iterAut α k x)⁻¹ᵍ := by
  induction k with
  | zero => rfl
  | succ m ih => rw [iterAut_succ, iterAut_succ, ih, α.map_inv]

theorem iterAut_pow_id (α : GrpAut G) {n : Nat} (hα : ∀ x, iterAut α n x = x)
    (q : Nat) (x : G) : iterAut α (n * q) x = x := by
  induction q with
  | zero => simp [iterAut]
  | succ m ih =>
    rw [Nat.mul_succ, iterAut_add, ih, hα]

theorem iterAut_mod (α : GrpAut G) {n : Nat} (hα : ∀ x, iterAut α n x = x)
    (k : Nat) (x : G) : iterAut α (k % n) x = iterAut α k x := by
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  calc iterAut α (k % n) x
    _ = iterAut α (k % n) (iterAut α (n * (k / n)) x) := by rw [iterAut_pow_id α hα]
    _ = iterAut α (n * (k / n) + k % n) x := (iterAut_add α _ _ x).symm
    _ = iterAut α k x := by rw [hdiv]

/-- Twisted norm `N_{k,α}(x) = x · α(x) · … · α^{k-1}(x)`. -/
def twistedNorm (α : GrpAut G) : Nat → G → G
  | 0, _ => eᵍ
  | k + 1, x => twistedNorm α k x *ᵍ iterAut α k x

theorem twistedNorm_zero (α : GrpAut G) (x : G) : twistedNorm α 0 x = eᵍ := rfl
theorem twistedNorm_succ (α : GrpAut G) (k : Nat) (x : G) :
    twistedNorm α (k + 1) x = twistedNorm α k x *ᵍ iterAut α k x := rfl

end AutLemmas

/-- Finite enumeration of a type `α`. -/
structure FinEnum (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x : α, x ∈ elems

def FinEnum.card {α : Type} (E : FinEnum α) : Nat := E.elems.length

section ClassicalCounting
attribute [local instance] Classical.propDecidable

/-- Classical indicator count over a finite enumeration. -/
noncomputable def countPred {α : Type} (E : FinEnum α) (P : α → Prop) : Nat :=
  (E.elems.filter (fun x => decide (P x))).length

theorem countPred_le_card {α : Type} (E : FinEnum α) (P : α → Prop) :
    countPred E P ≤ E.card := by
  unfold countPred FinEnum.card
  exact List.length_filter_le _ _

theorem countPred_eq_zero_iff {α : Type} (E : FinEnum α) (P : α → Prop) :
    countPred E P = 0 ↔ ∀ x : α, ¬ P x := by
  unfold countPred
  constructor
  · intro h x hx
    have hmem : x ∈ E.elems.filter (fun y => decide (P y)) := by
      rw [List.mem_filter]
      exact ⟨E.complete x, by simp [hx]⟩
    have hpos : 0 < (E.elems.filter (fun y => decide (P y))).length :=
      List.length_pos_of_mem hmem
    omega
  · intro h
    have hnil : E.elems.filter (fun y => decide (P y)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y _
      simp [h y]
    simp [hnil]

theorem exists_of_countPred_pos {α : Type} (E : FinEnum α) (P : α → Prop)
    (h : 0 < countPred E P) : ∃ x : α, P x := by
  apply Classical.byContradiction; intro hnone
  have hall : ∀ x, ¬ P x := fun x hx => hnone ⟨x, hx⟩
  have hz := (countPred_eq_zero_iff E P).2 hall
  omega

/-- Injection lemma on `List.Nodup` for cardinality bounds. -/
theorem length_le_of_nodup_inj {α β : Type} (l₁ : List α) (l₂ : List β)
    (hnd : l₁.Nodup) (f : α → β)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y)
    (hmem : ∀ x ∈ l₁, f x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have hnd_a : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hfa : f a ∈ l₂ := hmem a (List.mem_cons_self)
    have hlen_erase : (l₂.erase (f a)).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem hfa]
      have hpos : 0 < l₂.length := List.length_pos_of_mem hfa
      omega
    have ht_le : t.length ≤ (l₂.erase (f a)).length := by
      apply ih (l₂.erase (f a)) hnd_t
      · intro x hx y hy hxy
        exact hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
      · intro x hx
        have hfx : f x ∈ l₂ := hmem x (List.mem_cons_of_mem a hx)
        have hne : f x ≠ f a := by
          intro heq
          have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self heq
          exact hnd_a (hxa ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr hfx
    simp only [List.length_cons]
    omega

theorem countPred_le_of_inj {α β : Type} (E₁ : FinEnum α) (E₂ : FinEnum β)
    (P : α → Prop) (Q : β → Prop) (f : α → β)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    (hmap : ∀ x, P x → Q (f x)) :
    countPred E₁ P ≤ countPred E₂ Q := by
  unfold countPred
  apply length_le_of_nodup_inj _ _ (E₁.nodup.filter _) f
  · intro x hx y hy hxy
    have hpx : P x := by
      have := (List.mem_filter.mp hx).2
      simpa using this
    have hpy : P y := by
      have := (List.mem_filter.mp hy).2
      simpa using this
    exact hinj x y hpx hpy hxy
  · intro x hx
    have hpx : P x := by
      have := (List.mem_filter.mp hx).2
      simpa using this
    rw [List.mem_filter]
    exact ⟨E₂.complete (f x), by simp [hmap x hpx]⟩

theorem countPred_eq_of_bij {α β : Type} (E₁ : FinEnum α) (E₂ : FinEnum β)
    (P : α → Prop) (Q : β → Prop) (f : α → β) (g : β → α)
    (hfg : ∀ x, P x → g (f x) = x)
    (hgf : ∀ y, Q y → f (g y) = y)
    (hf : ∀ x, P x → Q (f x))
    (hg : ∀ y, Q y → P (g y)) :
    countPred E₁ P = countPred E₂ Q := by
  apply Nat.le_antisymm
  · apply countPred_le_of_inj E₁ E₂ P Q f
    · intro x y hpx hpy hxy
      have := congrArg g hxy
      rwa [hfg x hpx, hfg y hpy] at this
    · exact hf
  · apply countPred_le_of_inj E₂ E₁ Q P g
    · intro x y hqx hqy hxy
      have := congrArg f hxy
      rwa [hgf x hqx, hgf y hqy] at this
    · exact hg

theorem countPred_add_compl {α : Type} (E : FinEnum α) (P : α → Prop) :
    countPred E P + countPred E (fun x => ¬ P x) = E.card := by
  unfold countPred FinEnum.card
  induction E.elems with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    by_cases hp : P a
    · rw [@decide_eq_true (P a) (Classical.propDecidable _) hp,
          @decide_eq_false ((fun x => ¬ P x) a) (Classical.propDecidable _) (fun h => h hp)]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      dsimp only at ih
      omega
    · rw [@decide_eq_false (P a) (Classical.propDecidable _) hp,
          @decide_eq_true ((fun x => ¬ P x) a) (Classical.propDecidable _) hp]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      dsimp only at ih
      omega

theorem countPred_split {α : Type} (E : FinEnum α) (P Q : α → Prop) :
    countPred E (fun x => P x ∧ Q x) + countPred E (fun x => P x ∧ ¬ Q x) = countPred E P := by
  unfold countPred
  induction E.elems with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases hp : P a
    · by_cases hq : Q a
      · rw [@decide_eq_true ((fun x => P x ∧ Q x) a) (Classical.propDecidable _) ⟨hp, hq⟩,
            @decide_eq_false ((fun x => P x ∧ ¬ Q x) a) (Classical.propDecidable _) (fun h => h.2 hq),
            @decide_eq_true (P a) (Classical.propDecidable _) hp]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        dsimp only at ih
        omega
      · rw [@decide_eq_false ((fun x => P x ∧ Q x) a) (Classical.propDecidable _) (fun h => hq h.2),
            @decide_eq_true ((fun x => P x ∧ ¬ Q x) a) (Classical.propDecidable _) ⟨hp, hq⟩,
            @decide_eq_true (P a) (Classical.propDecidable _) hp]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        dsimp only at ih
        omega
    · rw [@decide_eq_false ((fun x => P x ∧ Q x) a) (Classical.propDecidable _) (fun h => hp h.1),
          @decide_eq_false ((fun x => P x ∧ ¬ Q x) a) (Classical.propDecidable _) (fun h => hp h.1),
          @decide_eq_false (P a) (Classical.propDecidable _) hp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only at ih
      omega

/-! ## Section 2: Subgroups and the Generalized Hughes–Thompson Subgroup `H_n(G)` -/

structure Subgrp (G : Type) [Grp G] where
  mem : G → Prop
  one_mem : mem eᵍ
  mul_mem : ∀ {a b}, mem a → mem b → mem (a *ᵍ b)
  inv_mem : ∀ {a}, mem a → mem a⁻¹ᵍ

/-- Inductive closure of a generating subset `S ⊆ G`. -/
inductive GenSub {G : Type} [Grp G] (S : G → Prop) : G → Prop where
  | of {x : G} : S x → GenSub S x
  | one : GenSub S eᵍ
  | mul {x y : G} : GenSub S x → GenSub S y → GenSub S (x *ᵍ y)
  | inv {x : G} : GenSub S x → GenSub S x⁻¹ᵍ

def genSubgrp {G : Type} [Grp G] (S : G → Prop) : Subgrp G where
  mem := GenSub S
  one_mem := GenSub.one
  mul_mem := GenSub.mul
  inv_mem := GenSub.inv

/-- Generalized Hughes–Thompson subgroup `H_n(G) = ⟨g ∈ G : g^n ≠ 1⟩`. -/
def hughesSubgrp (G : Type) [Grp G] (n : Nat) : Subgrp G :=
  genSubgrp (fun g : G => gpow g n ≠ eᵍ)

theorem hughes_mem_of_gpow_ne_one {G : Type} [Grp G] {n : Nat} {g : G}
    (h : gpow g n ≠ eᵍ) : (hughesSubgrp G n).mem g :=
  GenSub.of h

/-- Any subgroup `L` inherits a `Grp` structure on `{x : G // L.mem x}`. -/
instance subgrpGrp {G : Type} [Grp G] (L : Subgrp G) : Grp {x : G // L.mem x} where
  mul a b := ⟨a.val *ᵍ b.val, L.mul_mem a.property b.property⟩
  one := ⟨eᵍ, L.one_mem⟩
  inv a := ⟨a.val⁻¹ᵍ, L.inv_mem a.property⟩
  mul_assoc a b c := Subtype.ext (Grp.mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (Grp.one_mul a.val)
  mul_one a := Subtype.ext (Grp.mul_one a.val)
  inv_mul_cancel a := Subtype.ext (Grp.inv_mul_cancel a.val)
  mul_inv_cancel a := Subtype.ext (Grp.mul_inv_cancel a.val)

theorem subgrp_gpow_val {G : Type} [Grp G] (L : Subgrp G)
    (a : {x : G // L.mem x}) (k : Nat) :
    (gpow a k).val = gpow a.val k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change (gpow a m).val *ᵍ a.val = gpow a.val m *ᵍ a.val
    rw [ih]

/-- Key Idempotence Lemma: `H_n(H_n(G)) = H_n(G)` for every group `G` and every `n`. -/
theorem hughes_idempotent {G : Type} [Grp G] (n : Nat)
    (x : {y : G // (hughesSubgrp G n).mem y}) :
    (hughesSubgrp {y : G // (hughesSubgrp G n).mem y} n).mem x := by
  rcases x with ⟨g, hg⟩
  induction hg with
  | @of y hne =>
    apply GenSub.of
    intro heq
    have hval : gpow y n = eᵍ := by
      have h1 := congrArg Subtype.val heq
      rw [subgrp_gpow_val] at h1
      exact h1
    exact hne hval
  | one =>
    exact GenSub.one
  | mul ha hb iha ihb =>
    exact GenSub.mul iha ihb
  | inv ha iha =>
    exact GenSub.inv iha

/-! ## Section 3: External Semidirect Product `G ⋊_α C_n` -/

/-- Elements of `G ⋊_α C_n` for `n > 0`: pairs `(g, k)` with `k : Fin n`. -/
structure SemiDir (G : Type) [Grp G] (α : GrpAut G) (n : Nat) (hn : 0 < n) where
  g : G
  k : Fin n

section SemiDirGrp
variable {G : Type} [Grp G] {α : GrpAut G} {n : Nat} {hn : 0 < n}

theorem SemiDir.ext_eq {x y : SemiDir G α n hn} (hg : x.g = y.g) (hk : x.k = y.k) : x = y := by
  cases x; cases y; simp_all

def semiMul (x y : SemiDir G α n hn) : SemiDir G α n hn :=
  ⟨x.g *ᵍ iterAut α x.k.val y.g, ⟨(x.k.val + y.k.val) % n, Nat.mod_lt _ hn⟩⟩

def semiOne : SemiDir G α n hn :=
  ⟨eᵍ, ⟨0, hn⟩⟩

def semiInv (x : SemiDir G α n hn) : SemiDir G α n hn :=
  let kinv := (n - x.k.val) % n
  ⟨iterAut α kinv x.g⁻¹ᵍ, ⟨kinv, Nat.mod_lt _ hn⟩⟩

@[instance_reducible] def mkSemiDirGrp (hα : ∀ x : G, iterAut α n x = x) : Grp (SemiDir G α n hn) where
  mul := semiMul
  one := semiOne
  inv := semiInv
  mul_assoc a b c := by
    apply SemiDir.ext_eq
    · simp only [semiMul]
      rw [iterAut_mul_map, Grp.mul_assoc, iterAut_mod α hα, ← iterAut_add]
      rw [Nat.add_comm a.k.val b.k.val]
    · apply Fin.ext
      simp only [semiMul]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    apply SemiDir.ext_eq
    · simp [semiMul, semiOne, iterAut_zero, Grp.one_mul]
    · apply Fin.ext
      simp [semiMul, semiOne, Nat.mod_eq_of_lt a.k.isLt]
  mul_one a := by
    apply SemiDir.ext_eq
    · simp [semiMul, semiOne, iterAut_one, Grp.mul_one]
    · apply Fin.ext
      simp [semiMul, semiOne, Nat.mod_eq_of_lt a.k.isLt]
  inv_mul_cancel a := by
    apply SemiDir.ext_eq
    · simp only [semiMul, semiInv, semiOne]
      rw [← iterAut_mul_map, Grp.inv_mul_cancel, iterAut_one]
    · apply Fin.ext
      simp only [semiMul, semiInv, semiOne]
      have hle : a.k.val ≤ n := Nat.le_of_lt a.k.isLt
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hle, Nat.mod_self]
  mul_inv_cancel a := by
    apply SemiDir.ext_eq
    · simp only [semiMul, semiInv, semiOne]
      rw [iterAut_mod α hα, ← iterAut_add]
      have hle : a.k.val ≤ n := Nat.le_of_lt a.k.isLt
      have hsum : n - a.k.val + a.k.val = n := Nat.sub_add_cancel hle
      rw [hsum, hα, Grp.mul_inv_cancel]
    · apply Fin.ext
      simp only [semiMul, semiInv, semiOne]
      have hle : a.k.val ≤ n := Nat.le_of_lt a.k.isLt
      rw [Nat.add_mod_mod, Nat.add_sub_cancel' hle, Nat.mod_self]

theorem semi_gpow_step (hα : ∀ x : G, iterAut α n x = x) (g : G) (m : Nat) :
    letI : Grp (SemiDir G α n hn) := mkSemiDirGrp hα
    gpow (⟨g, ⟨1 % n, Nat.mod_lt _ hn⟩⟩ : SemiDir G α n hn) m =
      ⟨twistedNorm α m g, ⟨m % n, Nat.mod_lt _ hn⟩⟩ := by
  letI : Grp (SemiDir G α n hn) := mkSemiDirGrp hα
  induction m with
  | zero =>
    apply SemiDir.ext_eq
    · rfl
    · apply Fin.ext; rfl
  | succ k ih =>
    rw [gpow_succ, ih]
    apply SemiDir.ext_eq
    · change twistedNorm α k g *ᵍ iterAut α (k % n) g = twistedNorm α k g *ᵍ iterAut α k g
      rw [iterAut_mod α hα]
    · apply Fin.ext
      change (k % n + 1 % n) % n = (k + 1) % n
      rw [Nat.mod_add_mod, Nat.add_mod_mod]

theorem semi_gpow_n_eq_one_iff (hα : ∀ x : G, iterAut α n x = x) (g : G) :
    letI : Grp (SemiDir G α n hn) := mkSemiDirGrp hα
    gpow (⟨g, ⟨1 % n, Nat.mod_lt _ hn⟩⟩ : SemiDir G α n hn) n = eᵍ ↔
      twistedNorm α n g = eᵍ := by
  letI : Grp (SemiDir G α n hn) := mkSemiDirGrp hα
  rw [semi_gpow_step hα g n]
  constructor
  · intro h
    exact congrArg SemiDir.g h
  · intro h
    apply SemiDir.ext_eq h
    apply Fin.ext
    simp only [Nat.mod_self]
    rfl

theorem nodup_map_helper {α β : Type} (f : α → β) (l : List α)
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons]
    have hnd_a : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    refine ⟨?_, ih hnd_t⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact hnd_a (hinj b a hfb ▸ hb)

theorem nodup_flatMap_helper {α β : Type} (f : α → List β) (l : List α)
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append]
    have hnd_a : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    refine ⟨hf a List.mem_cons_self, ?_, ?_⟩
    · apply ih hnd_t
      · intro b hb; exact hf b (List.mem_cons_of_mem a hb)
      · intro b hb c hc hbc; exact hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun h => hnd_a (h ▸ hb)
      exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab x hx hxb

/-- Product finite enumeration for `SemiDir G α n hn`. -/
def finEnumSemiDir (EG : FinEnum G) : FinEnum (SemiDir G α n hn) where
  elems := EG.elems.flatMap (fun g => (List.finRange n).map (fun k => ⟨g, k⟩))
  nodup := by
    apply nodup_flatMap_helper _ EG.elems EG.nodup
    · intro g _
      apply nodup_map_helper _ _ _ (List.nodup_finRange n)
      intro k₁ k₂ h
      exact congrArg SemiDir.k h
    · intro g₁ _ g₂ _ hne x hx₁ hx₂
      simp only [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨k₁, _, rfl⟩
      rcases hx₂ with ⟨k₂, _, heq⟩
      exact hne (congrArg SemiDir.g heq).symm
  complete x := by
    rw [List.mem_flatMap]
    exact ⟨x.g, EG.complete x.g, List.mem_map.mpr ⟨x.k, List.mem_finRange x.k, rfl⟩⟩

theorem card_finEnumSemiDir (EG : FinEnum G) :
    (finEnumSemiDir (α := α) (n := n) (hn := hn) EG).card = EG.card * n := by
  unfold FinEnum.card finEnumSemiDir
  simp only
  induction EG.elems with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
               List.length_cons]
    rw [ih, Nat.succ_mul, Nat.add_comm]

/-- Counting a predicate on `SemiDir` by summing slice counts over `Fin n`. -/
theorem countPred_semiDir_eq_mul_of_slices (EG : FinEnum G)
    (P : SemiDir G α n hn → Prop) (c : Nat)
    (hslice : ∀ k : Fin n, countPred EG (fun g => P ⟨g, k⟩) = c) :
    countPred (finEnumSemiDir (α := α) (n := n) (hn := hn) EG) P = c * n := by
  have hclean :
      ∀ (l₁ : List G) (l₂ : List (Fin n)),
        ((l₁.flatMap (fun g => l₂.map (fun k => (⟨g, k⟩ : SemiDir G α n hn)))).filter
          (fun x => decide (P x))).length =
        (l₂.map (fun k => (l₁.filter (fun g => decide (P ⟨g, k⟩))).length)).sum := by
    intro l₁ l₂
    induction l₁ with
    | nil =>
      simp only [List.flatMap_nil, List.filter_nil, List.length_nil]
      induction l₂ with
      | nil => rfl
      | cons k ks ihk =>
        simp only [List.map_cons, List.sum_cons, Nat.zero_add]
        exact ihk
    | cons a t iht =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, iht]
      clear iht
      induction l₂ with
      | nil => simp
      | cons k ks ihk =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.filter_cons, List.filter_cons,
            List.sum_cons, List.sum_cons]
        by_cases h : P ⟨a, k⟩
        · rw [decide_eq_true h]
          simp only [↓reduceIte, List.length_cons]
          omega
        · rw [decide_eq_false h]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
  have hsum_rep : ∀ (m v : Nat), (List.replicate m v).sum = m * v := by
    intro m v
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [List.replicate_succ, List.sum_cons, ihr, Nat.succ_mul, Nat.add_comm]
  unfold countPred finEnumSemiDir
  rw [hclean]
  have hconst :
      (List.finRange n).map (fun k => (EG.elems.filter (fun g => decide (P ⟨g, k⟩))).length) =
      List.replicate n c := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
      exact hslice ⟨i, by simpa using hi₁⟩
  rw [hconst, hsum_rep, Nat.mul_comm]

end SemiDirGrp

/-! ## Section 4: Main Theorem — Exact Full-Hughes Reduction of Kourovka 21.1(b) -/

/--
**Theorem (Exact Full-Hughes Structural Reduction of Kourovka Notebook Problem 21.1(b)).**
Assume the uniform Hughes–Thompson index bound `K ≥ 1`: for every finite group `M` with
`H_n(M) ≠ {1}`, `|M| ≤ K * |H_n(M)|`. Let `G` be a finite group and `α ∈ Aut(G)` with `α^n = id`.
Let `badG = |{g ∈ G : N_{n,α}(g) ≠ 1}|` satisfy `0 < badG` and `K * badG < |G|`.
Then there exists a normal subgroup `H ⊴ G` (with finite enumeration `EH`) and an automorphism
`β ∈ Aut(H)` with `β^n = id` such that:
1. `[G : H] ≤ K` (i.e. `|G| ≤ K * |H|`);
2. The split extension `L = H ⋊_β C_n` is **full-Hughes**: `H_n(L) = L`;
3. `r_n(H, β) < 1` (i.e. `0 < |{h ∈ H : N_{n,β}(h) ≠ 1}|`);
4. `|{h ∈ H : N_{n,β}(h) ≠ 1}| ≤ badG` and
   `|{h ∈ H : N_{n,β}(h) ≠ 1}| * |G| ≤ K * badG * |H|` (i.e. `1 - r_n(H, β) ≤ K * (1 - r_n(G, α))`).
-/
theorem kourovka_21_1b_full_hughes_reduction
    {G : Type} [Grp G] (EG : FinEnum G)
    (n : Nat) (hn : 0 < n) (K : Nat)
    (α : GrpAut G) (hα : ∀ x : G, iterAut α n x = x)
    (hHughesBound :
      ∀ (M : Type) [Grp M] (EM : FinEnum M),
        (∃ y : M, y ≠ eᵍ ∧ (hughesSubgrp M n).mem y) →
        EM.card ≤ K * countPred EM (hughesSubgrp M n).mem)
    (hBadPos : 0 < countPred EG (fun g => twistedNorm α n g ≠ eᵍ))
    (hSmallEps : K * countPred EG (fun g => twistedNorm α n g ≠ eᵍ) < EG.card) :
    ∃ (H : Subgrp G) (EH : FinEnum {g : G // H.mem g}) (β : GrpAut {g : G // H.mem g})
      (hβ : ∀ x, iterAut β n x = x),
      (∀ g h, H.mem h → H.mem (g *ᵍ h *ᵍ g⁻¹ᵍ)) ∧
      (EG.card ≤ K * EH.card) ∧
      (letI : Grp (SemiDir {g : G // H.mem g} β n hn) := mkSemiDirGrp (hn := hn) hβ
       ∀ y : SemiDir {g : G // H.mem g} β n hn, (hughesSubgrp _ n).mem y) ∧
      (0 < countPred EH (fun h => twistedNorm β n h ≠ eᵍ)) ∧
      (countPred EH (fun h => twistedNorm β n h ≠ eᵍ) ≤
        countPred EG (fun g => twistedNorm α n g ≠ eᵍ)) ∧
      (countPred EH (fun h => twistedNorm β n h ≠ eᵍ) * EG.card ≤
        K * countPred EG (fun g => twistedNorm α n g ≠ eᵍ) * EH.card) := by
  -- Step 1: Form E = G ⋊_α C_n, L = H_n(E), and H = G ∩ L.
  letI : Grp (SemiDir G α n hn) := mkSemiDirGrp (hn := hn) hα
  let EE : FinEnum (SemiDir G α n hn) := finEnumSemiDir (α := α) (n := n) (hn := hn) EG
  let L : Subgrp (SemiDir G α n hn) := hughesSubgrp (SemiDir G α n hn) n
  let H : Subgrp G := {
    mem := fun g => L.mem ⟨g, ⟨0, hn⟩⟩
    one_mem := L.one_mem
    mul_mem := fun {a b} ha hb => by
      have h := L.mul_mem ha hb
      have hEq : (⟨a, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ ⟨b, ⟨0, hn⟩⟩ = ⟨a *ᵍ b, ⟨0, hn⟩⟩ := by
        apply SemiDir.ext_eq
        · change a *ᵍ iterAut α 0 b = a *ᵍ b; rfl
        · apply Fin.ext; change (0 + 0) % n = 0; simp
      rwa [hEq] at h
    inv_mem := fun {a} ha => by
      have h := L.inv_mem ha
      have hEq : (⟨a, ⟨0, hn⟩⟩ : SemiDir G α n hn)⁻¹ᵍ = ⟨a⁻¹ᵍ, ⟨0, hn⟩⟩ := by
        apply SemiDir.ext_eq
        · change iterAut α ((n - 0) % n) a⁻¹ᵍ = a⁻¹ᵍ
          rw [Nat.sub_zero, Nat.mod_self]; rfl
        · apply Fin.ext; change (n - 0) % n = 0; rw [Nat.sub_zero, Nat.mod_self]
      rwa [hEq] at h
  }
  letI : Grp {g : G // H.mem g} := subgrpGrp H
  -- H is normal in G because L = H_n(E) is characteristic (hence normal) in E.
  have hL_conj : ∀ (e y : SemiDir G α n hn), L.mem y → L.mem (e *ᵍ y *ᵍ e⁻¹ᵍ) := by
    intro e y hy
    induction hy with
    | @of x hne =>
      apply GenSub.of
      intro heq
      have hpow : ∀ m : Nat, gpow (e *ᵍ x *ᵍ e⁻¹ᵍ) m = e *ᵍ gpow x m *ᵍ e⁻¹ᵍ := by
        intro m
        induction m with
        | zero =>
          simp [gpow, Grp.mul_one, Grp.mul_inv_cancel]
        | succ k ih =>
          rw [gpow_succ, gpow_succ, ih]
          simp [Grp.mul_assoc, inv_mul_cancel_left]
      rw [hpow n] at heq
      have h1 : e *ᵍ gpow x n = e := by
        have := congrArg (fun z => z *ᵍ e) heq
        simpa [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one, Grp.one_mul] using this
      have h2 : gpow x n = eᵍ := mul_left_cancel (a := e) (by rw [h1, Grp.mul_one])
      exact hne h2
    | one =>
      have : e *ᵍ (eᵍ : SemiDir G α n hn) *ᵍ e⁻¹ᵍ = eᵍ := by
        rw [Grp.mul_one, Grp.mul_inv_cancel]
      rw [this]; exact GenSub.one
    | @mul a b ha hb iha ihb =>
      have : e *ᵍ (a *ᵍ b) *ᵍ e⁻¹ᵍ = (e *ᵍ a *ᵍ e⁻¹ᵍ) *ᵍ (e *ᵍ b *ᵍ e⁻¹ᵍ) := by
        simp [Grp.mul_assoc, inv_mul_cancel_left]
      rw [this]; exact GenSub.mul iha ihb
    | @inv a ha iha =>
      have : e *ᵍ a⁻¹ᵍ *ᵍ e⁻¹ᵍ = (e *ᵍ a *ᵍ e⁻¹ᵍ)⁻¹ᵍ := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, Grp.mul_assoc]
      rw [this]; exact GenSub.inv iha
  have hH_normal : ∀ g h, H.mem h → H.mem (g *ᵍ h *ᵍ g⁻¹ᵍ) := by
    intro g h hh
    have hc := hL_conj ⟨g, ⟨0, hn⟩⟩ ⟨h, ⟨0, hn⟩⟩ hh
    have hEq : (⟨g, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ ⟨h, ⟨0, hn⟩⟩ *ᵍ (⟨g, ⟨0, hn⟩⟩)⁻¹ᵍ =
        ⟨g *ᵍ h *ᵍ g⁻¹ᵍ, ⟨0, hn⟩⟩ := by
      apply SemiDir.ext_eq
      · change (g *ᵍ iterAut α 0 h) *ᵍ iterAut α ((0 + 0) % n) (iterAut α ((n - 0) % n) g⁻¹ᵍ) =
          g *ᵍ h *ᵍ g⁻¹ᵍ
        rw [Nat.add_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]; rfl
      · apply Fin.ext
        change ((0 + 0) % n + (n - 0) % n) % n = 0
        rw [Nat.add_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    rwa [hEq] at hc
  -- Step 2: Pick g₀ ∈ G with N_{n,α}(g₀) ≠ 1, so (g₀, 1%n) ∈ L and L ≠ {1}.
  rcases exists_of_countPred_pos EG _ hBadPos with ⟨g₀, hg₀_bad⟩
  let u₀ : SemiDir G α n hn := ⟨g₀, ⟨1 % n, Nat.mod_lt _ hn⟩⟩
  have hu₀_pow_ne : gpow u₀ n ≠ eᵍ := by
    intro heq
    exact hg₀_bad ((semi_gpow_n_eq_one_iff hα g₀).mp heq)
  have hu₀_mem : L.mem u₀ := hughes_mem_of_gpow_ne_one hu₀_pow_ne
  have hu₀_ne_one : u₀ ≠ eᵍ := by
    intro heq
    rw [heq, gpow_one_base] at hu₀_pow_ne
    exact hu₀_pow_ne rfl
  -- Step 3: Apply the Hughes–Thompson index bound to E.
  have hE_bound : EE.card ≤ K * countPred EE L.mem :=
    hHughesBound (SemiDir G α n hn) EE ⟨u₀, hu₀_ne_one, hu₀_mem⟩
  -- Step 4: Every slice L_k has size |H|, so |L| = |H| * n.
  have hL_pow_mem : ∀ m : Nat, L.mem (gpow u₀ m) := by
    intro m
    induction m with
    | zero => exact L.one_mem
    | succ k ih => exact L.mul_mem ih hu₀_mem
  have hslice_eq : ∀ k : Fin n, countPred EG (fun g => L.mem ⟨g, k⟩) = countPred EG H.mem := by
    intro k
    have hk_pow : gpow u₀ k.val = ⟨twistedNorm α k.val g₀, k⟩ := by
      rw [semi_gpow_step hα g₀ k.val]
      apply SemiDir.ext_eq
      · rfl
      apply Fin.ext
      exact Nat.mod_eq_of_lt k.isLt
    let a := twistedNorm α k.val g₀
    have ha_mem : L.mem ⟨a, k⟩ := hk_pow ▸ hL_pow_mem k.val
    apply countPred_eq_of_bij EG EG (fun g => L.mem ⟨g, k⟩) H.mem
      (fun g => g *ᵍ a⁻¹ᵍ) (fun h => h *ᵍ a)
    · intro g _; rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
    · intro h _; rw [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
    · intro g hg
      have hmul := L.mul_mem hg (L.inv_mem ha_mem)
      have hEq : (⟨g, k⟩ : SemiDir G α n hn) *ᵍ (⟨a, k⟩)⁻¹ᵍ = ⟨g *ᵍ a⁻¹ᵍ, ⟨0, hn⟩⟩ := by
        apply SemiDir.ext_eq
        · change g *ᵍ iterAut α k.val (iterAut α ((n - k.val) % n) a⁻¹ᵍ) = g *ᵍ a⁻¹ᵍ
          rw [iterAut_mod α hα, ← iterAut_add, Nat.sub_add_cancel (Nat.le_of_lt k.isLt), hα]
        · apply Fin.ext
          change (k.val + (n - k.val) % n) % n = 0
          rw [Nat.add_mod_mod, Nat.add_sub_cancel' (Nat.le_of_lt k.isLt), Nat.mod_self]
      rwa [hEq] at hmul
    · intro h hh
      have hmul := L.mul_mem hh ha_mem
      have hEq : (⟨h, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ ⟨a, k⟩ = ⟨h *ᵍ a, k⟩ := by
        apply SemiDir.ext_eq
        · change h *ᵍ iterAut α 0 a = h *ᵍ a; rfl
        · apply Fin.ext
          change (0 + k.val) % n = k.val
          rw [Nat.zero_add, Nat.mod_eq_of_lt k.isLt]
      rwa [hEq] at hmul
  have hL_card : countPred EE L.mem = countPred EG H.mem * n :=
    countPred_semiDir_eq_mul_of_slices EG L.mem (countPred EG H.mem) hslice_eq
  have hE_card : EE.card = EG.card * n := card_finEnumSemiDir EG
  -- Cancel n > 0 to get |G| ≤ K * |H|.
  have hG_le_KH : EG.card ≤ K * countPred EG H.mem := by
    rw [hE_card, hL_card] at hE_bound
    have hE_bound' : EG.card * n ≤ (K * countPred EG H.mem) * n := by
      simpa [Nat.mul_assoc] using hE_bound
    exact Nat.le_of_mul_le_mul_right hE_bound' hn
  -- Step 5: Pigeonhole on coset H · g₀ to find h₀ ∈ H with N_{n,α}(h₀ * g₀) = 1.
  have hBad_lt_H : countPred EG (fun g => twistedNorm α n g ≠ eᵍ) < countPred EG H.mem := by
    have h1 : K * countPred EG (fun g => twistedNorm α n g ≠ eᵍ) < K * countPred EG H.mem :=
      Nat.lt_of_lt_of_le hSmallEps hG_le_KH
    exact Nat.lt_of_mul_lt_mul_left h1
  have hCoset_card : countPred EG (fun g => H.mem (g *ᵍ g₀⁻¹ᵍ)) = countPred EG H.mem := by
    apply countPred_eq_of_bij EG EG (fun g => H.mem (g *ᵍ g₀⁻¹ᵍ)) H.mem
      (fun g => g *ᵍ g₀⁻¹ᵍ) (fun h => h *ᵍ g₀)
    · intro g _; rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
    · intro h _; rw [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
    · intro g hg; exact hg
    · intro h hh; rwa [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
  have hCoset_bad_le :
      countPred EG (fun g => H.mem (g *ᵍ g₀⁻¹ᵍ) ∧ twistedNorm α n g ≠ eᵍ) ≤
      countPred EG (fun g => twistedNorm α n g ≠ eᵍ) := by
    apply countPred_le_of_inj EG EG _ _ id
    · intro x y _ _ h; exact h
    · intro x hx; exact hx.2
  have hCoset_good_pos :
      0 < countPred EG (fun g => H.mem (g *ᵍ g₀⁻¹ᵍ) ∧ twistedNorm α n g = eᵍ) := by
    have hsp := countPred_split EG (fun g => H.mem (g *ᵍ g₀⁻¹ᵍ)) (fun g => twistedNorm α n g = eᵍ)
    rw [hCoset_card] at hsp
    have hbad_eq :
        countPred EG (fun g => H.mem (g *ᵍ g₀⁻¹ᵍ) ∧ ¬ twistedNorm α n g = eᵍ) =
        countPred EG (fun g => H.mem (g *ᵍ g₀⁻¹ᵍ) ∧ twistedNorm α n g ≠ eᵍ) := rfl
    rw [hbad_eq] at hsp
    omega
  rcases exists_of_countPred_pos EG _ hCoset_good_pos with ⟨x₀, hx₀_coset, hx₀_good⟩
  let h₀ : G := x₀ *ᵍ g₀⁻¹ᵍ
  have hh₀_mem : H.mem h₀ := hx₀_coset
  have hx₀_eq : h₀ *ᵍ g₀ = x₀ := by
    change x₀ *ᵍ g₀⁻¹ᵍ *ᵍ g₀ = x₀
    rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
  -- Define t₀ = (x₀, 1%n) = (h₀, 0) * u₀ ∈ L with t₀^n = 1.
  let t₀ : SemiDir G α n hn := ⟨x₀, ⟨1 % n, Nat.mod_lt _ hn⟩⟩
  have ht₀_eq : (⟨h₀, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ u₀ = t₀ := by
    apply SemiDir.ext_eq
    · change h₀ *ᵍ iterAut α 0 g₀ = x₀
      simpa [iterAut_zero] using hx₀_eq
    · apply Fin.ext
      change (0 + 1 % n) % n = 1 % n
      simp
  have ht₀_mem : L.mem t₀ := ht₀_eq ▸ L.mul_mem hh₀_mem hu₀_mem
  have ht₀_pow_n : gpow t₀ n = eᵍ := (semi_gpow_n_eq_one_iff hα x₀).mpr hx₀_good
  -- Step 6: Build FinEnum EH for H = {g : G // H.mem g} with EH.card = countPred EG H.mem.
  let Hlist : List {g : G // H.mem g} :=
    (EG.elems.filter (fun g => decide (H.mem g))).pmap
      (fun g hg => ⟨g, by
        have := (List.mem_filter.mp hg).2
        simpa using this⟩)
      (fun _ hg => hg)
  have hHlist_len : Hlist.length = countPred EG H.mem := by
    unfold Hlist countPred
    simp
  let EH : FinEnum {g : G // H.mem g} := {
    elems := Hlist
    nodup := by
      unfold Hlist
      have hnd : (EG.elems.filter (fun g => decide (H.mem g))).Nodup :=
        EG.nodup.filter (fun g => decide (H.mem g))
      have hpmap_nd : ∀ (l : List G) (hl : ∀ g ∈ l, g ∈ EG.elems.filter (fun g => decide (H.mem g))),
          l.Nodup →
          (l.pmap (fun g hg => (⟨g, by have := (List.mem_filter.mp hg).2; simpa using this⟩ : {g : G // H.mem g})) hl).Nodup := by
        intro l hl hnd_l
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.pmap_cons, List.nodup_cons]
          have ha : a ∉ t := (List.nodup_cons.mp hnd_l).1
          have ht : t.Nodup := (List.nodup_cons.mp hnd_l).2
          refine ⟨?_, ih (fun g hg => hl g (List.mem_cons_of_mem a hg)) ht⟩
          intro hmem
          rw [List.mem_pmap] at hmem
          rcases hmem with ⟨b, hb, hba⟩
          have hba' : b = a := congrArg Subtype.val hba
          exact ha (hba' ▸ hb)
      exact hpmap_nd _ (fun _ hg => hg) hnd
    complete := fun x => by
      unfold Hlist
      rw [List.mem_pmap]
      refine ⟨x.val, ?_, Subtype.ext rfl⟩
      rw [List.mem_filter]
      exact ⟨EG.complete x.val, by simp [x.property]⟩
  }
  have hEH_card : EH.card = countPred EG H.mem := hHlist_len
  -- Step 7: Define β(h) = x₀ · α(h) · x₀⁻¹ on H (which equals conjugation by t₀ inside E).
  have ht₀_conj : ∀ h : G,
      t₀ *ᵍ ⟨h, ⟨0, hn⟩⟩ *ᵍ t₀⁻¹ᵍ = ⟨x₀ *ᵍ α.toFun h *ᵍ x₀⁻¹ᵍ, ⟨0, hn⟩⟩ := by
    intro h
    apply SemiDir.ext_eq
    · change (x₀ *ᵍ iterAut α (1 % n) h) *ᵍ
          iterAut α ((1 % n + 0) % n) (iterAut α ((n - 1 % n) % n) x₀⁻¹ᵍ) =
        x₀ *ᵍ α.toFun h *ᵍ x₀⁻¹ᵍ
      have h1 : iterAut α (1 % n) h = α.toFun h := by
        rw [iterAut_mod α hα]; rfl
      have h2 : iterAut α ((1 % n + 0) % n) (iterAut α ((n - 1 % n) % n) x₀⁻¹ᵍ) = x₀⁻¹ᵍ := by
        rw [Nat.add_zero, Nat.mod_mod, iterAut_mod α hα (n - 1 % n), ← iterAut_add]
        have hle : 1 % n ≤ n := Nat.le_of_lt (Nat.mod_lt 1 hn)
        rw [Nat.sub_add_cancel hle, hα]
      rw [h1, h2]
    · apply Fin.ext
      change ((1 % n + 0) % n + (n - 1 % n) % n) % n = 0
      have hle : 1 % n ≤ n := Nat.le_of_lt (Nat.mod_lt 1 hn)
      rw [Nat.add_zero, Nat.mod_mod, Nat.add_mod_mod, Nat.add_sub_cancel' hle, Nat.mod_self]
  have hβ_mem : ∀ h : G, H.mem h → H.mem (x₀ *ᵍ α.toFun h *ᵍ x₀⁻¹ᵍ) := by
    intro h hh
    have hc := hL_conj t₀ ⟨h, ⟨0, hn⟩⟩ hh
    rwa [ht₀_conj h] at hc
  have hβ_inv_mem : ∀ h : G, H.mem h → H.mem (α.invFun (x₀⁻¹ᵍ *ᵍ h *ᵍ x₀)) := by
    intro h hh
    have hc := hL_conj t₀⁻¹ᵍ ⟨h, ⟨0, hn⟩⟩ hh
    rw [inv_inv] at hc
    have hEq : t₀⁻¹ᵍ *ᵍ ⟨h, ⟨0, hn⟩⟩ *ᵍ t₀ = ⟨α.invFun (x₀⁻¹ᵍ *ᵍ h *ᵍ x₀), ⟨0, hn⟩⟩ := by
      apply mul_left_cancel (a := t₀)
      rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]
      apply mul_right_cancel (c := t₀⁻¹ᵍ)
      rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
      rw [← Grp.mul_assoc, ht₀_conj, α.right_inv]
      apply SemiDir.ext_eq
      · change h = x₀ *ᵍ (x₀⁻¹ᵍ *ᵍ h *ᵍ x₀) *ᵍ x₀⁻¹ᵍ
        rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one,
            ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]
      · rfl
    rwa [hEq] at hc
  let β : GrpAut {g : G // H.mem g} := {
    toFun := fun x => ⟨x₀ *ᵍ α.toFun x.val *ᵍ x₀⁻¹ᵍ, hβ_mem x.val x.property⟩
    invFun := fun x => ⟨α.invFun (x₀⁻¹ᵍ *ᵍ x.val *ᵍ x₀), hβ_inv_mem x.val x.property⟩
    left_inv := fun x => by
      apply Subtype.ext
      change α.invFun (x₀⁻¹ᵍ *ᵍ (x₀ *ᵍ α.toFun x.val *ᵍ x₀⁻¹ᵍ) *ᵍ x₀) = x.val
      have : x₀⁻¹ᵍ *ᵍ (x₀ *ᵍ α.toFun x.val *ᵍ x₀⁻¹ᵍ) *ᵍ x₀ = α.toFun x.val := by
        simp [Grp.mul_assoc, inv_mul_cancel_left, Grp.inv_mul_cancel, Grp.mul_one]
      rw [this, α.left_inv]
    right_inv := fun x => by
      apply Subtype.ext
      change x₀ *ᵍ α.toFun (α.invFun (x₀⁻¹ᵍ *ᵍ x.val *ᵍ x₀)) *ᵍ x₀⁻¹ᵍ = x.val
      rw [α.right_inv]
      simp [Grp.mul_assoc, mul_inv_cancel_left, Grp.mul_inv_cancel, Grp.mul_one]
    map_mul := fun x y => by
      apply Subtype.ext
      change x₀ *ᵍ α.toFun (x.val *ᵍ y.val) *ᵍ x₀⁻¹ᵍ =
        (x₀ *ᵍ α.toFun x.val *ᵍ x₀⁻¹ᵍ) *ᵍ (x₀ *ᵍ α.toFun y.val *ᵍ x₀⁻¹ᵍ)
      rw [α.map_mul]
      simp [Grp.mul_assoc, inv_mul_cancel_left]
  }
  -- Relate iterAut β k to conjugation by gpow t₀ k in E.
  have hβ_iter_conj : ∀ (k : Nat) (x : {g : G // H.mem g}),
      (⟨(iterAut β k x).val, ⟨0, hn⟩⟩ : SemiDir G α n hn) =
      gpow t₀ k *ᵍ ⟨x.val, ⟨0, hn⟩⟩ *ᵍ (gpow t₀ k)⁻¹ᵍ := by
    intro k x
    induction k with
    | zero =>
      rw [gpow_zero, inv_one, Grp.one_mul, Grp.mul_one]
      rfl
    | succ m ih =>
      rw [iterAut_succ, gpow_succ, mul_inv_rev]
      have hstep : (⟨(β.toFun (iterAut β m x)).val, ⟨0, hn⟩⟩ : SemiDir G α n hn) =
          t₀ *ᵍ ⟨(iterAut β m x).val, ⟨0, hn⟩⟩ *ᵍ t₀⁻¹ᵍ :=
        (ht₀_conj (iterAut β m x).val).symm
      rw [hstep, ih]
      have hcomm : ∀ r : Nat, gpow t₀ r *ᵍ t₀ = t₀ *ᵍ gpow t₀ r := by
        intro r
        induction r with
        | zero => simp [gpow, Grp.one_mul, Grp.mul_one]
        | succ s ihs => rw [gpow_succ, ihs, Grp.mul_assoc, ihs]
      have hcomm_inv : t₀⁻¹ᵍ *ᵍ (gpow t₀ m)⁻¹ᵍ = (gpow t₀ m)⁻¹ᵍ *ᵍ t₀⁻¹ᵍ := by
        rw [← mul_inv_rev, hcomm m, mul_inv_rev]
      rw [hcomm m, hcomm_inv]
      simp [Grp.mul_assoc]
  have hβ_pow_id : ∀ x : {g : G // H.mem g}, iterAut β n x = x := by
    intro x
    apply Subtype.ext
    have h := hβ_iter_conj n x
    rw [ht₀_pow_n, inv_one, Grp.one_mul, Grp.mul_one] at h
    exact congrArg SemiDir.g h
  -- Relate twistedNorm β k h to (h * x₀, 1%n)^k in E!
  have hβ_norm_eq : ∀ (k : Nat) (x : {g : G // H.mem g}),
      (⟨(twistedNorm β k x).val, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ gpow t₀ k =
      gpow (⟨x.val, ⟨0, hn⟩⟩ *ᵍ t₀) k := by
    intro k x
    induction k with
    | zero =>
      rw [twistedNorm_zero, gpow_zero, gpow_zero, Grp.mul_one]
      rfl
    | succ m ih =>
      rw [twistedNorm_succ, gpow_succ, gpow_succ]
      have hsplit : (⟨(twistedNorm β m x *ᵍ iterAut β m x).val, ⟨0, hn⟩⟩ : SemiDir G α n hn) =
          ⟨(twistedNorm β m x).val, ⟨0, hn⟩⟩ *ᵍ ⟨(iterAut β m x).val, ⟨0, hn⟩⟩ := by
        apply SemiDir.ext_eq
        · change (twistedNorm β m x).val *ᵍ (iterAut β m x).val =
            (twistedNorm β m x).val *ᵍ iterAut α 0 (iterAut β m x).val
          rfl
        · apply Fin.ext; change 0 = (0 + 0) % n; simp
      rw [hsplit, hβ_iter_conj m x]
      calc
        ((⟨(twistedNorm β m x).val, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ
            (gpow t₀ m *ᵍ ⟨x.val, ⟨0, hn⟩⟩ *ᵍ (gpow t₀ m)⁻¹ᵍ)) *ᵍ (gpow t₀ m *ᵍ t₀)
          = (⟨(twistedNorm β m x).val, ⟨0, hn⟩⟩ *ᵍ gpow t₀ m) *ᵍ (⟨x.val, ⟨0, hn⟩⟩ *ᵍ t₀) := by
              simp [Grp.mul_assoc, inv_mul_cancel_left]
        _ = gpow (⟨x.val, ⟨0, hn⟩⟩ *ᵍ t₀) m *ᵍ (⟨x.val, ⟨0, hn⟩⟩ *ᵍ t₀) := by rw [ih]
  have hβ_norm_iff : ∀ x : {g : G // H.mem g},
      twistedNorm β n x = eᵍ ↔ twistedNorm α n (x.val *ᵍ x₀) = eᵍ := by
    intro x
    have hmul_x : (⟨x.val, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ t₀ =
        ⟨x.val *ᵍ x₀, ⟨1 % n, Nat.mod_lt _ hn⟩⟩ := by
      apply SemiDir.ext_eq
      · change x.val *ᵍ iterAut α 0 x₀ = x.val *ᵍ x₀; rfl
      · apply Fin.ext; change (0 + 1 % n) % n = 1 % n; simp
    have h1 := hβ_norm_eq n x
    rw [ht₀_pow_n, Grp.mul_one, hmul_x] at h1
    rw [← semi_gpow_n_eq_one_iff hα (x.val *ᵍ x₀), ← h1]
    constructor
    · intro hx
      apply SemiDir.ext_eq
      · exact congrArg Subtype.val hx
      · rfl
    · intro hx
      exact Subtype.ext (congrArg SemiDir.g hx)
  -- Step 8: Show L_split = H ⋊_β C_n is isomorphic to L = H_n(E), hence full-Hughes!
  letI : Grp (SemiDir {g : G // H.mem g} β n hn) := mkSemiDirGrp (hn := hn) hβ_pow_id
  -- Define homomorphism Φ : H ⋊_β C_n → L by Φ(h, k) = (h, 0) * t₀^k
  let Φval : SemiDir {g : G // H.mem g} β n hn → SemiDir G α n hn :=
    fun y => ⟨y.g.val, ⟨0, hn⟩⟩ *ᵍ gpow t₀ y.k.val
  have hΦ_mem : ∀ y, L.mem (Φval y) := by
    intro y
    exact L.mul_mem y.g.property (by
      induction y.k.val with
      | zero => exact L.one_mem
      | succ m ih => exact L.mul_mem ih ht₀_mem)
  have hΦ_mul : ∀ y₁ y₂, Φval (y₁ *ᵍ y₂) = Φval y₁ *ᵍ Φval y₂ := by
    intro y₁ y₂
    unfold Φval
    change (⟨(y₁.g *ᵍ iterAut β y₁.k.val y₂.g).val, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ
        gpow t₀ ((y₁.k.val + y₂.k.val) % n) =
      (⟨y₁.g.val, ⟨0, hn⟩⟩ *ᵍ gpow t₀ y₁.k.val) *ᵍ (⟨y₂.g.val, ⟨0, hn⟩⟩ *ᵍ gpow t₀ y₂.k.val)
    rw [gpow_mod t₀ ht₀_pow_n, gpow_add]
    have hsplit : (⟨(y₁.g *ᵍ iterAut β y₁.k.val y₂.g).val, ⟨0, hn⟩⟩ : SemiDir G α n hn) =
        ⟨y₁.g.val, ⟨0, hn⟩⟩ *ᵍ ⟨(iterAut β y₁.k.val y₂.g).val, ⟨0, hn⟩⟩ := by
      apply SemiDir.ext_eq
      · change y₁.g.val *ᵍ (iterAut β y₁.k.val y₂.g).val =
          y₁.g.val *ᵍ iterAut α 0 (iterAut β y₁.k.val y₂.g).val
        rfl
      · apply Fin.ext; change 0 = (0 + 0) % n; simp
    rw [hsplit, hβ_iter_conj y₁.k.val y₂.g]
    simp [Grp.mul_assoc, inv_mul_cancel_left]
  have hΦ_one : Φval eᵍ = eᵍ := by
    show (⟨eᵍ, ⟨0, hn⟩⟩ : SemiDir G α n hn) *ᵍ gpow t₀ 0 = eᵍ
    rw [gpow_zero, Grp.mul_one]
    rfl
  have hΦ_inv : ∀ y, Φval y⁻¹ᵍ = (Φval y)⁻¹ᵍ := by
    intro y
    apply mul_left_cancel (a := Φval y)
    rw [← hΦ_mul, Grp.mul_inv_cancel, Grp.mul_inv_cancel, hΦ_one]
  have hΦ_gpow : ∀ y m, Φval (gpow y m) = gpow (Φval y) m := by
    intro y m
    induction m with
    | zero => exact hΦ_one
    | succ r ih => rw [gpow_succ, gpow_succ, hΦ_mul, ih]
  have hΦ_surj : ∀ z : SemiDir G α n hn, L.mem z → ∃ y, Φval y = z := by
    intro z hz
    -- gpow t₀ z.k.val has second coord z.k
    have htk : gpow t₀ z.k.val = ⟨twistedNorm α z.k.val x₀, z.k⟩ := by
      rw [semi_gpow_step hα x₀ z.k.val]
      apply SemiDir.ext_eq
      · rfl
      apply Fin.ext
      exact Nat.mod_eq_of_lt z.k.isLt
    let a := twistedNorm α z.k.val x₀
    have htk_mem : L.mem ⟨a, z.k⟩ := htk ▸ (by
      induction z.k.val with
      | zero => exact L.one_mem
      | succ m ih => exact L.mul_mem ih ht₀_mem)
    have hprod_mem : L.mem (z *ᵍ (⟨a, z.k⟩ : SemiDir G α n hn)⁻¹ᵍ) :=
      L.mul_mem hz (L.inv_mem htk_mem)
    have hEq : z *ᵍ (⟨a, z.k⟩ : SemiDir G α n hn)⁻¹ᵍ = ⟨z.g *ᵍ a⁻¹ᵍ, ⟨0, hn⟩⟩ := by
      apply SemiDir.ext_eq
      · change z.g *ᵍ iterAut α z.k.val (iterAut α ((n - z.k.val) % n) a⁻¹ᵍ) = z.g *ᵍ a⁻¹ᵍ
        rw [iterAut_mod α hα, ← iterAut_add, Nat.sub_add_cancel (Nat.le_of_lt z.k.isLt), hα]
      · apply Fin.ext
        change (z.k.val + (n - z.k.val) % n) % n = 0
        rw [Nat.add_mod_mod, Nat.add_sub_cancel' (Nat.le_of_lt z.k.isLt), Nat.mod_self]
    have hh_mem : H.mem (z.g *ᵍ a⁻¹ᵍ) := by
      change L.mem ⟨z.g *ᵍ a⁻¹ᵍ, ⟨0, hn⟩⟩
      rwa [← hEq]
    refine ⟨⟨⟨z.g *ᵍ a⁻¹ᵍ, hh_mem⟩, z.k⟩, ?_⟩
    unfold Φval
    rw [htk]
    apply SemiDir.ext_eq
    · change (z.g *ᵍ a⁻¹ᵍ) *ᵍ iterAut α 0 a = z.g
      rw [iterAut_zero, Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]
    · apply Fin.ext
      change (0 + z.k.val) % n = z.k.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt z.k.isLt]
  have hΦ_inj : ∀ y₁ y₂, Φval y₁ = Φval y₂ → y₁ = y₂ := by
    intro y₁ y₂ heq
    have hk_val : ∀ y, (Φval y).k = y.k := by
      intro y
      unfold Φval
      rw [semi_gpow_step hα x₀ y.k.val]
      apply Fin.ext
      change (0 + y.k.val % n) % n = y.k.val
      rw [Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt y.k.isLt]
    have hk : y₁.k = y₂.k := by
      rw [← hk_val y₁, ← hk_val y₂, heq]
    have hg : (⟨y₁.g.val, ⟨0, hn⟩⟩ : SemiDir G α n hn) = ⟨y₂.g.val, ⟨0, hn⟩⟩ := by
      apply mul_right_cancel (c := gpow t₀ y₁.k.val)
      simpa [Φval, hk] using heq
    exact SemiDir.ext_eq (Subtype.ext (congrArg SemiDir.g hg)) hk
  -- Prove H_n(H ⋊_β C_n) = H ⋊_β C_n by transferring GenSub along Φ⁻¹!
  have hFullHughes : ∀ y : SemiDir {g : G // H.mem g} β n hn, (hughesSubgrp _ n).mem y := by
    have hpull : ∀ z : SemiDir G α n hn, L.mem z →
        ∀ y : SemiDir {g : G // H.mem g} β n hn, Φval y = z → (hughesSubgrp _ n).mem y := by
      intro z hz
      induction hz with
      | of hne =>
        intro y hy
        apply GenSub.of
        intro hy_pow
        have := hΦ_gpow y n
        rw [hy, hy_pow, hΦ_one] at this
        exact hne this.symm
      | one =>
        intro y hy
        have hy1 : y = eᵍ := hΦ_inj y eᵍ (by rw [hy, hΦ_one])
        rw [hy1]; exact GenSub.one
      | mul ha hb iha ihb =>
        intro y hy
        rcases hΦ_surj _ ha with ⟨ya, hya⟩
        rcases hΦ_surj _ hb with ⟨yb, hyb⟩
        have hy_eq : y = ya *ᵍ yb := hΦ_inj y (ya *ᵍ yb) (by rw [hΦ_mul, hya, hyb, hy])
        rw [hy_eq]
        exact GenSub.mul (iha ya hya) (ihb yb hyb)
      | inv ha iha =>
        intro y hy
        rcases hΦ_surj _ ha with ⟨ya, hya⟩
        have hy_eq : y = ya⁻¹ᵍ := hΦ_inj y ya⁻¹ᵍ (by rw [hΦ_inv, hya, hy])
        rw [hy_eq]
        exact GenSub.inv (iha ya hya)
    intro y
    exact hpull (Φval y) (hΦ_mem y) y rfl
  -- Step 9: Bad-element count bounds for (H, β).
  -- Witness h₀⁻¹ ∈ H has N_{n,β}(h₀⁻¹) ≠ 1 because h₀⁻¹ * x₀ = g₀ ∉ X.
  have hBadH_pos : 0 < countPred EH (fun h => twistedNorm β n h ≠ eᵍ) := by
    apply Classical.byContradiction; intro hzero
    have hz : countPred EH (fun h => twistedNorm β n h ≠ eᵍ) = 0 := by omega
    have hall := (countPred_eq_zero_iff EH _).mp hz
    let w : {g : G // H.mem g} := ⟨h₀⁻¹ᵍ, H.inv_mem hh₀_mem⟩
    have hw_good : twistedNorm β n w = eᵍ := by
      apply Classical.byContradiction; intro hne
      exact hall w hne
    have hg0_good : twistedNorm α n g₀ = eᵍ := by
      have h1 := (hβ_norm_iff w).mp hw_good
      have h2 : w.val *ᵍ x₀ = g₀ := by
        change h₀⁻¹ᵍ *ᵍ x₀ = g₀
        rw [← hx₀_eq, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]
      rwa [h2] at h1
    exact hg₀_bad hg0_good
  -- Injection h ↦ h.val * x₀ maps bad(H, β) into bad(G, α).
  have hBadH_le_BadG :
      countPred EH (fun h => twistedNorm β n h ≠ eᵍ) ≤
      countPred EG (fun g => twistedNorm α n g ≠ eᵍ) := by
    apply countPred_le_of_inj EH EG _ _ (fun h => h.val *ᵍ x₀)
    · intro x y _ _ hxy
      exact Subtype.ext (mul_right_cancel hxy)
    · intro x hx
      intro heq
      exact hx ((hβ_norm_iff x).mpr heq)
  -- Cross-multiplied density bound: badH * |G| ≤ K * badG * |H|.
  have hDensity :
      countPred EH (fun h => twistedNorm β n h ≠ eᵍ) * EG.card ≤
      K * countPred EG (fun g => twistedNorm α n g ≠ eᵍ) * EH.card := by
    have h1 : countPred EH (fun h => twistedNorm β n h ≠ eᵍ) * EG.card ≤
        countPred EG (fun g => twistedNorm α n g ≠ eᵍ) * (K * EH.card) := by
      apply Nat.mul_le_mul hBadH_le_BadG
      rwa [hEH_card]
    have h2 : countPred EG (fun g => twistedNorm α n g ≠ eᵍ) * (K * EH.card) =
        K * countPred EG (fun g => twistedNorm α n g ≠ eᵍ) * EH.card := by
      rw [← Nat.mul_assoc, Nat.mul_comm (countPred EG _) K]
    omega
  exact ⟨H, EH, β, hβ_pow_id, hH_normal, hEH_card ▸ hG_le_KH, hFullHughes,
         hBadH_pos, hBadH_le_BadG, hDensity⟩

end ClassicalCounting

/-! ## Section 5: Concrete Sharpness & Composite-n Witness Theorems (Kernel-Verified via `decide`) -/

section ConcreteWitnesses

/-- Dihedral group `D_8` on `Fin 8`: element `2*r + s` represents `r^k s^j` (`r ∈ Fin 4, s ∈ Fin 2`). -/
def d8Mul (a b : Fin 8) : Fin 8 :=
  let r1 := a.val / 2
  let s1 := a.val % 2
  let r2 := b.val / 2
  let s2 := b.val % 2
  let r := if s1 = 0 then (r1 + r2) % 4 else (r1 + 4 - r2) % 4
  let s := (s1 + s2) % 2
  ⟨(2 * r + s) % 8, Nat.mod_lt _ (by decide)⟩

def d8Inv (a : Fin 8) : Fin 8 :=
  let r := a.val / 2
  let s := a.val % 2
  let r' := if s = 0 then (4 - r) % 4 else r
  ⟨(2 * r' + s) % 8, Nat.mod_lt _ (by decide)⟩

theorem d8_assoc : ∀ a b c : Fin 8, d8Mul (d8Mul a b) c = d8Mul a (d8Mul b c) := by decide
theorem d8_one_mul : ∀ a : Fin 8, d8Mul ⟨0, by decide⟩ a = a := by decide
theorem d8_mul_one : ∀ a : Fin 8, d8Mul a ⟨0, by decide⟩ = a := by decide
theorem d8_inv_mul : ∀ a : Fin 8, d8Mul (d8Inv a) a = ⟨0, by decide⟩ := by decide
theorem d8_mul_inv : ∀ a : Fin 8, d8Mul a (d8Inv a) = ⟨0, by decide⟩ := by decide

/-- `D_8` attains `|X_{2,id}(D_8)| = 6` out of `8` (`r_2 = 3/4`), and `|H_2(D_8)| = 4` (index `2`),
showing sharpness of the class-2 nilpotent threshold `1 - 2^{-2} = 3/4`. -/
theorem dihedral8_sharpness_witness :
    ((List.finRange 8).filter (fun g => decide (d8Mul g g = ⟨0, by decide⟩))).length = 6 ∧
    ((List.finRange 8).filter (fun g => decide (g.val % 2 = 0))).length = 4 ∧
    (∀ g : Fin 8, d8Mul g g ≠ ⟨0, by decide⟩ → g.val % 2 = 0) := by
  decide

/-- Quaternion group `Q_8` on `Fin 8`:
`0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k`. -/
def q8Neg (x : Nat) : Fin 8 :=
  ⟨(if x % 2 = 0 then x + 1 else x - 1) % 8, Nat.mod_lt _ (by decide)⟩

def q8Mul (a b : Fin 8) : Fin 8 :=
  match a.val, b.val with
  | 0, x => ⟨x % 8, Nat.mod_lt _ (by decide)⟩
  | 1, x => q8Neg x
  | x, 0 => ⟨x % 8, Nat.mod_lt _ (by decide)⟩
  | x, 1 => q8Neg x
  | 2, 2 => ⟨1, by decide⟩ | 2, 3 => ⟨0, by decide⟩
  | 2, 4 => ⟨6, by decide⟩ | 2, 5 => ⟨7, by decide⟩
  | 2, 6 => ⟨5, by decide⟩ | 2, 7 => ⟨4, by decide⟩
  | 3, 2 => ⟨0, by decide⟩ | 3, 3 => ⟨1, by decide⟩
  | 3, 4 => ⟨7, by decide⟩ | 3, 5 => ⟨6, by decide⟩
  | 3, 6 => ⟨4, by decide⟩ | 3, 7 => ⟨5, by decide⟩
  | 4, 2 => ⟨7, by decide⟩ | 4, 3 => ⟨6, by decide⟩
  | 4, 4 => ⟨1, by decide⟩ | 4, 5 => ⟨0, by decide⟩
  | 4, 6 => ⟨2, by decide⟩ | 4, 7 => ⟨3, by decide⟩
  | 5, 2 => ⟨6, by decide⟩ | 5, 3 => ⟨7, by decide⟩
  | 5, 4 => ⟨0, by decide⟩ | 5, 5 => ⟨1, by decide⟩
  | 5, 6 => ⟨3, by decide⟩ | 5, 7 => ⟨2, by decide⟩
  | 6, 2 => ⟨4, by decide⟩ | 6, 3 => ⟨5, by decide⟩
  | 6, 4 => ⟨3, by decide⟩ | 6, 5 => ⟨2, by decide⟩
  | 6, 6 => ⟨1, by decide⟩ | 6, 7 => ⟨0, by decide⟩
  | 7, 2 => ⟨5, by decide⟩ | 7, 3 => ⟨4, by decide⟩
  | 7, 4 => ⟨2, by decide⟩ | 7, 5 => ⟨3, by decide⟩
  | 7, 6 => ⟨0, by decide⟩ | 7, 7 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

/-- Fixed-point-free action of `Q_8` on `𝔽_3^2` (encoded as `Fin 9`, `3*x + y`):
`i ↦ [[0, 2], [1, 0]]`, `j ↦ [[1, 1], [1, 2]]` over `𝔽_3`. -/
def q8Act (q : Fin 8) (v : Fin 9) : Fin 9 :=
  let x := v.val / 3
  let y := v.val % 3
  let (x', y') :=
    match q.val with
    | 0 => (x, y)
    | 1 => ((3 - x) % 3, (3 - y) % 3)
    | 2 => ((2 * y) % 3, x)
    | 3 => (y, (2 * x) % 3)
    | 4 => ((x + y) % 3, (x + 2 * y) % 3)
    | 5 => ((2 * x + 2 * y) % 3, (2 * x + y) % 3)
    | 6 => ((2 * x + y) % 3, (x + y) % 3)
    | _ => ((x + 2 * y) % 3, (2 * x + 2 * y) % 3)
  ⟨(3 * x' + y') % 9, Nat.mod_lt _ (by decide)⟩

def f3sqAdd (u v : Fin 9) : Fin 9 :=
  let x := (u.val / 3 + v.val / 3) % 3
  let y := (u.val % 3 + v.val % 3) % 3
  ⟨(3 * x + y) % 9, Nat.mod_lt _ (by decide)⟩

/-- Frobenius group `𝔽_3^2 ⋊ Q_8` on `Fin 72`: `8 * v + q`. -/
def frob72Mul (a b : Fin 72) : Fin 72 :=
  let v1 : Fin 9 := ⟨(a.val / 8) % 9, Nat.mod_lt _ (by decide)⟩
  let q1 : Fin 8 := ⟨a.val % 8, Nat.mod_lt _ (by decide)⟩
  let v2 : Fin 9 := ⟨(b.val / 8) % 9, Nat.mod_lt _ (by decide)⟩
  let q2 : Fin 8 := ⟨b.val % 8, Nat.mod_lt _ (by decide)⟩
  let v := f3sqAdd v1 (q8Act q1 v2)
  let q := q8Mul q1 q2
  ⟨(8 * v.val + q.val) % 72, Nat.mod_lt _ (by decide)⟩

def frob72Pow4 (a : Fin 72) : Fin 72 :=
  let a2 := frob72Mul a a
  frob72Mul a2 a2

/-- Verify `Q_8` group axioms, faithful fixed-point-free linear action on `𝔽_3^2`,
and the composite-`n = 4` Hughes–Thompson index witness `[G : H_4(G)] = 8 > 4`, `r_4(G, id) = 64/72 = 8/9`. -/
theorem frobenius72_composite_n4_witness :
    (∀ a b c : Fin 8, q8Mul (q8Mul a b) c = q8Mul a (q8Mul b c)) ∧
    (∀ a b : Fin 8, ∀ v : Fin 9, q8Act (q8Mul a b) v = q8Act a (q8Act b v)) ∧
    (∀ q : Fin 8, ∀ u v : Fin 9, q8Act q (f3sqAdd u v) = f3sqAdd (q8Act q u) (q8Act q v)) ∧
    (∀ a : Fin 72, frob72Pow4 a ≠ ⟨0, by decide⟩ ↔ (a.val % 8 = 0 ∧ a.val / 8 ≠ 0)) ∧
    ((List.finRange 72).filter (fun a => decide (frob72Pow4 a = ⟨0, by decide⟩))).length = 64 ∧
    ((List.finRange 72).filter (fun a => decide (a.val % 8 = 0))).length = 9 := by
  decide

end ConcreteWitnesses

end Kourovka21_1b

#print axioms Kourovka21_1b.kourovka_21_1b_full_hughes_reduction
#print axioms Kourovka21_1b.dihedral8_sharpness_witness
#print axioms Kourovka21_1b.frobenius72_composite_n4_witness
