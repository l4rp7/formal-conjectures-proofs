/-
  DeVos's Choosability in Z_p Conjecture (Open Problem Garden, 2007):
  Unconditional Proof for n = 1 and n = 2 (All Primes p, All 0 <= k <= p - 2)

  Author:  Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Date:    2026-12-28
  License: MIT

  Source Problem:
    Matt DeVos, "A nowhere-zero point in a linear mapping" (The choosability in Z_p conjecture),
    Open Problem Garden, posted March 8, 2007:
    https://www.openproblemgarden.org/op/a_nowhere_zero_point_in_a_linear_mapping
    Conjecture: Every invertible n x n matrix A over Z_p (p prime) is (k + 2, p - k)-choosable
    for every k (0 <= k <= p - 2).

  Scope & Honesty Note:
    This file kernel-verifies the COMPLETE unconditional resolution of DeVos's conjecture
    for n = 1 (`devos_choosability_n1`) and n = 2 (`devos_choosability_n2`) for ALL primes p
    and ALL 0 <= k <= p - 2. The general case n >= 3 remains open (Permanent-Conjecture-hard;
    documented in the companion obstruction log).

  Proof Overview (n = 2):
    1. Duality (A <-> A^{-1}, k <-> p - 2 - k) reduces to 2 * k <= p - 2.
    2. Degenerate entries (a = 0, b = 0, c = 0, or d = 0) are resolved directly by two
       applications of the pigeonhole principle on Fin p.
    3. When a, b, c, d are all nonzero and 1 <= k with 2 * k <= p - 2:
       Assuming no solution exists on X1 x X2, the degree-2k polynomial
         P(x1, x2) = prod_{u in B1} (a*x1 + b*x2 - u) * prod_{v in B2} (c*x1 + d*x2 - v)
       vanishes on X1 x X2 (|X1| = |X2| = k + 2).
       By the two-variable Combinatorial Nullstellensatz (proved from scratch via polynomial
       division by prod_{u in X1} (x1 - u) and univariate root counting), both
       [x1^k x2^k] P = 0 and [x1^{k+1} x2^{k-1}] P = 0.
       Rescaling the top homogeneous part gives C_k = C_{k+1} = 0 for
       f(z) = (1 + z)^k * (1 + t*z)^k with t = (a*d)/(b*c) != 0 in F_p.
       The Legendre differential equation (1 + z)(1 + t*z) f'(z) = k(1 + t + 2*t*z) f(z)
       yields a 3-term recurrence propagating C_i = 0 for all k <= i <= 2k (since i+1 < p),
       contradicting C_{2k} = t^k != 0.

  Zero external dependencies (Pure Lean 4 core v4.33.1 only).
  Zero sorry, zero admit, zero native_decide, standard axioms only.
-/

namespace DeVosZpChoosability

/-- Primality of a natural number. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma proved from scratch by strong induction on `a`. -/
theorem prime_dvd_mul {p : Nat} (hp : IsPrime p) :
    ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases hpa : p ∣ a
    · exact Or.inl hpa
    · right
      have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
      let r := a % p
      have hr_lt : r < p := Nat.mod_lt a hp_pos
      have hr_pos : 0 < r := by
        cases Nat.eq_zero_or_pos r with
        | inl h0 => exact absurd (Nat.dvd_of_mod_eq_zero h0) hpa
        | inr hpos => exact hpos
      have hrb : p ∣ r * b := by
        have h1 : a = p * (a / p) + r := (Nat.div_add_mod a p).symm
        have h2 : a * b = p * ((a / p) * b) + r * b := by
          calc a * b = (p * (a / p) + r) * b := by rw [← h1]
            _ = p * (a / p) * b + r * b := by rw [Nat.add_mul]
            _ = p * ((a / p) * b) + r * b := by rw [Nat.mul_assoc]
        rw [h2] at hab
        exact (Nat.dvd_add_right (Nat.dvd_mul_right p ((a / p) * b))).mp hab
      let q := p / r
      let s := p % r
      have hs_lt_r : s < r := Nat.mod_lt p hr_pos
      have hs_lt_a : s < a := by
        have hra : r ≤ a := Nat.mod_le a p
        exact Nat.lt_of_lt_of_le hs_lt_r hra
      have hps : p = r * q + s := (Nat.div_add_mod p r).symm
      have hsb : p ∣ s * b := by
        have h1 : p * b = r * b * q + s * b := by
          calc p * b = (r * q + s) * b := by rw [hps]
            _ = r * q * b + s * b := by rw [Nat.add_mul]
            _ = r * b * q + s * b := by rw [Nat.mul_assoc, Nat.mul_comm q b, ← Nat.mul_assoc]
        have hpb : p ∣ p * b := Nat.dvd_mul_right p b
        rw [h1] at hpb
        exact (Nat.dvd_add_right ((Nat.dvd_trans hrb (Nat.dvd_mul_right (r * b) q)))).mp hpb
      have hres := ih s hs_lt_a b hsb
      cases hres with
      | inr hpb => exact hpb
      | inl hps_dvd =>
        have hs_lt_p : s < p := Nat.lt_trans hs_lt_r hr_lt
        have hs0 : s = 0 := Nat.eq_zero_of_dvd_of_lt hps_dvd hs_lt_p
        have hr_dvd_p : r ∣ p := Nat.dvd_of_mod_eq_zero hs0
        cases hp.2 r hr_dvd_p with
        | inl hr1 =>
          rw [hr1, Nat.one_mul] at hrb
          exact hrb
        | inr hrp => exact absurd hrp (Nat.ne_of_lt hr_lt)

/-! ## Field Arithmetic on `Fp p := Fin p` -/

abbrev Fp (p : Nat) := Fin p

def fZero {p : Nat} (hp : 0 < p) : Fp p := ⟨0, hp⟩
def fOne {p : Nat} (hp : 1 < p) : Fp p := ⟨1, hp⟩
def fOfNat {p : Nat} (hp : 0 < p) (n : Nat) : Fp p := ⟨n % p, Nat.mod_lt n hp⟩
def fAdd {p : Nat} (hp : 0 < p) (x y : Fp p) : Fp p := ⟨(x.val + y.val) % p, Nat.mod_lt _ hp⟩
def fMul {p : Nat} (hp : 0 < p) (x y : Fp p) : Fp p := ⟨(x.val * y.val) % p, Nat.mod_lt _ hp⟩
def fNeg {p : Nat} (hp : 0 < p) (x : Fp p) : Fp p := ⟨(p - x.val) % p, Nat.mod_lt _ hp⟩
def fSub {p : Nat} (hp : 0 < p) (x y : Fp p) : Fp p := fAdd hp x (fNeg hp y)

def fPow {p : Nat} (hp : 1 < p) (x : Fp p) : Nat → Fp p
  | 0 => fOne hp
  | n + 1 => fMul (Nat.lt_trans (by decide) hp) (fPow hp x n) x

/-! ## Basic Ring Lemmas for `Fp p` -/

section FpAlgebra
variable {p : Nat} (hp : IsPrime p)

private theorem hp0 {p : Nat} (hp : IsPrime p) : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
private theorem hp1 {p : Nat} (hp : IsPrime p) : 1 < p := Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1

private theorem fp_ext {x y : Fp p} (h : x.val = y.val) : x = y := Fin.ext h

private theorem fAdd_comm (x y : Fp p) : fAdd (hp0 hp) x y = fAdd (hp0 hp) y x := by
  apply fp_ext; simp [fAdd, Nat.add_comm]

private theorem fAdd_assoc (x y z : Fp p) :
    fAdd (hp0 hp) (fAdd (hp0 hp) x y) z = fAdd (hp0 hp) x (fAdd (hp0 hp) y z) := by
  apply fp_ext; simp [fAdd, Nat.add_assoc]

private theorem fAdd_zero (x : Fp p) : fAdd (hp0 hp) x (fZero (hp0 hp)) = x := by
  apply fp_ext; simp [fAdd, fZero, Nat.mod_eq_of_lt x.isLt]

private theorem fZero_add (x : Fp p) : fAdd (hp0 hp) (fZero (hp0 hp)) x = x := by
  rw [fAdd_comm hp, fAdd_zero hp]

private theorem fAdd_neg (x : Fp p) : fAdd (hp0 hp) x (fNeg (hp0 hp) x) = fZero (hp0 hp) := by
  apply fp_ext
  simp only [fAdd, fNeg, fZero]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hle : x.val ≤ p := Nat.le_of_lt x.isLt
  rw [Nat.add_sub_of_le hle, Nat.mod_self]

private theorem fNeg_add (x : Fp p) : fAdd (hp0 hp) (fNeg (hp0 hp) x) x = fZero (hp0 hp) := by
  rw [fAdd_comm hp, fAdd_neg hp]

private theorem fSub_self (x : Fp p) : fSub (hp0 hp) x x = fZero (hp0 hp) := fAdd_neg hp x

private theorem fSub_eq_zero {x y : Fp p} : fSub (hp0 hp) x y = fZero (hp0 hp) ↔ x = y := by
  constructor
  · intro h
    have h1 : fAdd (hp0 hp) (fSub (hp0 hp) x y) y = fAdd (hp0 hp) (fZero (hp0 hp)) y := by rw [h]
    rw [fSub, fAdd_assoc hp, fNeg_add hp, fAdd_zero hp, fZero_add hp] at h1
    exact h1
  · intro h; rw [h]; exact fSub_self hp y

private theorem fMul_comm (x y : Fp p) : fMul (hp0 hp) x y = fMul (hp0 hp) y x := by
  apply fp_ext; simp [fMul, Nat.mul_comm]

private theorem fMul_assoc (x y z : Fp p) :
    fMul (hp0 hp) (fMul (hp0 hp) x y) z = fMul (hp0 hp) x (fMul (hp0 hp) y z) := by
  apply fp_ext
  simp only [fMul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem fMul_one (x : Fp p) : fMul (hp0 hp) x (fOne (hp1 hp)) = x := by
  apply fp_ext; simp [fMul, fOne, Nat.mod_eq_of_lt x.isLt]

private theorem fOne_mul (x : Fp p) : fMul (hp0 hp) (fOne (hp1 hp)) x = x := by
  rw [fMul_comm hp, fMul_one hp]

private theorem fMul_zero (x : Fp p) : fMul (hp0 hp) x (fZero (hp0 hp)) = fZero (hp0 hp) := by
  apply fp_ext; simp [fMul, fZero]

private theorem fZero_mul (x : Fp p) : fMul (hp0 hp) (fZero (hp0 hp)) x = fZero (hp0 hp) := by
  rw [fMul_comm hp, fMul_zero hp]

private theorem fMul_add (x y z : Fp p) :
    fMul (hp0 hp) x (fAdd (hp0 hp) y z) = fAdd (hp0 hp) (fMul (hp0 hp) x y) (fMul (hp0 hp) x z) := by
  apply fp_ext
  simp only [fMul, fAdd]
  rw [Nat.mul_mod_mod, Nat.mul_add]
  conv => rhs; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem fAdd_mul (x y z : Fp p) :
    fMul (hp0 hp) (fAdd (hp0 hp) x y) z = fAdd (hp0 hp) (fMul (hp0 hp) x z) (fMul (hp0 hp) y z) := by
  rw [fMul_comm hp, fMul_add hp, fMul_comm hp z x, fMul_comm hp z y]

private theorem fNeg_mul (x y : Fp p) :
    fMul (hp0 hp) (fNeg (hp0 hp) x) y = fNeg (hp0 hp) (fMul (hp0 hp) x y) := by
  have h : fAdd (hp0 hp) (fMul (hp0 hp) x y) (fMul (hp0 hp) (fNeg (hp0 hp) x) y) = fZero (hp0 hp) := by
    rw [← fAdd_mul hp, fAdd_neg hp, fZero_mul hp]
  have h2 := congrArg (fAdd (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) x y))) h
  rw [← fAdd_assoc hp, fNeg_add hp, fZero_add hp, fAdd_zero hp] at h2
  exact h2

private theorem fMul_neg (x y : Fp p) :
    fMul (hp0 hp) x (fNeg (hp0 hp) y) = fNeg (hp0 hp) (fMul (hp0 hp) x y) := by
  rw [fMul_comm hp, fNeg_mul hp, fMul_comm hp]

private theorem fMul_sub (x y z : Fp p) :
    fMul (hp0 hp) x (fSub (hp0 hp) y z) = fSub (hp0 hp) (fMul (hp0 hp) x y) (fMul (hp0 hp) x z) := by
  simp only [fSub]
  rw [fMul_add hp, fMul_neg hp]

private theorem fSub_mul (x y z : Fp p) :
    fMul (hp0 hp) (fSub (hp0 hp) x y) z = fSub (hp0 hp) (fMul (hp0 hp) x z) (fMul (hp0 hp) y z) := by
  simp only [fSub]
  rw [fAdd_mul hp, fNeg_mul hp]

private theorem fAdd_sub_cancel (x y : Fp p) :
    fAdd (hp0 hp) (fSub (hp0 hp) x y) y = x := by
  rw [fSub, fAdd_assoc hp, fNeg_add hp, fAdd_zero hp]

private theorem fOfNat_zero : fOfNat (hp0 hp) 0 = fZero (hp0 hp) := by
  apply fp_ext; simp [fOfNat, fZero]

private theorem fOfNat_one : fOfNat (hp0 hp) 1 = fOne (hp1 hp) := by
  apply fp_ext; simp [fOfNat, fOne, Nat.mod_eq_of_lt (hp1 hp)]

private theorem fOfNat_add (m n : Nat) :
    fOfNat (hp0 hp) (m + n) = fAdd (hp0 hp) (fOfNat (hp0 hp) m) (fOfNat (hp0 hp) n) := by
  apply fp_ext; simp [fOfNat, fAdd, Nat.add_mod]

private theorem fOfNat_mul (m n : Nat) :
    fOfNat (hp0 hp) (m * n) = fMul (hp0 hp) (fOfNat (hp0 hp) m) (fOfNat (hp0 hp) n) := by
  apply fp_ext; simp [fOfNat, fMul, Nat.mul_mod]

private theorem fMul_eq_zero {x y : Fp p} (h : fMul (hp0 hp) x y = fZero (hp0 hp)) :
    x = fZero (hp0 hp) ∨ y = fZero (hp0 hp) := by
  have hval : (x.val * y.val) % p = 0 := congrArg Fin.val h
  have hdvd : p ∣ x.val * y.val := Nat.dvd_of_mod_eq_zero hval
  cases prime_dvd_mul hp x.val y.val hdvd with
  | inl hx => exact Or.inl (fp_ext (Nat.eq_zero_of_dvd_of_lt hx x.isLt))
  | inr hy => exact Or.inr (fp_ext (Nat.eq_zero_of_dvd_of_lt hy y.isLt))

private theorem fPow_ne_zero {x : Fp p} (hx : x ≠ fZero (hp0 hp)) (n : Nat) :
    fPow (hp1 hp) x n ≠ fZero (hp0 hp) := by
  induction n with
  | zero =>
    intro h
    have hv : (1 : Nat) = 0 := congrArg Fin.val h
    omega
  | succ n ih =>
    intro h
    cases fMul_eq_zero hp h with
    | inl h1 => exact ih h1
    | inr h2 => exact hx h2

private theorem fMul_left_inj {a : Fp p} (ha : a ≠ fZero (hp0 hp)) {x y : Fp p}
    (h : fMul (hp0 hp) a x = fMul (hp0 hp) a y) : x = y := by
  have hsub : fMul (hp0 hp) a (fSub (hp0 hp) x y) = fZero (hp0 hp) := by
    rw [fMul_sub hp, h, fSub_self hp]
  cases fMul_eq_zero hp hsub with
  | inl h0 => exact absurd h0 ha
  | inr hxy => exact (fSub_eq_zero hp).mp hxy

/-! ## Finite Pigeonhole on Lists of `Fin p` -/

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l2 hnd hsub
    have ha_in : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_not_t (h ▸ hx)
      exact List.mem_erase_of_ne hxa |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen := ih hnd_t hsub_t
    have herase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha_in]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_append_overlap {α : Type} [DecidableEq α]
    {l1 l2 U : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hs1 : ∀ x ∈ l1, x ∈ U) (hs2 : ∀ x ∈ l2, x ∈ U)
    (hgt : U.length < l1.length + l2.length) :
    ∃ x, x ∈ l1 ∧ x ∈ l2 := by
  apply Classical.byContradiction
  intro hno
  have hdisj : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y := fun x hx1 y hy2 hxy => hno ⟨x, hx1, hxy ▸ hy2⟩
  have hnd : (l1 ++ l2).Nodup := List.nodup_append.mpr ⟨h1, h2, hdisj⟩
  have hsub : ∀ x ∈ l1 ++ l2, x ∈ U := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => exact hs1 x h
    | inr h => exact hs2 x h
  have hle := nodup_length_le_of_subset hnd hsub
  rw [List.length_append] at hle
  omega

private theorem nodup_length_eq_mem_all {α : Type} [DecidableEq α]
    {l U : List α} (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ U) (heq : l.length = U.length) :
    ∀ u ∈ U, u ∈ l := by
  intro u hu
  apply Classical.byContradiction
  intro hnot
  have hnd' : (u :: l).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hsub' : ∀ x ∈ u :: l, x ∈ U := by
    intro x hx
    cases List.mem_cons.mp hx with
    | inl h => exact h ▸ hu
    | inr h => exact hsub x h
  have hle := nodup_length_le_of_subset hnd' hsub'
  simp only [List.length_cons] at hle
  omega

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.map_cons, List.nodup_cons]
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    refine ⟨?_, nodup_map_of_inj hf ht⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    exact ha (hf x a hfx ▸ hx)

private theorem getD_eq_default_of_le {α : Type} :
    ∀ (l : List α) (d : α) {i : Nat}, l.length ≤ i → l.getD i d = d
  | [], _, _, _ => rfl
  | _ :: t, d, 0, h => by simp at h
  | _ :: t, d, i + 1, h => by
    simp only [List.length_cons] at h
    exact getD_eq_default_of_le t d (Nat.le_of_succ_le_succ h)

private theorem getD_eq_getElem_of_lt {α : Type} :
    ∀ (l : List α) (d : α) {i : Nat} (h : i < l.length), l.getD i d = l[i]
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: t, d, i + 1, h => by
    exact getD_eq_getElem_of_lt t d (Nat.lt_of_succ_lt_succ h)

private def allFin (p : Nat) : List (Fin p) := List.finRange p

private theorem mem_allFin {p : Nat} (x : Fin p) : x ∈ allFin p := List.mem_finRange x
private theorem length_allFin (p : Nat) : (allFin p).length = p := List.length_finRange

private theorem exists_inv {a : Fp p} (ha : a ≠ fZero (hp0 hp)) :
    ∃ b : Fp p, fMul (hp0 hp) a b = fOne (hp1 hp) := by
  let U := allFin p
  let L := U.map (fMul (hp0 hp) a)
  have hndU : U.Nodup := List.nodup_finRange p
  have hndL : L.Nodup := nodup_map_of_inj (fun _ _ h => fMul_left_inj hp ha h) hndU
  have hlen : L.length = U.length := List.length_map ..
  have hmem : fOne (hp1 hp) ∈ L :=
    nodup_length_eq_mem_all hndL (fun x _ => mem_allFin x) hlen (fOne (hp1 hp)) (mem_allFin _)
  rcases List.mem_map.mp hmem with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

private noncomputable def fInv (a : Fp p) : Fp p :=
  if h : a ≠ fZero (hp0 hp) then Classical.choose (exists_inv hp h) else fZero (hp0 hp)

private theorem fMul_fInv {a : Fp p} (ha : a ≠ fZero (hp0 hp)) :
    fMul (hp0 hp) a (fInv hp a) = fOne (hp1 hp) := by
  unfold fInv
  rw [dif_pos ha]
  exact Classical.choose_spec (exists_inv hp ha)

private theorem fInv_fMul {a : Fp p} (ha : a ≠ fZero (hp0 hp)) :
    fMul (hp0 hp) (fInv hp a) a = fOne (hp1 hp) := by
  rw [fMul_comm hp]; exact fMul_fInv hp ha

private theorem fInv_ne_zero {a : Fp p} (ha : a ≠ fZero (hp0 hp)) :
    fInv hp a ≠ fZero (hp0 hp) := by
  intro h
  have h1 := fMul_fInv hp ha
  rw [h, fMul_zero hp] at h1
  have hv : (0 : Nat) = 1 := congrArg Fin.val h1
  omega

/-- Affine pigeonhole: if `a != 0` and `|X| + |Y| > p`, then there is `x in X` with `a*x + c in Y`. -/
private theorem affine_pigeonhole {a c : Fp p} (ha : a ≠ fZero (hp0 hp))
    {X Y : List (Fp p)} (hX : X.Nodup) (hY : Y.Nodup) (hgt : p < X.length + Y.length) :
    ∃ x ∈ X, fAdd (hp0 hp) (fMul (hp0 hp) a x) c ∈ Y := by
  let f : Fp p → Fp p := fun x => fAdd (hp0 hp) (fMul (hp0 hp) a x) c
  have hf_inj : ∀ x y, f x = f y → x = y := by
    intro x y hxy
    have h1 : fSub (hp0 hp) (f x) c = fSub (hp0 hp) (f y) c := by rw [hxy]
    have hcancel : ∀ u, fSub (hp0 hp) (fAdd (hp0 hp) u c) c = u := by
      intro u; rw [fSub, fAdd_assoc hp, fAdd_neg hp, fAdd_zero hp]
    rw [hcancel, hcancel] at h1
    exact fMul_left_inj hp ha h1
  have hndM : (X.map f).Nodup := nodup_map_of_inj hf_inj hX
  have hgt' : (allFin p).length < (X.map f).length + Y.length := by
    rw [length_allFin, List.length_map]; exact hgt
  rcases nodup_append_overlap hndM hY (fun z _ => mem_allFin z) (fun z _ => mem_allFin z) hgt'
    with ⟨z, hzM, hzY⟩
  rcases List.mem_map.mp hzM with ⟨x, hxX, hfx⟩
  exact ⟨x, hxX, by change f x ∈ Y; rw [hfx]; exact hzY⟩

/-! ## Univariate Polynomials over `Fp p` -/

abbrev Poly (p : Nat) := List (Fp p)

private def pCoeff (P : Poly p) (i : Nat) : Fp p :=
  P.getD i (fZero (hp0 hp))

private def pEval (P : Poly p) (x : Fp p) : Fp p :=
  match P with
  | [] => fZero (hp0 hp)
  | c :: rest => fAdd (hp0 hp) c (fMul (hp0 hp) x (pEval rest x))

private def pAdd : Poly p → Poly p → Poly p
  | [], Q => Q
  | P, [] => P
  | a :: P, b :: Q => fAdd (hp0 hp) a b :: pAdd P Q

private def pScale (c : Fp p) (P : Poly p) : Poly p :=
  P.map (fMul (hp0 hp) c)

private def pMul : Poly p → Poly p → Poly p
  | [], _ => []
  | a :: P, Q => pAdd hp (pScale hp a Q) (fZero (hp0 hp) :: pMul P Q)

private def pDerivAux (k : Nat) : Poly p → Poly p
  | [] => []
  | c :: rest => fMul (hp0 hp) (fOfNat (hp0 hp) k) c :: pDerivAux (k + 1) rest

private def pDeriv : Poly p → Poly p
  | [] => []
  | _ :: rest => pDerivAux hp 1 rest

private theorem pCoeff_nil (i : Nat) : pCoeff hp [] i = fZero (hp0 hp) := rfl

private theorem pCoeff_cons_zero (a : Fp p) (P : Poly p) : pCoeff hp (a :: P) 0 = a := rfl

private theorem pCoeff_cons_succ (a : Fp p) (P : Poly p) (i : Nat) :
    pCoeff hp (a :: P) (i + 1) = pCoeff hp P i := rfl

private theorem pCoeff_ge_len {P : Poly p} {i : Nat} (h : P.length ≤ i) :
    pCoeff hp P i = fZero (hp0 hp) := by
  unfold pCoeff
  exact getD_eq_default_of_le P (fZero (hp0 hp)) h

private theorem pCoeff_add (P Q : Poly p) (i : Nat) :
    pCoeff hp (pAdd hp P Q) i = fAdd (hp0 hp) (pCoeff hp P i) (pCoeff hp Q i) := by
  induction P generalizing Q i with
  | nil => simp [pAdd, pCoeff_nil, fZero_add hp]
  | cons a P ih =>
    cases Q with
    | nil => simp [pAdd, pCoeff_nil, fAdd_zero hp]
    | cons b Q =>
      cases i with
      | zero => rfl
      | succ i => exact ih Q i

private theorem pCoeff_scale (c : Fp p) (P : Poly p) (i : Nat) :
    pCoeff hp (pScale hp c P) i = fMul (hp0 hp) c (pCoeff hp P i) := by
  induction P generalizing i with
  | nil => simp [pScale, pCoeff_nil, fMul_zero hp]
  | cons a P ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem pEval_add (P Q : Poly p) (x : Fp p) :
    pEval hp (pAdd hp P Q) x = fAdd (hp0 hp) (pEval hp P x) (pEval hp Q x) := by
  induction P generalizing Q with
  | nil => simp [pAdd, pEval, fZero_add hp]
  | cons a P ih =>
    cases Q with
    | nil => simp [pAdd, pEval, fAdd_zero hp]
    | cons b Q =>
      simp only [pAdd, pEval, ih]
      rw [fMul_add hp, fAdd_assoc hp, fAdd_assoc hp]
      congr 1
      rw [← fAdd_assoc hp, fAdd_comm hp b, fAdd_assoc hp]

private theorem pEval_scale (c : Fp p) (P : Poly p) (x : Fp p) :
    pEval hp (pScale hp c P) x = fMul (hp0 hp) c (pEval hp P x) := by
  induction P with
  | nil => simp [pScale, pEval, fMul_zero hp]
  | cons a P ih =>
    change fAdd (hp0 hp) (fMul (hp0 hp) c a) (fMul (hp0 hp) x (pEval hp (pScale hp c P) x)) =
           fMul (hp0 hp) c (fAdd (hp0 hp) a (fMul (hp0 hp) x (pEval hp P x)))
    rw [ih, fMul_add hp]
    congr 1
    rw [← fMul_assoc hp, fMul_comm hp x c, fMul_assoc hp]

private theorem pEval_mul (P Q : Poly p) (x : Fp p) :
    pEval hp (pMul hp P Q) x = fMul (hp0 hp) (pEval hp P x) (pEval hp Q x) := by
  induction P with
  | nil => simp [pMul, pEval, fZero_mul hp]
  | cons a P ih =>
    simp only [pMul, pEval_add hp, pEval_scale hp, pEval, fZero_add hp, ih]
    rw [fAdd_mul hp, fMul_assoc hp]

/-- Ruffini's synthetic division by `(X - r)`:
    `P = (X - r) * Q + eval P r` with `Q.length < P.length` (when `P != []`). -/
private def pDivLinear (r : Fp p) : Poly p → Poly p
  | [] => []
  | [_] => []
  | _ :: b :: rest =>
    let Q := pDivLinear r (b :: rest)
    pEval hp (b :: rest) r :: Q

private theorem pDivLinear_len (r : Fp p) : ∀ P : Poly p, (pDivLinear hp r P).length = P.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [pDivLinear, List.length_cons]
    have ih := pDivLinear_len r (b :: rest)
    simp only [List.length_cons] at ih
    omega

private theorem pDivLinear_eval (r : Fp p) (P : Poly p) (x : Fp p) :
    pEval hp P x =
      fAdd (hp0 hp)
        (fMul (hp0 hp) (fSub (hp0 hp) x r) (pEval hp (pDivLinear hp r P) x))
        (pEval hp P r) := by
  induction P with
  | nil => simp [pDivLinear, pEval, fMul_zero hp, fAdd_zero hp]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [pDivLinear, pEval, fMul_zero hp, fAdd_zero hp, fZero_add hp]
    | cons b tail =>
      change fAdd (hp0 hp) a (fMul (hp0 hp) x (pEval hp (b :: tail) x)) =
             fAdd (hp0 hp)
               (fMul (hp0 hp) (fSub (hp0 hp) x r)
                 (fAdd (hp0 hp) (pEval hp (b :: tail) r) (fMul (hp0 hp) x (pEval hp (pDivLinear hp r (b :: tail)) x))))
               (fAdd (hp0 hp) a (fMul (hp0 hp) r (pEval hp (b :: tail) r)))
      have hstep := ih
      -- hstep: eval (b::tail) x = (x - r) * eval Q x + eval (b::tail) r
      let E := pEval hp (b :: tail) r
      let Q := pEval hp (pDivLinear hp r (b :: tail)) x
      rw [hstep]
      -- LHS: a + x * ((x - r) * Q + E)
      -- RHS: (x - r) * (E + x * Q) + (a + r * E)
      have h1 : fMul (hp0 hp) x (fAdd (hp0 hp) (fMul (hp0 hp) (fSub (hp0 hp) x r) Q) E) =
                fAdd (hp0 hp) (fMul (hp0 hp) (fSub (hp0 hp) x r) (fMul (hp0 hp) x Q))
                              (fMul (hp0 hp) x E) := by
        rw [fMul_add hp, ← fMul_assoc hp, fMul_comm hp x (fSub (hp0 hp) x r), fMul_assoc hp]
      rw [h1]
      have h2 : fMul (hp0 hp) (fSub (hp0 hp) x r) (fAdd (hp0 hp) E (fMul (hp0 hp) x Q)) =
                fAdd (hp0 hp) (fMul (hp0 hp) (fSub (hp0 hp) x r) E)
                              (fMul (hp0 hp) (fSub (hp0 hp) x r) (fMul (hp0 hp) x Q)) :=
        fMul_add hp ..
      rw [h2]
      have h3 : fAdd (hp0 hp) (fMul (hp0 hp) (fSub (hp0 hp) x r) E) (fMul (hp0 hp) r E) =
                fMul (hp0 hp) x E := by
        rw [← fAdd_mul hp, fAdd_sub_cancel hp]
      -- Now rearrange RHS using AC of fAdd
      calc fAdd (hp0 hp) a (fAdd (hp0 hp) (fMul (hp0 hp) (fSub (hp0 hp) x r) (fMul (hp0 hp) x Q)) (fMul (hp0 hp) x E))
        _ = fAdd (hp0 hp) a (fAdd (hp0 hp) (fMul (hp0 hp) (fSub (hp0 hp) x r) (fMul (hp0 hp) x Q))
              (fAdd (hp0 hp) (fMul (hp0 hp) (fSub (hp0 hp) x r) E) (fMul (hp0 hp) r E))) := by rw [h3]
        _ = fAdd (hp0 hp) (fAdd (hp0 hp) (fMul (hp0 hp) (fSub (hp0 hp) x r) E)
              (fMul (hp0 hp) (fSub (hp0 hp) x r) (fMul (hp0 hp) x Q)))
              (fAdd (hp0 hp) a (fMul (hp0 hp) r E)) := by
            -- Simple AC rearrangement
            let u := fMul (hp0 hp) (fSub (hp0 hp) x r) (fMul (hp0 hp) x Q)
            let v := fMul (hp0 hp) (fSub (hp0 hp) x r) E
            let w := fMul (hp0 hp) r E
            rw [fAdd_comm hp v u, fAdd_assoc hp u v, ← fAdd_assoc hp v a w,
                fAdd_comm hp v a, fAdd_assoc hp a v w, ← fAdd_assoc hp u a,
                fAdd_comm hp u a, fAdd_assoc hp a u]

private theorem pDivLinear_zero_iff (r : Fp p) (P : Poly p)
    (hr : pEval hp P r = fZero (hp0 hp))
    (hQ : ∀ i, pCoeff hp (pDivLinear hp r P) i = fZero (hp0 hp)) :
    ∀ i, pCoeff hp P i = fZero (hp0 hp) := by
  induction P with
  | nil => intro i; rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro i
      cases i with
      | zero =>
        simp only [pEval, fMul_zero hp, fAdd_zero hp] at hr
        exact hr
      | succ i => rfl
    | cons b tail =>
      have hE0 : pEval hp (b :: tail) r = fZero (hp0 hp) := by
        have h0 := hQ 0
        exact h0
      have hQt : ∀ i, pCoeff hp (pDivLinear hp r (b :: tail)) i = fZero (hp0 hp) := by
        intro i; exact hQ (i + 1)
      have hrest0 := ih hE0 hQt
      have ha0 : a = fZero (hp0 hp) := by
        change fAdd (hp0 hp) a (fMul (hp0 hp) r (pEval hp (b :: tail) r)) = fZero (hp0 hp) at hr
        rw [hE0, fMul_zero hp, fAdd_zero hp] at hr
        exact hr
      intro i
      cases i with
      | zero => exact ha0
      | succ i => exact hrest0 i

/-- Univariate root counting: a polynomial of length `<= S.length` vanishing on a `Nodup` list `S`
    has all coefficients zero. -/
private theorem poly_vanish_eq_zero :
    ∀ (S : List (Fp p)) (P : Poly p),
      S.Nodup → P.length ≤ S.length → (∀ x ∈ S, pEval hp P x = fZero (hp0 hp)) →
      ∀ i, pCoeff hp P i = fZero (hp0 hp) := by
  intro S
  induction S with
  | nil =>
    intro P _ hlen _ i
    cases P with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons r S ih =>
    intro P hnd hlen hvan
    have hr_not : r ∉ S := (List.nodup_cons.mp hnd).1
    have hndS : S.Nodup := (List.nodup_cons.mp hnd).2
    have hPr : pEval hp P r = fZero (hp0 hp) := hvan r (List.mem_cons_self ..)
    have hQlen : (pDivLinear hp r P).length ≤ S.length := by
      rw [pDivLinear_len hp]; simp at hlen; omega
    have hQvan : ∀ x ∈ S, pEval hp (pDivLinear hp r P) x = fZero (hp0 hp) := by
      intro x hx
      have hPx := hvan x (List.mem_cons_of_mem r hx)
      have hdiv := pDivLinear_eval hp r P x
      rw [hPx, hPr, fAdd_zero hp] at hdiv
      have hxr : fSub (hp0 hp) x r ≠ fZero (hp0 hp) := by
        intro h0
        have heq := (fSub_eq_zero hp).mp h0
        exact hr_not (heq ▸ hx)
      cases fMul_eq_zero hp hdiv.symm with
      | inl h0 => exact absurd h0 hxr
      | inr hQ0 => exact hQ0
    exact pDivLinear_zero_iff hp r P hPr (ih (pDivLinear hp r P) hndS hQlen hQvan)

/-! ## Derivative and Legendre ODE for `f(z) = (1 + z)^k * (1 + t*z)^k` -/

private theorem pCoeff_derivAux (k : Nat) (P : Poly p) (i : Nat) :
    pCoeff hp (pDerivAux hp k P) i = fMul (hp0 hp) (fOfNat (hp0 hp) (k + i)) (pCoeff hp P i) := by
  induction P generalizing k i with
  | nil => simp [pDerivAux, pCoeff_nil, fMul_zero hp]
  | cons c rest ih =>
    cases i with
    | zero => simp [pDerivAux, pCoeff_cons_zero]
    | succ i =>
      simp only [pDerivAux, pCoeff_cons_succ]
      rw [ih (k + 1) i]
      have hki : k + 1 + i = k + (i + 1) := by omega
      rw [hki]

private theorem pCoeff_deriv (P : Poly p) (i : Nat) :
    pCoeff hp (pDeriv hp P) i = fMul (hp0 hp) (fOfNat (hp0 hp) (i + 1)) (pCoeff hp P (i + 1)) := by
  cases P with
  | nil => simp [pDeriv, pCoeff_nil, fMul_zero hp]
  | cons c rest =>
    simp only [pDeriv, pCoeff_cons_succ]
    rw [pCoeff_derivAux hp 1 rest i]
    have h1 : 1 + i = i + 1 := Nat.add_comm 1 i
    rw [h1]

/-- Multiplication by `(a + b * X)`. -/
private def pMulLin (a b : Fp p) (P : Poly p) : Poly p :=
  pAdd hp (pScale hp a P) (fZero (hp0 hp) :: pScale hp b P)

private theorem pCoeff_mulLin_zero (a b : Fp p) (P : Poly p) :
    pCoeff hp (pMulLin hp a b P) 0 = fMul (hp0 hp) a (pCoeff hp P 0) := by
  simp [pMulLin, pCoeff_add hp, pCoeff_scale hp, pCoeff_cons_zero, fAdd_zero hp]

private theorem pCoeff_mulLin_succ (a b : Fp p) (P : Poly p) (i : Nat) :
    pCoeff hp (pMulLin hp a b P) (i + 1) =
      fAdd (hp0 hp) (fMul (hp0 hp) a (pCoeff hp P (i + 1))) (fMul (hp0 hp) b (pCoeff hp P i)) := by
  simp [pMulLin, pCoeff_add hp, pCoeff_scale hp, pCoeff_cons_succ]

private theorem pMulLin_len (a b : Fp p) (P : Poly p) :
    (pMulLin hp a b P).length ≤ P.length + 1 := by
  have hadd_len : ∀ A B : Poly p, (pAdd hp A B).length ≤ max A.length B.length := by
    intro A
    induction A with
    | nil => intro B; simp [pAdd]
    | cons x A ih =>
      intro B
      cases B with
      | nil => simp [pAdd]
      | cons y B =>
        simp only [pAdd, List.length_cons]
        have := ih B; omega
  have h1 := hadd_len (pScale hp a P) (fZero (hp0 hp) :: pScale hp b P)
  simp only [pScale, List.length_cons, List.length_map] at h1
  show (pAdd hp (pScale hp a P) (fZero (hp0 hp) :: pScale hp b P)).length ≤ P.length + 1
  simp only [pScale] at *
  omega

/-- Product rule for `pMulLin a b P`:
    `deriv ((a + b X) * P) = b * P + (a + b X) * deriv P` (coefficientwise). -/
private theorem pCoeff_deriv_mulLin (a b : Fp p) (P : Poly p) (i : Nat) :
    pCoeff hp (pDeriv hp (pMulLin hp a b P)) i =
      fAdd (hp0 hp) (fMul (hp0 hp) b (pCoeff hp P i))
                    (pCoeff hp (pMulLin hp a b (pDeriv hp P)) i) := by
  rw [pCoeff_deriv hp, pCoeff_mulLin_succ hp]
  cases i with
  | zero =>
    rw [pCoeff_mulLin_zero hp, pCoeff_deriv hp]
    simp only [Nat.zero_add, fOfNat_one hp, fOne_mul hp]
    exact fAdd_comm hp _ _
  | succ j =>
    rw [pCoeff_mulLin_succ hp, pCoeff_deriv hp, pCoeff_deriv hp]
    -- LHS: (j + 2) * (a * P_{j+2} + b * P_{j+1})
    -- RHS: b * P_{j+1} + (a * (j + 2) * P_{j+2} + b * (j + 1) * P_{j+1})
    rw [fMul_add hp]
    have h1 : fMul (hp0 hp) (fOfNat (hp0 hp) (j + 1 + 1)) (fMul (hp0 hp) a (pCoeff hp P (j + 1 + 1))) =
              fMul (hp0 hp) a (fMul (hp0 hp) (fOfNat (hp0 hp) (j + 1 + 1)) (pCoeff hp P (j + 1 + 1))) := by
      rw [← fMul_assoc hp, fMul_comm hp _ a, fMul_assoc hp]
    have h2 : fMul (hp0 hp) (fOfNat (hp0 hp) (j + 1 + 1)) (fMul (hp0 hp) b (pCoeff hp P (j + 1))) =
              fAdd (hp0 hp) (fMul (hp0 hp) b (pCoeff hp P (j + 1)))
                            (fMul (hp0 hp) b (fMul (hp0 hp) (fOfNat (hp0 hp) (j + 1)) (pCoeff hp P (j + 1)))) := by
      rw [fOfNat_add hp (j + 1) 1, fOfNat_one hp, fAdd_mul hp, fOne_mul hp, fAdd_comm hp]
      congr 1
      rw [← fMul_assoc hp, fMul_comm hp _ b, fMul_assoc hp]
    rw [h1, h2]
    let A := fMul (hp0 hp) a (fMul (hp0 hp) (fOfNat (hp0 hp) (j + 1 + 1)) (pCoeff hp P (j + 1 + 1)))
    let B := fMul (hp0 hp) b (pCoeff hp P (j + 1))
    let C := fMul (hp0 hp) b (fMul (hp0 hp) (fOfNat (hp0 hp) (j + 1)) (pCoeff hp P (j + 1)))
    rw [fAdd_comm hp A (fAdd (hp0 hp) B C), fAdd_assoc hp B C A, fAdd_comm hp C A]

/-- `legPoly k t = (1 + X)^k * (1 + t*X)^k`. -/
private def legPoly (t : Fp p) : Nat → Poly p
  | 0 => [fOne (hp1 hp)]
  | k + 1 => pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
              (pMulLin hp (fOne (hp1 hp)) t (legPoly t k))

private theorem legPoly_len (t : Fp p) (k : Nat) :
    (legPoly hp t k).length ≤ 2 * k + 1 := by
  induction k with
  | zero => simp [legPoly]
  | succ k ih =>
    simp only [legPoly]
    have h1 := pMulLin_len hp (fOne (hp1 hp)) (fOne (hp1 hp))
                 (pMulLin hp (fOne (hp1 hp)) t (legPoly hp t k))
    have h2 := pMulLin_len hp (fOne (hp1 hp)) t (legPoly hp t k)
    omega

private theorem legPoly_top_coeff (t : Fp p) (k : Nat) :
    pCoeff hp (legPoly hp t k) (2 * k) = fPow (hp1 hp) t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k]
    simp only [legPoly]
    rw [pCoeff_mulLin_succ hp]
    let Q := pMulLin hp (fOne (hp1 hp)) t (legPoly hp t k)
    have hQlen : Q.length ≤ 2 * k + 2 := by
      show (pMulLin hp (fOne (hp1 hp)) t (legPoly hp t k)).length ≤ 2 * k + 2
      have h1 := pMulLin_len hp (fOne (hp1 hp)) t (legPoly hp t k)
      have h2 := legPoly_len hp t k
      omega
    have hQhigh : pCoeff hp Q (2 * k + 2) = fZero (hp0 hp) := pCoeff_ge_len hp hQlen
    rw [hQhigh, fMul_zero hp, fZero_add hp, fOne_mul hp]
    -- Now compute pCoeff hp Q (2 * k + 1)
    rw [pCoeff_mulLin_succ hp]
    have hLhigh : pCoeff hp (legPoly hp t k) (2 * k + 1) = fZero (hp0 hp) :=
      pCoeff_ge_len hp (legPoly_len hp t k)
    rw [hLhigh, fMul_zero hp, fZero_add hp, ih, fPow, fMul_comm hp]

/-- Commutativity of `pMulLin` operators (coefficientwise). -/
private theorem pCoeff_mulLin_comm (a1 b1 a2 b2 : Fp p) (P : Poly p) (i : Nat) :
    pCoeff hp (pMulLin hp a1 b1 (pMulLin hp a2 b2 P)) i =
      pCoeff hp (pMulLin hp a2 b2 (pMulLin hp a1 b1 P)) i := by
  cases i with
  | zero =>
    rw [pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp]
    rw [← fMul_assoc hp, fMul_comm hp a1 a2, fMul_assoc hp]
  | succ j =>
    rw [pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp]
    cases j with
    | zero =>
      rw [pCoeff_mulLin_succ hp, pCoeff_mulLin_zero hp, pCoeff_mulLin_succ hp, pCoeff_mulLin_zero hp]
      rw [fMul_add hp, fMul_add hp]
      have h1 : fMul (hp0 hp) a1 (fMul (hp0 hp) a2 (pCoeff hp P 1)) =
                fMul (hp0 hp) a2 (fMul (hp0 hp) a1 (pCoeff hp P 1)) := by
        rw [← fMul_assoc hp, fMul_comm hp a1 a2, fMul_assoc hp]
      have h2 : fMul (hp0 hp) a1 (fMul (hp0 hp) b2 (pCoeff hp P 0)) =
                fMul (hp0 hp) b2 (fMul (hp0 hp) a1 (pCoeff hp P 0)) := by
        rw [← fMul_assoc hp, fMul_comm hp a1 b2, fMul_assoc hp]
      have h3 : fMul (hp0 hp) b1 (fMul (hp0 hp) a2 (pCoeff hp P 0)) =
                fMul (hp0 hp) a2 (fMul (hp0 hp) b1 (pCoeff hp P 0)) := by
        rw [← fMul_assoc hp, fMul_comm hp b1 a2, fMul_assoc hp]
      rw [h1, h2, h3, fAdd_assoc hp, fAdd_assoc hp]
      congr 1; rw [fAdd_comm hp]
    | succ m =>
      rw [pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp]
      rw [fMul_add hp, fMul_add hp, fMul_add hp, fMul_add hp]
      have h1 : fMul (hp0 hp) a1 (fMul (hp0 hp) a2 (pCoeff hp P (m + 2))) =
                fMul (hp0 hp) a2 (fMul (hp0 hp) a1 (pCoeff hp P (m + 2))) := by
        rw [← fMul_assoc hp, fMul_comm hp a1 a2, fMul_assoc hp]
      have h2 : fMul (hp0 hp) a1 (fMul (hp0 hp) b2 (pCoeff hp P (m + 1))) =
                fMul (hp0 hp) b2 (fMul (hp0 hp) a1 (pCoeff hp P (m + 1))) := by
        rw [← fMul_assoc hp, fMul_comm hp a1 b2, fMul_assoc hp]
      have h3 : fMul (hp0 hp) b1 (fMul (hp0 hp) a2 (pCoeff hp P (m + 1))) =
                fMul (hp0 hp) a2 (fMul (hp0 hp) b1 (pCoeff hp P (m + 1))) := by
        rw [← fMul_assoc hp, fMul_comm hp b1 a2, fMul_assoc hp]
      have h4 : fMul (hp0 hp) b1 (fMul (hp0 hp) b2 (pCoeff hp P m)) =
                fMul (hp0 hp) b2 (fMul (hp0 hp) b1 (pCoeff hp P m)) := by
        rw [← fMul_assoc hp, fMul_comm hp b1 b2, fMul_assoc hp]
      rw [h1, h2, h3, h4]
      let x1 := fMul (hp0 hp) a2 (fMul (hp0 hp) a1 (pCoeff hp P (m + 2)))
      let x2 := fMul (hp0 hp) b2 (fMul (hp0 hp) a1 (pCoeff hp P (m + 1)))
      let x3 := fMul (hp0 hp) a2 (fMul (hp0 hp) b1 (pCoeff hp P (m + 1)))
      let x4 := fMul (hp0 hp) b2 (fMul (hp0 hp) b1 (pCoeff hp P m))
      rw [fAdd_assoc hp x1 x2, fAdd_assoc hp x1 x3]
      congr 1
      rw [← fAdd_assoc hp x2 x3 x4, fAdd_comm hp x2 x3, fAdd_assoc hp x3 x2 x4]

private theorem pCoeff_mulLin_congr (a b : Fp p) {P Q : Poly p}
    (h : ∀ i, pCoeff hp P i = pCoeff hp Q i) (i : Nat) :
    pCoeff hp (pMulLin hp a b P) i = pCoeff hp (pMulLin hp a b Q) i := by
  cases i with
  | zero => rw [pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp, h 0]
  | succ j => rw [pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp, h (j + 1), h j]

private theorem pCoeff_mulLin_add (a b : Fp p) (P Q : Poly p) (i : Nat) :
    pCoeff hp (pMulLin hp a b (pAdd hp P Q)) i =
      fAdd (hp0 hp) (pCoeff hp (pMulLin hp a b P) i) (pCoeff hp (pMulLin hp a b Q) i) := by
  cases i with
  | zero =>
    rw [pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp, pCoeff_add hp, fMul_add hp]
  | succ j =>
    rw [pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp,
        pCoeff_add hp, pCoeff_add hp, fMul_add hp, fMul_add hp]
    let x1 := fMul (hp0 hp) a (pCoeff hp P (j + 1))
    let x2 := fMul (hp0 hp) a (pCoeff hp Q (j + 1))
    let x3 := fMul (hp0 hp) b (pCoeff hp P j)
    let x4 := fMul (hp0 hp) b (pCoeff hp Q j)
    rw [fAdd_assoc hp x1 x2, fAdd_assoc hp x1 x3]
    congr 1
    rw [← fAdd_assoc hp x2 x3 x4, fAdd_comm hp x2 x3, fAdd_assoc hp x3 x2 x4]

/-- Legendre ODE for `L = legPoly hp t k`:
    `(1 + X)(1 + t X) L' = k (1 + t + 2 t X) L` (coefficientwise). -/
private theorem legPoly_ode (t : Fp p) (k : Nat) (i : Nat) :
    pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
      (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp (legPoly hp t k)))) i =
    fMul (hp0 hp) (fOfNat (hp0 hp) k)
      (pCoeff hp (pMulLin hp (fAdd (hp0 hp) (fOne (hp1 hp)) t)
        (fMul (hp0 hp) (fOfNat (hp0 hp) 2) t) (legPoly hp t k)) i) := by
  have hscale_comm : ∀ a b c (P : Poly p) j,
      pCoeff hp (pMulLin hp a b (pScale hp c P)) j =
        fMul (hp0 hp) c (pCoeff hp (pMulLin hp a b P) j) := by
    intro a b c P j
    cases j with
    | zero =>
      rw [pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp, pCoeff_scale hp,
          ← fMul_assoc hp, fMul_comm hp a c, fMul_assoc hp]
    | succ m =>
      rw [pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp, pCoeff_scale hp, pCoeff_scale hp, fMul_add hp]
      congr 1
      · rw [← fMul_assoc hp, fMul_comm hp a c, fMul_assoc hp]
      · rw [← fMul_assoc hp, fMul_comm hp b c, fMul_assoc hp]
  induction k generalizing i with
  | zero =>
    have h0 : pDeriv hp (legPoly hp t 0) = [] := rfl
    rw [h0]
    have hnil : ∀ a b j, pCoeff hp (pMulLin hp a b []) j = fZero (hp0 hp) := by
      intro a b j
      cases j with
      | zero => simp [pCoeff_mulLin_zero hp, pCoeff_nil, fMul_zero hp]
      | succ j => simp [pCoeff_mulLin_succ hp, pCoeff_nil, fMul_zero hp, fAdd_zero hp]
    have hstep0 : pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
        (pMulLin hp (fOne (hp1 hp)) t [])) i =
        pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) []) i :=
      pCoeff_mulLin_congr hp (fOne (hp1 hp)) (fOne (hp1 hp)) (fun j => hnil (fOne (hp1 hp)) t j) i
    rw [hstep0, hnil, fOfNat_zero hp, fZero_mul hp]
  | succ k ih =>
    let L := legPoly hp t k
    let M := pMulLin hp (fOne (hp1 hp)) t L
    let N := pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) M
    show pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
        (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp N))) i =
      fMul (hp0 hp) (fOfNat (hp0 hp) (k + 1))
        (pCoeff hp (pMulLin hp (fAdd (hp0 hp) (fOne (hp1 hp)) t)
          (fMul (hp0 hp) (fOfNat (hp0 hp) 2) t) N) i)
    have hN' : ∀ j, pCoeff hp (pDeriv hp N) j =
        pCoeff hp (pAdd hp M (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pDeriv hp M))) j := by
      intro j
      rw [pCoeff_add hp, pCoeff_deriv_mulLin hp, fOne_mul hp]
    have hM' : ∀ j, pCoeff hp (pDeriv hp M) j =
        pCoeff hp (pAdd hp (pScale hp t L) (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp L))) j := by
      intro j
      rw [pCoeff_add hp, pCoeff_scale hp, pCoeff_deriv_mulLin hp]
    -- Step 1
    have hstep1 : pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
        (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp N))) i =
        fAdd (hp0 hp)
          (pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
            (pMulLin hp (fOne (hp1 hp)) t M)) i)
          (pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
            (pMulLin hp (fOne (hp1 hp)) t
              (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pDeriv hp M)))) i) := by
      have h1 : ∀ j, pCoeff hp (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp N)) j =
          pCoeff hp (pAdd hp (pMulLin hp (fOne (hp1 hp)) t M)
            (pMulLin hp (fOne (hp1 hp)) t (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pDeriv hp M)))) j := by
        intro j
        rw [pCoeff_add hp, ← pCoeff_mulLin_add hp]
        exact pCoeff_mulLin_congr hp (fOne (hp1 hp)) t hN' j
      rw [pCoeff_mulLin_congr hp (fOne (hp1 hp)) (fOne (hp1 hp)) h1 i]
      exact pCoeff_mulLin_add hp ..
    have hterm1 : pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
        (pMulLin hp (fOne (hp1 hp)) t M)) i =
        pCoeff hp (pMulLin hp (fOne (hp1 hp)) t N) i :=
      pCoeff_mulLin_comm hp ..
    -- Step 2
    have hstep2 : pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
        (pMulLin hp (fOne (hp1 hp)) t
          (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pDeriv hp M)))) i =
        fAdd (hp0 hp)
          (fMul (hp0 hp) t (pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) N) i))
          (pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
            (pMulLin hp (fOne (hp1 hp)) t
              (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
                (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp L))))) i) := by
      have hA : ∀ j, pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pDeriv hp M)) j =
          pCoeff hp (pAdd hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pScale hp t L))
            (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp L)))) j := by
        intro j
        rw [pCoeff_add hp, ← pCoeff_mulLin_add hp]
        exact pCoeff_mulLin_congr hp (fOne (hp1 hp)) (fOne (hp1 hp)) hM' j
      have hB : ∀ j, pCoeff hp (pMulLin hp (fOne (hp1 hp)) t
            (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pDeriv hp M))) j =
          pCoeff hp (pAdd hp
            (pMulLin hp (fOne (hp1 hp)) t (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pScale hp t L)))
            (pMulLin hp (fOne (hp1 hp)) t (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
              (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp L))))) j := by
        intro j
        rw [pCoeff_add hp, ← pCoeff_mulLin_add hp]
        exact pCoeff_mulLin_congr hp (fOne (hp1 hp)) t hA j
      rw [pCoeff_mulLin_congr hp (fOne (hp1 hp)) (fOne (hp1 hp)) hB i, pCoeff_mulLin_add hp]
      congr 1
      -- First term: (1+X)(1+tX)(1+X)(t L) = t * (1+X) N
      have hC : ∀ j, pCoeff hp (pMulLin hp (fOne (hp1 hp)) t
            (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (pScale hp t L))) j =
          pCoeff hp (pScale hp t N) j := by
        intro j
        rw [pCoeff_mulLin_comm hp, pCoeff_scale hp]
        have hD : ∀ r, pCoeff hp (pMulLin hp (fOne (hp1 hp)) t (pScale hp t L)) r =
            pCoeff hp (pScale hp t M) r := by
          intro r; rw [hscale_comm, pCoeff_scale hp]
        rw [pCoeff_mulLin_congr hp (fOne (hp1 hp)) (fOne (hp1 hp)) hD j, hscale_comm]
      rw [pCoeff_mulLin_congr hp (fOne (hp1 hp)) (fOne (hp1 hp)) hC i, hscale_comm]
    -- Step 3
    have hstep3 : pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
        (pMulLin hp (fOne (hp1 hp)) t
          (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
            (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp L))))) i =
        fMul (hp0 hp) (fOfNat (hp0 hp) k)
          (pCoeff hp (pMulLin hp (fAdd (hp0 hp) (fOne (hp1 hp)) t)
            (fMul (hp0 hp) (fOfNat (hp0 hp) 2) t) N) i) := by
      let P2 := pMulLin hp (fAdd (hp0 hp) (fOne (hp1 hp)) t) (fMul (hp0 hp) (fOfNat (hp0 hp) 2) t) L
      have hE : ∀ r, pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
            (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp L))) r =
          pCoeff hp (pScale hp (fOfNat (hp0 hp) k) P2) r := by
        intro r; rw [pCoeff_scale hp]; exact ih r
      have hF : ∀ j, pCoeff hp (pMulLin hp (fOne (hp1 hp)) t
            (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
              (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp L)))) j =
          pCoeff hp (pScale hp (fOfNat (hp0 hp) k) (pMulLin hp (fOne (hp1 hp)) t P2)) j := by
        intro j
        rw [pCoeff_mulLin_congr hp (fOne (hp1 hp)) t hE j, hscale_comm, pCoeff_scale hp]
      rw [pCoeff_mulLin_congr hp (fOne (hp1 hp)) (fOne (hp1 hp)) hF i, hscale_comm]
      congr 1
      have hG : ∀ j, pCoeff hp (pMulLin hp (fOne (hp1 hp)) t P2) j =
          pCoeff hp (pMulLin hp (fAdd (hp0 hp) (fOne (hp1 hp)) t)
            (fMul (hp0 hp) (fOfNat (hp0 hp) 2) t) M) j := by
        intro j; exact pCoeff_mulLin_comm hp ..
      rw [pCoeff_mulLin_congr hp (fOne (hp1 hp)) (fOne (hp1 hp)) hG i]
      exact pCoeff_mulLin_comm hp ..
    -- Step 4
    have hcomb_gen : ∀ (Q : Poly p), fAdd (hp0 hp)
        (pCoeff hp (pMulLin hp (fOne (hp1 hp)) t Q) i)
        (fMul (hp0 hp) t (pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) Q) i)) =
        pCoeff hp (pMulLin hp (fAdd (hp0 hp) (fOne (hp1 hp)) t)
          (fMul (hp0 hp) (fOfNat (hp0 hp) 2) t) Q) i := by
      intro Q
      have h2t : fAdd (hp0 hp) t t = fMul (hp0 hp) (fOfNat (hp0 hp) 2) t := by
        have h2 : (2 : Nat) = 1 + 1 := rfl
        rw [h2, fOfNat_add hp 1 1, fOfNat_one hp, fAdd_mul hp, fOne_mul hp]
      cases i with
      | zero =>
        rw [pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp,
            fOne_mul hp, fAdd_mul hp, fOne_mul hp]
      | succ j =>
        rw [pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp,
            fOne_mul hp, fOne_mul hp, fMul_add hp, fAdd_mul hp, fOne_mul hp]
        rw [← h2t, fAdd_mul hp t t (pCoeff hp Q j)]
        let a := pCoeff hp Q (j + 1)
        let b := pCoeff hp Q j
        show fAdd (hp0 hp) (fAdd (hp0 hp) a (fMul (hp0 hp) t b))
              (fAdd (hp0 hp) (fMul (hp0 hp) t a) (fMul (hp0 hp) t b)) =
             fAdd (hp0 hp) (fAdd (hp0 hp) a (fMul (hp0 hp) t a))
              (fAdd (hp0 hp) (fMul (hp0 hp) t b) (fMul (hp0 hp) t b))
        rw [fAdd_assoc hp a (fMul (hp0 hp) t b), fAdd_assoc hp a (fMul (hp0 hp) t a)]
        congr 1
        rw [← fAdd_assoc hp (fMul (hp0 hp) t b) (fMul (hp0 hp) t a) (fMul (hp0 hp) t b),
            fAdd_comm hp (fMul (hp0 hp) t b) (fMul (hp0 hp) t a),
            fAdd_assoc hp (fMul (hp0 hp) t a) (fMul (hp0 hp) t b) (fMul (hp0 hp) t b)]
    have hcomb := hcomb_gen N
    rw [hstep1, hterm1, hstep2, hstep3, ← fAdd_assoc hp, hcomb]
    rw [fOfNat_add hp k 1, fOfNat_one hp, fAdd_mul hp, fOne_mul hp, fAdd_comm hp]

/-- Key consequence of Legendre ODE: if `C_k = 0`, `C_{k+1} = 0`, and `2*k < p`,
    then `t = 0` in `Fp p`! -/
private theorem legPoly_not_both_zero {t : Fp p} (ht : t ≠ fZero (hp0 hp))
    {k : Nat} (hk1 : 1 ≤ k) (h2k : 2 * k < p)
    (hCk : pCoeff hp (legPoly hp t k) k = fZero (hp0 hp))
    (hCk1 : pCoeff hp (legPoly hp t k) (k + 1) = fZero (hp0 hp)) : False := by
  let L := legPoly hp t k
  have hstep : ∀ i : Nat, 1 ≤ i → i + 1 < p →
      pCoeff hp L (i - 1) = fZero (hp0 hp) →
      pCoeff hp L i = fZero (hp0 hp) →
      pCoeff hp L (i + 1) = fZero (hp0 hp) := by
    intro i hi1 hip hprev hcur
    have hode := legPoly_ode hp t k i
    -- Evaluate LHS of hode at i = (i - 1) + 1:
    have him : i = (i - 1) + 1 := by omega
    -- Compute LHS at i:
    -- (1+X)(1+tX) L' at i = L'_i + (1+t) L'_{i-1} + t L'_{i-2} ...
    -- Even simpler: since L_i = 0 and L_{i-1} = 0, look at RHS first:
    have hrhs0 : pCoeff hp (pMulLin hp (fAdd (hp0 hp) (fOne (hp1 hp)) t)
        (fMul (hp0 hp) (fOfNat (hp0 hp) 2) t) L) i = fZero (hp0 hp) := by
      rw [him, pCoeff_mulLin_succ hp, ← him, hcur, hprev, fMul_zero hp, fMul_zero hp, fAdd_zero hp]
    rw [hrhs0, fMul_zero hp] at hode
    -- Now compute LHS at i:
    -- Let D = pDeriv hp L, M = (1 + tX) D.
    -- LHS = M_i + M_{i-1} = (D_i + t D_{i-1}) + (D_{i-1} + t D_{i-2})? Wait:
    -- D_{i-1} = i * L_i = 0!
    -- Wait: what about D_{i-2} = (i-1) * L_{i-1} = 0!!
    -- OH!! BOTH D_{i-1} = 0 AND D_{i-2} = 0!!
    have hD_im1 : pCoeff hp (pDeriv hp L) (i - 1) = fZero (hp0 hp) := by
      rw [pCoeff_deriv hp, ← him, hcur, fMul_zero hp]
    have hM_im1 : pCoeff hp (pMulLin hp (fOne (hp1 hp)) t (pDeriv hp L)) (i - 1) = fZero (hp0 hp) := by
      cases h : i - 1 with
      | zero =>
        rw [pCoeff_mulLin_zero hp, ← h, hD_im1, fMul_zero hp]
      | succ j =>
        rw [pCoeff_mulLin_succ hp]
        have hj1 : j + 1 = i - 1 := h.symm
        rw [hj1, hD_im1, fMul_zero hp, fZero_add hp]
        rw [pCoeff_deriv hp, hj1, hprev, fMul_zero hp, fMul_zero hp]
    rw [him, pCoeff_mulLin_succ hp, fOne_mul hp, fOne_mul hp, hM_im1, fAdd_zero hp] at hode
    rw [pCoeff_mulLin_succ hp, fOne_mul hp, hD_im1, fMul_zero hp, fAdd_zero hp] at hode
    rw [← him, pCoeff_deriv hp] at hode
    have hcoeff_ne : fOfNat (hp0 hp) (i + 1) ≠ fZero (hp0 hp) := by
      intro h0
      have hv : (i + 1) % p = 0 := congrArg Fin.val h0
      rw [Nat.mod_eq_of_lt hip] at hv
      omega
    cases fMul_eq_zero hp hode with
    | inl h0 => exact absurd h0 hcoeff_ne
    | inr h1 => exact h1
  -- Propagate from (k, k+1) up to 2*k!
  have hprop : ∀ m : Nat, k + 1 + m ≤ 2 * k →
      pCoeff hp L (k + m) = fZero (hp0 hp) ∧ pCoeff hp L (k + 1 + m) = fZero (hp0 hp) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hCk, hCk1⟩
    | succ m ih =>
      intro hle
      have ⟨h1, h2⟩ := ih (by omega)
      have h1' : pCoeff hp L (k + 1 + m - 1) = fZero (hp0 hp) := by
        have heq : k + 1 + m - 1 = k + m := by omega
        rw [heq]; exact h1
      have h3 := hstep (k + 1 + m) (by omega) (by omega) h1' h2
      refine ⟨?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm 1 m] using h2
      · simpa [Nat.add_assoc] using h3
  have h2k_zero : pCoeff hp L (2 * k) = fZero (hp0 hp) := by
    have ⟨_, h⟩ := hprop (k - 1) (by omega)
    have heq : k + 1 + (k - 1) = 2 * k := by omega
    rw [heq] at h
    exact h
  rw [legPoly_top_coeff hp t k] at h2k_zero
  exact fPow_ne_zero hp ht k h2k_zero

/-! ## Two-Variable Combinatorial Nullstellensatz (Direct 1-Division Proof) -/

/-- A bivariate polynomial `P(x1, x2)` represented as a list of univariate polynomials in `x2`
    (the `i`-th element is the coefficient of `x1^i`). -/
abbrev BPoly (p : Nat) := List (Poly p)

private def bpCoeff (P : BPoly p) (i : Nat) : Poly p :=
  P.getD i []

private def bpEval (P : BPoly p) (x1 x2 : Fp p) : Fp p :=
  match P with
  | [] => fZero (hp0 hp)
  | c :: rest => fAdd (hp0 hp) (pEval hp c x2) (fMul (hp0 hp) x1 (bpEval rest x1 x2))

private def bpAdd : BPoly p → BPoly p → BPoly p
  | [], Q => Q
  | P, [] => P
  | a :: P, b :: Q => pAdd hp a b :: bpAdd P Q

private def bpScalePoly (c : Poly p) (P : BPoly p) : BPoly p :=
  P.map (pMul hp c)

private def bpMulX1 (P : BPoly p) : BPoly p := [] :: P

/-- Multiply `P(x1, x2)` by `(a * x1 + b * x2 - u)`. -/
private def bpMulLinear (a b u : Fp p) (P : BPoly p) : BPoly p :=
  bpAdd hp (bpScalePoly hp [fNeg (hp0 hp) u, b] P)
           (bpMulX1 (P.map (pScale hp a)))

private theorem bpEval_add (P Q : BPoly p) (x1 x2 : Fp p) :
    bpEval hp (bpAdd hp P Q) x1 x2 = fAdd (hp0 hp) (bpEval hp P x1 x2) (bpEval hp Q x1 x2) := by
  induction P generalizing Q with
  | nil => simp [bpAdd, bpEval, fZero_add hp]
  | cons a P ih =>
    cases Q with
    | nil => simp [bpAdd, bpEval, fAdd_zero hp]
    | cons b Q =>
      simp only [bpAdd, bpEval, pEval_add hp, ih, fMul_add hp, fAdd_assoc hp]
      congr 1
      rw [← fAdd_assoc hp, fAdd_comm hp (pEval hp b x2), fAdd_assoc hp]

private theorem bpEval_scalePoly (c : Poly p) (P : BPoly p) (x1 x2 : Fp p) :
    bpEval hp (bpScalePoly hp c P) x1 x2 = fMul (hp0 hp) (pEval hp c x2) (bpEval hp P x1 x2) := by
  induction P with
  | nil => simp [bpScalePoly, bpEval, fMul_zero hp]
  | cons a P ih =>
    change fAdd (hp0 hp) (pEval hp (pMul hp c a) x2) (fMul (hp0 hp) x1 (bpEval hp (bpScalePoly hp c P) x1 x2)) =
           fMul (hp0 hp) (pEval hp c x2) (fAdd (hp0 hp) (pEval hp a x2) (fMul (hp0 hp) x1 (bpEval hp P x1 x2)))
    rw [pEval_mul hp, ih, fMul_add hp]
    congr 1
    rw [← fMul_assoc hp, fMul_comm hp x1 (pEval hp c x2), fMul_assoc hp]

private theorem bpEval_mapScale (a : Fp p) (P : BPoly p) (x1 x2 : Fp p) :
    bpEval hp (P.map (pScale hp a)) x1 x2 = fMul (hp0 hp) a (bpEval hp P x1 x2) := by
  induction P with
  | nil => simp [bpEval, fMul_zero hp]
  | cons c P ih =>
    simp only [List.map_cons, bpEval, pEval_scale hp, ih, fMul_add hp]
    congr 1
    rw [← fMul_assoc hp, fMul_comm hp x1 a, fMul_assoc hp]


private theorem bpEval_mulLinear' (a b u : Fp p) (P : BPoly p) (x1 x2 : Fp p) :
    bpEval hp (bpMulLinear hp a b u P) x1 x2 =
      fMul (hp0 hp) (fSub (hp0 hp) (fAdd (hp0 hp) (fMul (hp0 hp) a x1) (fMul (hp0 hp) b x2)) u)
                    (bpEval hp P x1 x2) := by
  simp only [bpMulLinear, bpEval_add hp, bpEval_scalePoly hp, bpMulX1, bpEval,
             bpEval_mapScale hp, pEval, fMul_zero hp, fAdd_zero hp, fZero_add hp]
  let E := bpEval hp P x1 x2
  -- LHS: (-u + x2 * b) * E + x1 * (a * E)
  -- RHS: ((a * x1 + b * x2) + (-u)) * E
  rw [fSub, fAdd_mul hp, fAdd_mul hp, fAdd_mul hp]
  rw [fMul_comm hp x2 b, ← fMul_assoc hp x1 a E, fMul_comm hp x1 a]
  let t1 := fMul (hp0 hp) (fMul (hp0 hp) a x1) E
  let t2 := fMul (hp0 hp) (fMul (hp0 hp) b x2) E
  let t3 := fMul (hp0 hp) (fNeg (hp0 hp) u) E
  rw [fAdd_comm hp t3 t2, fAdd_assoc hp t2 t3 t1, fAdd_comm hp t3 t1,
      ← fAdd_assoc hp t2 t1 t3, fAdd_comm hp t2 t1]

/-- Product `prod_{u in B} (a*x1 + b*x2 - u)`. -/
private def bpProdLin (a b : Fp p) : List (Fp p) → BPoly p
  | [] => [[fOne (hp1 hp)]]
  | u :: B => bpMulLinear hp a b u (bpProdLin a b B)

private theorem bpEval_prodLin (a b : Fp p) (B : List (Fp p)) (x1 x2 : Fp p) :
    (∀ u ∈ B, fAdd (hp0 hp) (fMul (hp0 hp) a x1) (fMul (hp0 hp) b x2) ≠ u) →
    bpEval hp (bpProdLin hp a b B) x1 x2 ≠ fZero (hp0 hp) := by
  induction B with
  | nil =>
    intro _ h
    simp only [bpProdLin, bpEval, pEval, fMul_zero hp, fAdd_zero hp] at h
    have hv : (1 : Nat) = 0 := congrArg Fin.val h
    omega
  | cons u B ih =>
    intro hne h0
    simp only [bpProdLin, bpEval_mulLinear' hp] at h0
    cases fMul_eq_zero hp h0 with
    | inl hsub =>
      exact hne u (List.mem_cons_self ..) ((fSub_eq_zero hp).mp hsub)
    | inr hrest =>
      exact ih (fun v hv => hne v (List.mem_cons_of_mem u hv)) hrest

/-- Total degree bound: `HasTotDeg P D` means for every `i`, `(bpCoeff P i).length + i ≤ D + 1`,
    i.e., `coeff (bpCoeff P i) j = 0` whenever `i + j > D`. -/
private def HasTotDeg (P : BPoly p) (D : Nat) : Prop :=
  ∀ i j : Nat, D < i + j → pCoeff hp (bpCoeff P i) j = fZero (hp0 hp)

private theorem bpCoeff_add (P Q : BPoly p) (i j : Nat) :
    pCoeff hp (bpCoeff (bpAdd hp P Q) i) j =
      fAdd (hp0 hp) (pCoeff hp (bpCoeff P i) j) (pCoeff hp (bpCoeff Q i) j) := by
  induction P generalizing Q i with
  | nil => simp [bpAdd, bpCoeff, pCoeff_nil, fZero_add hp]
  | cons a P ih =>
    cases Q with
    | nil => simp [bpAdd, bpCoeff, pCoeff_nil, fAdd_zero hp]
    | cons b Q =>
      cases i with
      | zero => exact pCoeff_add hp a b j
      | succ i => exact ih Q i

private theorem bpCoeff_scalePoly_lin (c0 c1 : Fp p) (P : BPoly p) (i : Nat) :
    ∀ j, pCoeff hp (bpCoeff (bpScalePoly hp [c0, c1] P) i) j =
      match j with
      | 0 => fMul (hp0 hp) c0 (pCoeff hp (bpCoeff P i) 0)
      | j + 1 => fAdd (hp0 hp) (fMul (hp0 hp) c0 (pCoeff hp (bpCoeff P i) (j + 1)))
                               (fMul (hp0 hp) c1 (pCoeff hp (bpCoeff P i) j)) := by
  have hmul : ∀ Q : Poly p, ∀ j, pCoeff hp (pMul hp [c0, c1] Q) j =
      match j with
      | 0 => fMul (hp0 hp) c0 (pCoeff hp Q 0)
      | j + 1 => fAdd (hp0 hp) (fMul (hp0 hp) c0 (pCoeff hp Q (j + 1)))
                               (fMul (hp0 hp) c1 (pCoeff hp Q j)) := by
    intro Q j
    simp only [pMul]
    rw [pCoeff_add hp, pCoeff_scale hp]
    cases j with
    | zero => simp [pCoeff_cons_zero, fAdd_zero hp]
    | succ j =>
      rw [pCoeff_cons_succ, pCoeff_add hp, pCoeff_scale hp]
      have h0 : pCoeff hp (fZero (hp0 hp) :: ([] : Poly p)) j = fZero (hp0 hp) := by
        cases j <;> rfl
      rw [h0, fAdd_zero hp]
  induction P generalizing i with
  | nil =>
    intro j
    cases j <;> simp [bpScalePoly, bpCoeff, pCoeff_nil, fMul_zero hp, fAdd_zero hp]
  | cons a P ih =>
    cases i with
    | zero => exact hmul a
    | succ i => exact ih i

private theorem bpCoeff_mapScale (a : Fp p) (P : BPoly p) (i j : Nat) :
    pCoeff hp (bpCoeff (P.map (pScale hp a)) i) j = fMul (hp0 hp) a (pCoeff hp (bpCoeff P i) j) := by
  induction P generalizing i with
  | nil => simp [bpCoeff, pCoeff_nil, fMul_zero hp]
  | cons c P ih =>
    cases i with
    | zero => exact pCoeff_scale hp a c j
    | succ i => exact ih i

private theorem bpCoeff_mulLinear (a b u : Fp p) (P : BPoly p) (i j : Nat) :
    pCoeff hp (bpCoeff (bpMulLinear hp a b u P) i) j =
      fAdd (hp0 hp)
        (match j with
         | 0 => fMul (hp0 hp) (fNeg (hp0 hp) u) (pCoeff hp (bpCoeff P i) 0)
         | j' + 1 => fAdd (hp0 hp)
                       (fMul (hp0 hp) (fNeg (hp0 hp) u) (pCoeff hp (bpCoeff P i) (j' + 1)))
                       (fMul (hp0 hp) b (pCoeff hp (bpCoeff P i) j')))
        (match i with
         | 0 => fZero (hp0 hp)
         | i' + 1 => fMul (hp0 hp) a (pCoeff hp (bpCoeff P i') j)) := by
  simp only [bpMulLinear, bpCoeff_add hp, bpCoeff_scalePoly_lin hp]
  congr 1
  cases i with
  | zero => rfl
  | succ i' => exact bpCoeff_mapScale hp a P i' j

private theorem hasTotDeg_mulLinear {a b u : Fp p} {P : BPoly p} {D : Nat}
    (hP : HasTotDeg hp P D) : HasTotDeg hp (bpMulLinear hp a b u P) (D + 1) := by
  intro i j hgt
  rw [bpCoeff_mulLinear hp]
  cases j with
  | zero =>
    cases i with
    | zero => omega
    | succ i' =>
      dsimp only
      rw [hP (i' + 1) 0 (by omega), hP i' 0 (by omega), fMul_zero hp, fMul_zero hp, fAdd_zero hp]
  | succ j' =>
    cases i with
    | zero =>
      dsimp only
      rw [hP 0 (j' + 1) (by omega), hP 0 j' (by omega), fMul_zero hp, fMul_zero hp, fAdd_zero hp, fAdd_zero hp]
    | succ i' =>
      dsimp only
      rw [hP (i' + 1) (j' + 1) (by omega), hP (i' + 1) j' (by omega), hP i' (j' + 1) (by omega),
          fMul_zero hp, fMul_zero hp, fMul_zero hp, fAdd_zero hp, fAdd_zero hp]

/-- Top-degree coefficient recurrence for `bpMulLinear`: ignores the constant `-u`! -/
private theorem topCoeff_mulLinear {a b u : Fp p} {P : BPoly p} {D : Nat}
    (hP : HasTotDeg hp P D) {i j : Nat} (hij : i + j = D + 1) :
    pCoeff hp (bpCoeff (bpMulLinear hp a b u P) i) j =
      fAdd (hp0 hp)
        (match j with
         | 0 => fZero (hp0 hp)
         | j' + 1 => fMul (hp0 hp) b (pCoeff hp (bpCoeff P i) j'))
        (match i with
         | 0 => fZero (hp0 hp)
         | i' + 1 => fMul (hp0 hp) a (pCoeff hp (bpCoeff P i') j)) := by
  rw [bpCoeff_mulLinear hp]
  congr 1
  · cases j with
    | zero =>
      dsimp only
      rw [hP i 0 (by omega), fMul_zero hp]
    | succ j' =>
      dsimp only
      rw [hP i (j' + 1) (by omega), fMul_zero hp, fZero_add hp]
  · cases i <;> rfl

/-- Evaluation at fixed `x2` turns a `BPoly p` into a `Poly p`. -/
private def bpEvalX2 (P : BPoly p) (x2 : Fp p) : Poly p :=
  P.map (fun Q => pEval hp Q x2)

private theorem pEval_bpEvalX2 (P : BPoly p) (x1 x2 : Fp p) :
    pEval hp (bpEvalX2 hp P x2) x1 = bpEval hp P x1 x2 := by
  induction P with
  | nil => rfl
  | cons c P ih =>
    change fAdd (hp0 hp) (pEval hp c x2) (fMul (hp0 hp) x1 (pEval hp (bpEvalX2 hp P x2) x1)) =
           fAdd (hp0 hp) (pEval hp c x2) (fMul (hp0 hp) x1 (bpEval hp P x1 x2))
    rw [ih]

private theorem pCoeff_bpEvalX2 (P : BPoly p) (x2 : Fp p) (i : Nat) :
    pCoeff hp (bpEvalX2 hp P x2) i = pEval hp (bpCoeff P i) x2 := by
  induction P generalizing i with
  | nil => rfl
  | cons c P ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Truncate a `Poly p` to length `m` while preserving coefficients `< m`. -/
private def pTrunc (P : Poly p) (m : Nat) : Poly p :=
  (List.range m).map (pCoeff hp P)

private theorem pTrunc_len (P : Poly p) (m : Nat) : (pTrunc hp P m).length = m := by
  simp [pTrunc]

private theorem pCoeff_pTrunc (P : Poly p) (m i : Nat) (hi : i < m) :
    pCoeff hp (pTrunc hp P m) i = pCoeff hp P i := by
  unfold pTrunc pCoeff
  rw [getD_eq_getElem_of_lt _ _ (by simp [hi])]
  simp

private theorem pEval_eq_of_coeff_eq {P Q : Poly p} (h : ∀ i, pCoeff hp P i = pCoeff hp Q i) (x : Fp p) :
    pEval hp P x = pEval hp Q x := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => rfl
    | cons b Q ihQ =>
      have hb : b = fZero (hp0 hp) := (h 0).symm
      have hQ := ihQ (fun i => h (i + 1))
      simp only [pEval]
      rw [hb, ← hQ, pEval, fMul_zero hp, fAdd_zero hp]
  | cons a P ihP =>
    cases Q with
    | nil =>
      have ha : a = fZero (hp0 hp) := h 0
      have hP := ihP (Q := []) (fun i => h (i + 1))
      simp only [pEval]
      rw [ha, hP, pEval, fMul_zero hp, fAdd_zero hp]
    | cons b Q =>
      have hab : a = b := h 0
      have hPQ := ihP (Q := Q) (fun i => h (i + 1))
      simp [pEval, hab, hPQ]

/-- Construct monic polynomial `g(X) = prod_{u in S} (X - u)` of length `S.length + 1`. -/
private def prodMonic : List (Fp p) → Poly p
  | [] => [fOne (hp1 hp)]
  | u :: S => pMulLin hp (fNeg (hp0 hp) u) (fOne (hp1 hp)) (prodMonic S)

private theorem prodMonic_len (S : List (Fp p)) : (prodMonic hp S).length ≤ S.length + 1 := by
  induction S with
  | nil => simp [prodMonic]
  | cons u S ih =>
    show (pMulLin hp (fNeg (hp0 hp) u) (fOne (hp1 hp)) (prodMonic hp S)).length ≤ (u :: S).length + 1
    have h := pMulLin_len hp (fNeg (hp0 hp) u) (fOne (hp1 hp)) (prodMonic hp S)
    simp only [List.length_cons]; omega

private theorem prodMonic_lead (S : List (Fp p)) :
    pCoeff hp (prodMonic hp S) S.length = fOne (hp1 hp) := by
  induction S with
  | nil => rfl
  | cons u S ih =>
    simp only [prodMonic, List.length_cons]
    rw [pCoeff_mulLin_succ hp, pCoeff_ge_len hp (prodMonic_len hp S),
        fMul_zero hp, fZero_add hp, fOne_mul hp, ih]

private theorem prodMonic_eval (S : List (Fp p)) (x : Fp p) :
    x ∈ S → pEval hp (prodMonic hp S) x = fZero (hp0 hp) := by
  have hmulLin_eval : ∀ a b (P : Poly p) x,
      pEval hp (pMulLin hp a b P) x = fMul (hp0 hp) (fAdd (hp0 hp) a (fMul (hp0 hp) b x)) (pEval hp P x) := by
    intro a b P x
    simp only [pMulLin, pEval_add hp, pEval_scale hp, pEval, fZero_add hp]
    rw [fAdd_mul hp, fMul_comm hp b x, fMul_assoc hp]
  induction S with
  | nil => intro h; cases h
  | cons u S ih =>
    intro hx
    simp only [prodMonic, hmulLin_eval, fOne_mul hp]
    cases List.mem_cons.mp hx with
    | inl h =>
      rw [h, fNeg_add hp, fZero_mul hp]
    | inr h =>
      rw [ih h, fMul_zero hp]

/-- Subtract `c(x2) * x1^s * g(x1)` from `P(x1, x2)` to cancel the `x1^(s + m)` term. -/
private def bpSubShift (P : BPoly p) (c : Poly p) (g : Poly p) (s : Nat) : BPoly p :=
  let n := max P.length (s + g.length)
  (List.range n).map fun i =>
    if i < s then bpCoeff P i
    else pAdd hp (bpCoeff P i) (pScale hp (fNeg (hp0 hp) (pCoeff hp g (i - s))) c)

private theorem bpCoeff_subShift (P : BPoly p) (c g : Poly p) (s i j : Nat) :
    pCoeff hp (bpCoeff (bpSubShift hp P c g s) i) j =
      if i < s then pCoeff hp (bpCoeff P i) j
      else fSub (hp0 hp) (pCoeff hp (bpCoeff P i) j)
                         (fMul (hp0 hp) (pCoeff hp g (i - s)) (pCoeff hp c j)) := by
  unfold bpSubShift
  let n := max P.length (s + g.length)
  by_cases hi : i < n
  · unfold bpCoeff
    rw [getD_eq_getElem_of_lt _ _ (by simp [n, hi])]
    simp only [List.getElem_map, List.getElem_range]
    split
    · rfl
    · rw [pCoeff_add hp, pCoeff_scale hp, fNeg_mul hp, fSub]
  · have hi_ge_P : P.length ≤ i := by omega
    have hi_ge_g : s + g.length ≤ i := by omega
    have hP0 : P.getD i [] = [] := getD_eq_default_of_le P [] hi_ge_P
    have hg0 : pCoeff hp g (i - s) = fZero (hp0 hp) := pCoeff_ge_len hp (by omega)
    unfold bpCoeff
    rw [getD_eq_default_of_le _ _ (by simp; omega)]
    split
    · rw [hP0]
    · rw [hP0, hg0, fZero_mul hp, fSub, pCoeff_nil, fZero_add hp]
      apply fp_ext; simp [fNeg, fZero]

private theorem bpEval_subShift (P : BPoly p) (c g : Poly p) (s : Nat) (x1 x2 : Fp p)
    (hgx : pEval hp g x1 = fZero (hp0 hp)) :
    bpEval hp (bpSubShift hp P c g s) x1 x2 = bpEval hp P x1 x2 := by
  -- Use `pEval_bpEvalX2` and `pEval` of `Q(x1) = bpEvalX2 P x2 - (pEval c x2) * x1^s * g(x1)`.
  rw [← pEval_bpEvalX2 hp, ← pEval_bpEvalX2 hp]
  -- Define R = bpEvalX2 P x2 + (- pEval c x2) * (x1^s * g)
  let shiftG : Poly p := List.replicate s (fZero (hp0 hp)) ++ g
  have hshiftG_eval : pEval hp shiftG x1 = fZero (hp0 hp) := by
    clear P c
    induction s with
    | zero => exact hgx
    | succ s ih => simp [shiftG, List.replicate_succ, pEval, ih, fMul_zero hp, fAdd_zero hp]
  have hshiftG_coeff : ∀ i, pCoeff hp shiftG i = if i < s then fZero (hp0 hp) else pCoeff hp g (i - s) := by
    intro i
    clear hgx hshiftG_eval P c
    induction s generalizing i with
    | zero => simp [shiftG]
    | succ s ih =>
      cases i with
      | zero => simp [shiftG, List.replicate_succ, pCoeff_cons_zero]
      | succ i =>
        simp only [shiftG, List.replicate_succ, List.cons_append, pCoeff_cons_succ]
        rw [ih i]
        split <;> rename_i h
        · rw [if_pos (by omega)]
        · rw [if_neg (by omega)]; congr 1; omega
  let R := pAdd hp (bpEvalX2 hp P x2) (pScale hp (fNeg (hp0 hp) (pEval hp c x2)) shiftG)
  have hR_eval : pEval hp R x1 = pEval hp (bpEvalX2 hp P x2) x1 := by
    simp only [R, pEval_add hp, pEval_scale hp, hshiftG_eval, fMul_zero hp, fAdd_zero hp]
  rw [← hR_eval]
  apply pEval_eq_of_coeff_eq hp
  intro i
  rw [pCoeff_bpEvalX2 hp, pCoeff_add hp, pCoeff_bpEvalX2 hp, pCoeff_scale hp, hshiftG_coeff i]
  split
  · rename_i hlt
    rw [fMul_zero hp, fAdd_zero hp]
    apply pEval_eq_of_coeff_eq hp
    intro j
    rw [bpCoeff_subShift hp, if_pos hlt]
  · rename_i hge
    rw [fNeg_mul hp, fMul_comm hp (pEval hp c x2)]
    -- Need: pEval (bpCoeff (bpSubShift P c g s) i) x2 = pEval (bpCoeff P i) x2 - g_{i-s} * pEval c x2
    have heq : pEval hp (bpCoeff (bpSubShift hp P c g s) i) x2 =
               pEval hp (pAdd hp (bpCoeff P i) (pScale hp (fNeg (hp0 hp) (pCoeff hp g (i - s))) c)) x2 := by
      apply pEval_eq_of_coeff_eq hp
      intro j
      rw [bpCoeff_subShift hp, if_neg hge, pCoeff_add hp, pCoeff_scale hp, fNeg_mul hp, fSub]
    rw [heq, pEval_add hp, pEval_scale hp, fNeg_mul hp]

/-- Two-variable Combinatorial Nullstellensatz (exact form needed for DeVos n = 2):
    If `P(x1, x2)` has total degree `<= D` and vanishes on `X1 x X2` (both `Nodup`),
    then for every `i` with `D - X2.length < i` and `i < X1.length`,
    the coefficient `[x1^i x2^(D - i)] P` is zero! -/
private theorem comb_nullstellensatz_2d {D : Nat} {P : BPoly p}
    (hdeg : HasTotDeg hp P D)
    {X1 X2 : List (Fp p)} (hX1 : X1.Nodup) (hX2 : X2.Nodup)
    (hvan : ∀ x1 ∈ X1, ∀ x2 ∈ X2, bpEval hp P x1 x2 = fZero (hp0 hp)) :
    ∀ i : Nat, D < i + X2.length → i < X1.length →
      pCoeff hp (bpCoeff P i) (D - i) = fZero (hp0 hp) := by
  let m := X1.length
  let g := prodMonic hp X1
  have hg_len : g.length ≤ m + 1 := prodMonic_len hp X1
  have hg_lead : pCoeff hp g m = fOne (hp1 hp) := prodMonic_lead hp X1
  -- Reduce P step-by-step from top x1-degree down to < m!
  have hred : ∀ N : Nat, m ≤ N → ∃ R : BPoly p,
      HasTotDeg hp R D ∧
      (∀ i, N ≤ i → ∀ j, pCoeff hp (bpCoeff R i) j = fZero (hp0 hp)) ∧
      (∀ x1 ∈ X1, ∀ x2 ∈ X2, bpEval hp R x1 x2 = fZero (hp0 hp)) ∧
      (∀ i < m, pCoeff hp (bpCoeff R i) (D - i) = pCoeff hp (bpCoeff P i) (D - i)) := by
    suffices hdesc : ∀ k : Nat, ∃ R : BPoly p,
        HasTotDeg hp R D ∧
        (∀ i, m + k ≤ i → ∀ j, pCoeff hp (bpCoeff R i) j = fZero (hp0 hp)) ∧
        (∀ x1 ∈ X1, ∀ x2 ∈ X2, bpEval hp R x1 x2 = fZero (hp0 hp)) ∧
        (∀ i < m, pCoeff hp (bpCoeff R i) (D - i) = pCoeff hp (bpCoeff P i) (D - i)) by
      intro N hNm
      rcases hdesc (N - m) with ⟨R, h1, h2, h3, h4⟩
      exact ⟨R, h1, fun i hi => h2 i (by omega), h3, h4⟩
    -- Prove hdesc by reverse induction from `P.length` down to `0`!
    -- Even simpler: prove for all `t`, there is `R` with all `x1`-coeffs `>= max m (P.length - t)` zero!
    have hstep : ∀ t : Nat, ∃ R : BPoly p,
        HasTotDeg hp R D ∧
        (∀ i, max m (P.length - t) ≤ i → ∀ j, pCoeff hp (bpCoeff R i) j = fZero (hp0 hp)) ∧
        (∀ x1 ∈ X1, ∀ x2 ∈ X2, bpEval hp R x1 x2 = fZero (hp0 hp)) ∧
        (∀ i < m, pCoeff hp (bpCoeff R i) (D - i) = pCoeff hp (bpCoeff P i) (D - i)) := by
      intro t
      induction t with
      | zero =>
        refine ⟨P, hdeg, ?_, hvan, fun _ _ => rfl⟩
        intro i hi j
        have hlen : P.length ≤ i := by omega
        have hnil : bpCoeff P i = [] := getD_eq_default_of_le P [] hlen
        rw [hnil]; rfl
      | succ t ih =>
        rcases ih with ⟨R, hRdeg, hRhigh, hRvan, hRpres⟩
        by_cases hle : P.length - t ≤ m
        · refine ⟨R, hRdeg, ?_, hRvan, hRpres⟩
          intro i hi; exact hRhigh i (by omega)
        · -- Eliminate index `idx = P.length - t - 1 >= m`, so `s = idx - m`!
          let idx := P.length - t - 1
          let s := idx - m
          have hidx_eq : s + m = idx := by omega
          let c := bpCoeff R idx
          let R' := bpSubShift hp R c g s
          refine ⟨R', ?_, ?_, ?_, ?_⟩
          · -- HasTotDeg hp R' D
            intro i j hgt
            rw [bpCoeff_subShift hp]
            split
            · exact hRdeg i j hgt
            · rename_i hge
              rw [hRdeg i j hgt]
              by_cases hgi : i - s ≤ m
              · have hc0 : pCoeff hp c j = fZero (hp0 hp) := hRdeg idx j (by omega)
                rw [hc0, fMul_zero hp, fSub_self hp]
              · have hg0 : pCoeff hp g (i - s) = fZero (hp0 hp) := pCoeff_ge_len hp (by omega)
                rw [hg0, fZero_mul hp, fSub_self hp]
          · -- All coeffs >= idx are zero
            intro i hi j
            rw [bpCoeff_subShift hp, if_neg (by omega)]
            by_cases hgt_idx : idx < i
            · rw [hRhigh i (by omega) j]
              have hg0 : pCoeff hp g (i - s) = fZero (hp0 hp) := pCoeff_ge_len hp (by omega)
              rw [hg0, fZero_mul hp, fSub_self hp]
            · have hi_eq : i = idx := by omega
              rw [hi_eq]
              have his : idx - s = m := by omega
              rw [his, hg_lead, fOne_mul hp, fSub_self hp]
          · -- Still vanishes on X1 x X2
            intro x1 hx1 x2 hx2
            rw [bpEval_subShift hp R c g s x1 x2 (prodMonic_eval hp X1 x1 hx1)]
            exact hRvan x1 hx1 x2 hx2
          · -- Preserves [x1^i x2^(D-i)] for i < m
            intro i him
            rw [← hRpres i him]
            rw [bpCoeff_subShift hp]
            split
            · rfl
            · rename_i hge
              -- i < m and s <= i, so idx = s + m > i, hence idx + (D - i) > D!
              have hc0 : pCoeff hp c (D - i) = fZero (hp0 hp) := hRdeg idx (D - i) (by omega)
              rw [hc0, fMul_zero hp, fSub, fAdd_comm hp]
              have hneg0 : fNeg (hp0 hp) (fZero (hp0 hp)) = fZero (hp0 hp) := by
                apply fp_ext; simp [fNeg, fZero]
              rw [hneg0, fZero_add hp]
    intro k
    rcases hstep P.length with ⟨R, h1, h2, h3, h4⟩
    exact ⟨R, h1, fun i hi => h2 i (by omega), h3, h4⟩
  -- Now take R with all x1-coefficients >= m equal to 0!
  rcases hred m (Nat.le_refl m) with ⟨R, hRdeg, hRhigh, hRvan, hRpres⟩
  intro i hiD him
  rw [← hRpres i him]
  -- For every x2 in X2, `pTrunc (bpEvalX2 R x2) m` has length m = X1.length and vanishes on X1!
  have hcoeff_van : ∀ x2 ∈ X2, pEval hp (bpCoeff R i) x2 = fZero (hp0 hp) := by
    intro x2 hx2
    let Q := pTrunc hp (bpEvalX2 hp R x2) m
    have hQeq : ∀ r, pCoeff hp Q r = pCoeff hp (bpEvalX2 hp R x2) r := by
      intro r
      by_cases hr : r < m
      · exact pCoeff_pTrunc hp _ m r hr
      · rw [pCoeff_ge_len hp (by rw [pTrunc_len hp]; omega)]
        rw [pCoeff_bpEvalX2 hp]
        have h0 : ∀ j, pCoeff hp (bpCoeff R r) j = fZero (hp0 hp) := hRhigh r (by omega)
        exact (pEval_eq_of_coeff_eq hp (Q := []) h0 x2).symm
    have hQvan : ∀ x1 ∈ X1, pEval hp Q x1 = fZero (hp0 hp) := by
      intro x1 hx1
      rw [pEval_eq_of_coeff_eq hp hQeq x1, pEval_bpEvalX2 hp]
      exact hRvan x1 hx1 x2 hx2
    have hQlen : Q.length ≤ X1.length := by show (pTrunc hp (bpEvalX2 hp R x2) m).length ≤ X1.length; rw [pTrunc_len hp]; exact Nat.le_refl _
    have hQ0 := poly_vanish_eq_zero hp X1 Q hX1 hQlen hQvan i
    rw [hQeq i, pCoeff_bpEvalX2 hp] at hQ0
    exact hQ0
  by_cases hiD : D < i
  · exact hRdeg i (D - i) (by omega)
  -- Now `i ≤ D` and `bpCoeff R i` has all x2-coefficients > D - i equal to 0, and `D - i < X2.length`!
  let T := pTrunc hp (bpCoeff R i) (D - i + 1)
  have hTeq : ∀ j, pCoeff hp T j = pCoeff hp (bpCoeff R i) j := by
    intro j
    by_cases hj : j < D - i + 1
    · exact pCoeff_pTrunc hp _ _ j hj
    · rw [pCoeff_ge_len hp (by rw [pTrunc_len hp]; omega)]
      exact (hRdeg i j (by omega)).symm
  have hTvan : ∀ x2 ∈ X2, pEval hp T x2 = fZero (hp0 hp) := by
    intro x2 hx2
    rw [pEval_eq_of_coeff_eq hp hTeq x2]
    exact hcoeff_van x2 hx2
  have hTlen : T.length ≤ X2.length := by show (pTrunc hp (bpCoeff R i) (D - i + 1)).length ≤ X2.length; rw [pTrunc_len hp]; omega
  have hT0 := poly_vanish_eq_zero hp X2 T hX2 hTlen hTvan (D - i)
  rw [hTeq (D - i)] at hT0
  exact hT0

/-! ## Connecting Top Homogeneous Part of `P` to `legPoly` -/

/-- The top homogeneous part of `prodLin a b B1 * prodLin c d B2` equals the coefficients of
    `(b + a Z)^k * (d + c Z)^k`, which is a nonzero rescaling of `legPoly k (a*d/(b*c))`! -/
private def homPoly (a b : Fp p) : Nat → Poly p
  | 0 => [fOne (hp1 hp)]
  | k + 1 => pMulLin hp b a (homPoly a b k)

private def prodHom (a b c d : Fp p) : Nat → Poly p
  | 0 => [fOne (hp1 hp)]
  | k + 1 => pMulLin hp b a (pMulLin hp d c (prodHom a b c d k))

private theorem topCoeff_bpProdLin (a b : Fp p) (B : List (Fp p)) :
    HasTotDeg hp (bpProdLin hp a b B) B.length := by
  induction B with
  | nil =>
    intro i j hgt
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => rfl
    | succ i => rfl
  | cons u B ih => exact hasTotDeg_mulLinear hp ih

/-- Build `P = prod_{u in B1} (a*x1 + b*x2 - u) * prod_{v in B2} (c*x1 + d*x2 - v)` step by step
    in pairs `(u, v)` (since `|B1| = |B2| = k`)! -/
private def bpPairProd (a b c d : Fp p) : List (Fp p) → List (Fp p) → BPoly p
  | [], _ => [[fOne (hp1 hp)]]
  | _, [] => [[fOne (hp1 hp)]]
  | u :: B1, v :: B2 => bpMulLinear hp a b u (bpMulLinear hp c d v (bpPairProd a b c d B1 B2))

private theorem bpPairProd_totDeg (a b c d : Fp p) :
    ∀ (B1 B2 : List (Fp p)), B1.length = B2.length →
      HasTotDeg hp (bpPairProd hp a b c d B1 B2) (2 * B1.length) := by
  intro B1
  induction B1 with
  | nil =>
    intro B2 _ i j hgt
    cases i with
    | zero => cases j with | zero => omega | succ _ => rfl
    | succ _ => rfl
  | cons u B1 ih =>
    intro B2 hlen
    cases B2 with
    | nil => simp at hlen
    | cons v B2 =>
      simp only [List.length_cons] at hlen ⊢
      have h1 := hasTotDeg_mulLinear hp (a := c) (b := d) (u := v) (ih B2 (by omega))
      have h2 := hasTotDeg_mulLinear hp (a := a) (b := b) (u := u) h1
      have heq : 2 * B1.length + 1 + 1 = 2 * (B1.length + 1) := by omega
      rw [heq] at h2
      exact h2

private theorem bpPairProd_eval_ne_zero (a b c d : Fp p) :
    ∀ (B1 B2 : List (Fp p)), B1.length = B2.length →
      ∀ x1 x2 : Fp p,
        (∀ u ∈ B1, fAdd (hp0 hp) (fMul (hp0 hp) a x1) (fMul (hp0 hp) b x2) ≠ u) →
        (∀ v ∈ B2, fAdd (hp0 hp) (fMul (hp0 hp) c x1) (fMul (hp0 hp) d x2) ≠ v) →
        bpEval hp (bpPairProd hp a b c d B1 B2) x1 x2 ≠ fZero (hp0 hp) := by
  intro B1
  induction B1 with
  | nil =>
    intro B2 _ x1 x2 _ _ h0
    simp only [bpPairProd, bpEval, pEval, fMul_zero hp, fAdd_zero hp] at h0
    have hv : (1 : Nat) = 0 := congrArg Fin.val h0
    omega
  | cons u B1 ih =>
    intro B2 hlen x1 x2 h1 h2 h0
    cases B2 with
    | nil => simp at hlen
    | cons v B2 =>
      simp only [bpPairProd, bpEval_mulLinear' hp] at h0
      cases fMul_eq_zero hp h0 with
      | inl hu => exact h1 u (List.mem_cons_self ..) ((fSub_eq_zero hp).mp hu)
      | inr hrest =>
        cases fMul_eq_zero hp hrest with
        | inl hv => exact h2 v (List.mem_cons_self ..) ((fSub_eq_zero hp).mp hv)
        | inr htail =>
          exact ih B2 (by simp at hlen; omega) x1 x2
            (fun u' hu' => h1 u' (List.mem_cons_of_mem u hu'))
            (fun v' hv' => h2 v' (List.mem_cons_of_mem v hv')) htail

/-- Exact equality between `[x1^i x2^(2k - i)] (bpPairProd B1 B2)` and `pCoeff (prodHom a b c d k) i`! -/
private theorem bpPairProd_topCoeff (a b c d : Fp p) :
    ∀ (B1 B2 : List (Fp p)), B1.length = B2.length →
      ∀ i : Nat, i ≤ 2 * B1.length →
        pCoeff hp (bpCoeff (bpPairProd hp a b c d B1 B2) i) (2 * B1.length - i) =
          pCoeff hp (prodHom hp a b c d B1.length) i := by
  intro B1
  induction B1 with
  | nil =>
    intro B2 _ i hi
    simp only [List.length_nil] at hi
    have hi0 : i = 0 := by omega
    rw [hi0]; rfl
  | cons u B1 ih =>
    intro B2 hlen i hi
    cases B2 with
    | nil => simp at hlen
    | cons v B2 =>
      simp only [List.length_cons] at hlen hi ⊢
      have hlen' : B1.length = B2.length := by omega
      let P0 := bpPairProd hp a b c d B1 B2
      have hdeg0 : HasTotDeg hp P0 (2 * B1.length) := bpPairProd_totDeg hp a b c d B1 B2 hlen'
      let P1 := bpMulLinear hp c d v P0
      have hdeg1 : HasTotDeg hp P1 (2 * B1.length + 1) := hasTotDeg_mulLinear hp hdeg0
      have hlen_hom : ∀ k, (prodHom hp a b c d k).length ≤ 2 * k + 1 := by
        intro k; induction k with
        | zero => simp [prodHom]
        | succ k ihk =>
          show (pMulLin hp b a (pMulLin hp d c (prodHom hp a b c d k))).length ≤ 2 * (k + 1) + 1
          have h1 := pMulLin_len hp b a (pMulLin hp d c (prodHom hp a b c d k))
          have h2 := pMulLin_len hp d c (prodHom hp a b c d k)
          omega
      have hstep1 : ∀ r : Nat, r ≤ 2 * B1.length + 1 →
          pCoeff hp (bpCoeff P1 r) (2 * B1.length + 1 - r) =
            pCoeff hp (pMulLin hp d c (prodHom hp a b c d B1.length)) r := by
        intro r hr
        cases r with
        | zero =>
          simp only [Nat.sub_zero]
          rw [topCoeff_mulLinear hp hdeg0 (by omega), fAdd_zero hp, pCoeff_mulLin_zero hp]
          exact congrArg (fMul (hp0 hp) d) (ih B2 hlen' 0 (by omega))
        | succ r' =>
          rw [pCoeff_mulLin_succ hp]
          by_cases htop : r' + 1 = 2 * B1.length + 1
          · have hsub0 : 2 * B1.length + 1 - (r' + 1) = 0 := by omega
            rw [hsub0, topCoeff_mulLinear hp hdeg0 (by omega), fZero_add hp]
            have hhi : pCoeff hp (prodHom hp a b c d B1.length) (r' + 1) = fZero (hp0 hp) :=
              pCoeff_ge_len hp (by have := hlen_hom B1.length; omega)
            rw [hhi, fMul_zero hp, fZero_add hp]
            have heq : 2 * B1.length - r' = 0 := by omega
            have hB := ih B2 hlen' r' (by omega)
            rw [heq] at hB
            dsimp only
            rw [hB]
          · have hpos : 2 * B1.length + 1 - (r' + 1) = (2 * B1.length - (r' + 1)) + 1 := by omega
            rw [hpos, topCoeff_mulLinear hp hdeg0 (by omega)]
            have hA := ih B2 hlen' (r' + 1) (by omega)
            have hB := ih B2 hlen' r' (by omega)
            have hsub' : 2 * B1.length - r' = (2 * B1.length - (r' + 1)) + 1 := by omega
            rw [hsub'] at hB
            dsimp only
            rw [hA, hB]
      -- Second step: P2 = bpMulLinear a b u P1
      simp only [bpPairProd, prodHom]
      cases i with
      | zero =>
        simp only [Nat.sub_zero]
        have h2k : 2 * (B1.length + 1) = (2 * B1.length + 1) + 1 := by omega
        rw [h2k, topCoeff_mulLinear hp hdeg1 (by omega), fAdd_zero hp, pCoeff_mulLin_zero hp]
        exact congrArg (fMul (hp0 hp) b) (hstep1 0 (by omega))
      | succ i' =>
        rw [pCoeff_mulLin_succ hp]
        by_cases htop : i' + 1 = 2 * (B1.length + 1)
        · have hsub0 : 2 * (B1.length + 1) - (i' + 1) = 0 := by omega
          rw [hsub0, topCoeff_mulLinear hp hdeg1 (by omega), fZero_add hp]
          have hhi : pCoeff hp (pMulLin hp d c (prodHom hp a b c d B1.length)) (i' + 1) = fZero (hp0 hp) := by
            have hlen1 := pMulLin_len hp d c (prodHom hp a b c d B1.length)
            exact pCoeff_ge_len hp (by have := hlen_hom B1.length; omega)
          rw [hhi, fMul_zero hp, fZero_add hp]
          have hsub' : 2 * B1.length + 1 - i' = 0 := by omega
          have hB := hstep1 i' (by omega)
          rw [hsub'] at hB
          dsimp only
          rw [hB]
        · have hpos : 2 * (B1.length + 1) - (i' + 1) = (2 * B1.length + 1 - (i' + 1)) + 1 := by omega
          rw [hpos, topCoeff_mulLinear hp hdeg1 (by omega)]
          have hA := hstep1 (i' + 1) (by omega)
          have hB := hstep1 i' (by omega)
          have hsub' : 2 * B1.length + 1 - i' = (2 * B1.length + 1 - (i' + 1)) + 1 := by omega
          rw [hsub'] at hB
          dsimp only
          rw [hA, hB]

/-- Exact rescaling identity relating `prodHom a b c d k` to `legPoly (a*d/(b*c)) k`! -/
private theorem prodHom_rescale {a b c d : Fp p}
    (hb : b ≠ fZero (hp0 hp)) (hc : c ≠ fZero (hp0 hp)) (hd : d ≠ fZero (hp0 hp))
    (k i : Nat) :
    let t := fMul (hp0 hp) (fMul (hp0 hp) a d) (fInv hp (fMul (hp0 hp) b c))
    let r := fMul (hp0 hp) c (fInv hp d)
    pCoeff hp (prodHom hp a b c d k) i =
      fMul (hp0 hp) (fPow (hp1 hp) (fMul (hp0 hp) b d) k)
        (fMul (hp0 hp) (fPow (hp1 hp) r i) (pCoeff hp (legPoly hp t k) i)) := by
  intro t r
  have hbc : fMul (hp0 hp) b c ≠ fZero (hp0 hp) := fun h =>
    (fMul_eq_zero hp h).elim hb hc
  have hbt : fMul (hp0 hp) (fMul (hp0 hp) b t) r = a := by
    -- b * (a*d * (b*c)^{-1}) * (c * d^{-1}) = a * (b*c * (b*c)^{-1}) * (d * d^{-1}) = a
    simp only [t, r]
    calc fMul (hp0 hp) (fMul (hp0 hp) b (fMul (hp0 hp) (fMul (hp0 hp) a d) (fInv hp (fMul (hp0 hp) b c))))
           (fMul (hp0 hp) c (fInv hp d))
      _ = fMul (hp0 hp) a (fMul (hp0 hp)
            (fMul (hp0 hp) (fMul (hp0 hp) b c) (fInv hp (fMul (hp0 hp) b c)))
            (fMul (hp0 hp) d (fInv hp d))) := by
          -- pure AC of fMul
          let invBC := fInv hp (fMul (hp0 hp) b c)
          let invD := fInv hp d
          show fMul (hp0 hp) (fMul (hp0 hp) b (fMul (hp0 hp) (fMul (hp0 hp) a d) invBC)) (fMul (hp0 hp) c invD) =
               fMul (hp0 hp) a (fMul (hp0 hp) (fMul (hp0 hp) (fMul (hp0 hp) b c) invBC) (fMul (hp0 hp) d invD))
          rw [← fMul_assoc hp b (fMul (hp0 hp) a d) invBC,
              fMul_comm hp b (fMul (hp0 hp) a d),
              fMul_assoc hp a d b, fMul_comm hp d b, ← fMul_assoc hp a b d,
              fMul_assoc hp (fMul (hp0 hp) a b) d invBC,
              fMul_assoc hp a b (fMul (hp0 hp) d invBC),
              fMul_assoc hp a (fMul (hp0 hp) b (fMul (hp0 hp) d invBC)) (fMul (hp0 hp) c invD)]
          congr 1
          rw [fMul_comm hp d invBC, ← fMul_assoc hp b invBC d,
              fMul_assoc hp (fMul (hp0 hp) b invBC) d (fMul (hp0 hp) c invD),
              fMul_comm hp d (fMul (hp0 hp) c invD),
              fMul_assoc hp c invD d, fMul_comm hp invD d,
              ← fMul_assoc hp (fMul (hp0 hp) b invBC) c (fMul (hp0 hp) d invD)]
          congr 1
          rw [fMul_assoc hp b invBC c, fMul_comm hp invBC c, ← fMul_assoc hp b c invBC]
      _ = a := by rw [fMul_fInv hp hbc, fMul_fInv hp hd, fMul_one hp, fMul_one hp]
  have hdr : fMul (hp0 hp) d r = c := by
    simp only [r]
    rw [fMul_comm hp c, ← fMul_assoc hp, fMul_fInv hp hd, fOne_mul hp]
  -- Prove by induction on k!
  -- Actually prove the general step: if `P_i = S * r^i * Q_i`, then
  -- `((b + a X) P)_i = (b * S) * r^i * ((1 + (a/(b*r)) X) Q)_i`!
  have hlin_step : ∀ (α β γ S : Fp p) (P Q : Poly p),
      fMul (hp0 hp) (fMul (hp0 hp) β γ) r = α →
      (∀ j, pCoeff hp P j = fMul (hp0 hp) S (fMul (hp0 hp) (fPow (hp1 hp) r j) (pCoeff hp Q j))) →
      ∀ j, pCoeff hp (pMulLin hp β α P) j =
           fMul (hp0 hp) (fMul (hp0 hp) β S)
             (fMul (hp0 hp) (fPow (hp1 hp) r j) (pCoeff hp (pMulLin hp (fOne (hp1 hp)) γ Q) j)) := by
    intro α β γ S P Q hα hPQ j
    cases j with
    | zero =>
      rw [pCoeff_mulLin_zero hp, pCoeff_mulLin_zero hp, hPQ 0, fOne_mul hp, fPow, fOne_mul hp]
      rw [fMul_assoc hp]
    | succ j' =>
      rw [pCoeff_mulLin_succ hp, pCoeff_mulLin_succ hp, hPQ (j' + 1), hPQ j', fOne_mul hp]
      rw [fMul_add hp, fMul_add hp]
      congr 1
      · rw [fMul_assoc hp β S]
      · -- LHS: α * (S * (r^j' * Q_j'))
        -- RHS: (β * S) * (r^{j'+1} * (γ * Q_j'))
        rw [← hα, fPow]
        let rj := fPow (hp1 hp) r j'
        let q := pCoeff hp Q j'
        calc fMul (hp0 hp) (fMul (hp0 hp) (fMul (hp0 hp) β γ) r) (fMul (hp0 hp) S (fMul (hp0 hp) rj q))
          _ = fMul (hp0 hp) (fMul (hp0 hp) β S) (fMul (hp0 hp) (fMul (hp0 hp) rj r) (fMul (hp0 hp) γ q)) := by
              rw [fMul_assoc hp (fMul (hp0 hp) β γ) r,
                  fMul_assoc hp β γ,
                  ← fMul_assoc hp r S, fMul_comm hp r S, fMul_assoc hp S r,
                  ← fMul_assoc hp γ S, fMul_comm hp γ S, fMul_assoc hp S γ,
                  ← fMul_assoc hp β S]
              congr 1
              rw [fMul_comm hp γ (fMul (hp0 hp) r (fMul (hp0 hp) rj q)),
                  ← fMul_assoc hp r rj q, fMul_comm hp r rj, fMul_assoc hp (fMul (hp0 hp) rj r) q γ,
                  fMul_comm hp q γ]
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => simp [prodHom, legPoly, fPow, pCoeff_cons_zero, fOne_mul hp]
    | succ i => simp [prodHom, legPoly, pCoeff_cons_succ, pCoeff_nil, fMul_zero hp]
  | succ k ih =>
    simp only [prodHom, legPoly]
    have hstep1 := hlin_step c d (fOne (hp1 hp)) (fPow (hp1 hp) (fMul (hp0 hp) b d) k)
      (prodHom hp a b c d k) (legPoly hp t k) (by rw [fMul_one hp]; exact hdr) ih
    have hstep2 := hlin_step a b t (fMul (hp0 hp) d (fPow (hp1 hp) (fMul (hp0 hp) b d) k))
      (pMulLin hp d c (prodHom hp a b c d k))
      (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (legPoly hp t k))
      hbt hstep1
    -- Wait: legPoly has (1 + X)((1 + tX) L), while step2 has (1 + tX)((1 + X) L)! Commute them!
    rw [hstep2 i]
    have hcomm : pCoeff hp (pMulLin hp (fOne (hp1 hp)) t
        (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp)) (legPoly hp t k))) i =
        pCoeff hp (pMulLin hp (fOne (hp1 hp)) (fOne (hp1 hp))
        (pMulLin hp (fOne (hp1 hp)) t (legPoly hp t k))) i := pCoeff_mulLin_comm hp ..
    rw [hcomm]
    congr 1
    rw [fPow, ← fMul_assoc hp, fMul_comm hp (fPow (hp1 hp) (fMul (hp0 hp) b d) k)]

/-! ## Main Theorems: DeVos's Choosability in `Z_p` Conjecture for `n = 1` and `n = 2` -/

/-- **DeVos's Choosability in `Z_p` Conjecture for `n = 1` (All Primes `p`, All `0 <= k <= p - 2`)**:
    Every invertible `1 x 1` matrix `(a)` over `Z_p` is `(k + 2, p - k)`-choosable. -/
theorem devos_choosability_n1 {p : Nat} (hp : IsPrime p) {k : Nat} (hk : k + 2 ≤ p)
    (a : Fp p) (ha : a ≠ fZero (hp0 hp))
    (X Y : List (Fp p)) (hX : X.Nodup) (hY : Y.Nodup)
    (hXlen : X.length = k + 2) (hYlen : Y.length = p - k) :
    ∃ x ∈ X, fMul (hp0 hp) a x ∈ Y := by
  have hgt : p < X.length + Y.length := by omega
  rcases affine_pigeonhole hp ha hX hY hgt (c := fZero (hp0 hp)) with ⟨x, hx, hax⟩
  rw [fAdd_zero hp] at hax
  exact ⟨x, hx, hax⟩

/-- Core `n = 2` theorem under `2 * k <= p - 2`. -/
private theorem devos_choosability_n2_half {p : Nat} (hp : IsPrime p) {k : Nat} (h2k : 2 * k + 2 ≤ p)
    (a b c d : Fp p)
    (hdet : fSub (hp0 hp) (fMul (hp0 hp) a d) (fMul (hp0 hp) b c) ≠ fZero (hp0 hp))
    (X1 X2 Y1 Y2 : List (Fp p))
    (hX1 : X1.Nodup) (hX2 : X2.Nodup) (hY1 : Y1.Nodup) (hY2 : Y2.Nodup)
    (hX1len : X1.length = k + 2) (hX2len : X2.length = k + 2)
    (hY1len : Y1.length = p - k) (hY2len : Y2.length = p - k) :
    ∃ x1 ∈ X1, ∃ x2 ∈ X2,
      fAdd (hp0 hp) (fMul (hp0 hp) a x1) (fMul (hp0 hp) b x2) ∈ Y1 ∧
      fAdd (hp0 hp) (fMul (hp0 hp) c x1) (fMul (hp0 hp) d x2) ∈ Y2 := by
  -- Case 0: k = 0 (Y1, Y2 contain all of Fp p)
  cases k with
  | zero =>
    have hX1ne : X1 ≠ [] := by intro h; rw [h] at hX1len; simp at hX1len
    have hX2ne : X2 ≠ [] := by intro h; rw [h] at hX2len; simp at hX2len
    cases X1 with
    | nil => exact absurd rfl hX1ne
    | cons x1 _ =>
      cases X2 with
      | nil => exact absurd rfl hX2ne
      | cons x2 _ =>
        have hY1all := nodup_length_eq_mem_all hY1 (fun z _ => mem_allFin z) (by rw [length_allFin]; omega)
        have hY2all := nodup_length_eq_mem_all hY2 (fun z _ => mem_allFin z) (by rw [length_allFin]; omega)
        exact ⟨x1, List.mem_cons_self .., x2, List.mem_cons_self ..,
               hY1all _ (mem_allFin _), hY2all _ (mem_allFin _)⟩
  | succ k' =>
    let k := k' + 1
    have hgt1 : p < X1.length + Y1.length := by omega
    have hgt2 : p < X2.length + Y2.length := by omega
    have hgt12 : p < X1.length + Y2.length := by omega
    have hgt21 : p < X2.length + Y1.length := by omega
    -- Case 1: any entry of A is zero -> two applications of affine_pigeonhole!
    by_cases ha : a = fZero (hp0 hp)
    · have hbc : fMul (hp0 hp) b c ≠ fZero (hp0 hp) := by
        intro h0; rw [ha, fZero_mul hp, h0, fSub_self hp] at hdet; exact hdet rfl
      have hb : b ≠ fZero (hp0 hp) := fun h => hbc (by rw [h, fZero_mul hp])
      have hc : c ≠ fZero (hp0 hp) := fun h => hbc (by rw [h, fMul_zero hp])
      rcases affine_pigeonhole hp hb hX2 hY1 hgt21 (c := fZero (hp0 hp)) with ⟨x2, hx2, hbx2⟩
      rw [fAdd_zero hp] at hbx2
      rcases affine_pigeonhole hp hc hX1 hY2 hgt12 (c := fMul (hp0 hp) d x2) with ⟨x1, hx1, hcx1⟩
      exact ⟨x1, hx1, x2, hx2, by rw [ha, fZero_mul hp, fZero_add hp]; exact hbx2, hcx1⟩
    by_cases hb : b = fZero (hp0 hp)
    · have had : fMul (hp0 hp) a d ≠ fZero (hp0 hp) := by
        intro h0; rw [hb, fZero_mul hp, h0, fSub_self hp] at hdet; exact hdet rfl
      have hd : d ≠ fZero (hp0 hp) := fun h => had (by rw [h, fMul_zero hp])
      rcases affine_pigeonhole hp ha hX1 hY1 hgt1 (c := fZero (hp0 hp)) with ⟨x1, hx1, hax1⟩
      rw [fAdd_zero hp] at hax1
      rcases affine_pigeonhole hp hd hX2 hY2 hgt2 (c := fMul (hp0 hp) c x1) with ⟨x2, hx2, hdx2⟩
      rw [fAdd_comm hp] at hdx2
      exact ⟨x1, hx1, x2, hx2, by rw [hb, fZero_mul hp, fAdd_zero hp]; exact hax1, hdx2⟩
    by_cases hc : c = fZero (hp0 hp)
    · have had : fMul (hp0 hp) a d ≠ fZero (hp0 hp) := by
        intro h0; rw [hc, fMul_zero hp, h0, fSub_self hp] at hdet; exact hdet rfl
      have hd : d ≠ fZero (hp0 hp) := fun h => had (by rw [h, fMul_zero hp])
      rcases affine_pigeonhole hp hd hX2 hY2 hgt2 (c := fZero (hp0 hp)) with ⟨x2, hx2, hdx2⟩
      rw [fAdd_zero hp] at hdx2
      rcases affine_pigeonhole hp ha hX1 hY1 hgt1 (c := fMul (hp0 hp) b x2) with ⟨x1, hx1, hax1⟩
      exact ⟨x1, hx1, x2, hx2, hax1, by rw [hc, fZero_mul hp, fZero_add hp]; exact hdx2⟩
    by_cases hd : d = fZero (hp0 hp)
    · -- a, b, c != 0 and d = 0
      rcases affine_pigeonhole hp hc hX1 hY2 hgt12 (c := fZero (hp0 hp)) with ⟨x1, hx1, hcx1⟩
      rw [fAdd_zero hp] at hcx1
      rcases affine_pigeonhole hp hb hX2 hY1 hgt21 (c := fMul (hp0 hp) a x1) with ⟨x2, hx2, hbx2⟩
      rw [fAdd_comm hp] at hbx2
      exact ⟨x1, hx1, x2, hx2, hbx2, by rw [hd, fZero_mul hp, fAdd_zero hp]; exact hcx1⟩
    -- Case 2: a, b, c, d all nonzero! Proof by contradiction via 2D CN + Legendre ODE.
    apply Classical.byContradiction
    intro hno
    -- Define complements B1 = Fp \ Y1, B2 = Fp \ Y2 of length k
    let B1 := (allFin p).filter (fun z => z ∉ Y1)
    let B2 := (allFin p).filter (fun z => z ∉ Y2)
    have hcomp_len : ∀ Y : List (Fp p), Y.Nodup → Y.length = p - k →
        ((allFin p).filter (fun z => z ∉ Y)).length = k := by
      intro Y hYnd hYlen
      have hpart_gen : ∀ (l : List (Fp p)),
          (l.filter (fun z => decide (z ∈ Y))).length + (l.filter (fun z => decide (z ∉ Y))).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases ha : a ∈ Y
          · have h1 : decide (a ∈ Y) = true := decide_eq_true ha
            have h2 : decide (a ∉ Y) = false := decide_eq_false (fun h => h ha)
            rw [h1, h2]; simp only [ite_true, ite_false, Bool.false_eq_true, List.length_cons]; omega
          · have h1 : decide (a ∈ Y) = false := decide_eq_false ha
            have h2 : decide (a ∉ Y) = true := decide_eq_true ha
            rw [h1, h2]; simp only [ite_true, ite_false, Bool.false_eq_true, List.length_cons]; omega
      have hpart : ((allFin p).filter (fun z => z ∈ Y)).length +
                   ((allFin p).filter (fun z => z ∉ Y)).length = p := by
        simpa [length_allFin] using hpart_gen (allFin p)
      have hnd_filter : ∀ (f : Fp p → Bool) (l : List (Fp p)), l.Nodup → (l.filter f).Nodup := by
        intro f l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t ih =>
          intro hnd
          have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons]
          cases hf : f a
          · exact ih ht
          · exact List.nodup_cons.mpr ⟨fun h => ha (List.mem_filter.mp h).1, ih ht⟩
      have hfil_eq : ((allFin p).filter (fun z => z ∈ Y)).length = Y.length := by
        have hnd1 : ((allFin p).filter (fun z => z ∈ Y)).Nodup :=
          hnd_filter _ _ (List.nodup_finRange p)
        have h1 := nodup_length_le_of_subset hnd1 (fun z hz => (List.mem_filter.mp hz).2 |> of_decide_eq_true)
        have h2 := nodup_length_le_of_subset hYnd (fun z hz =>
          List.mem_filter.mpr ⟨mem_allFin z, decide_eq_true hz⟩)
        omega
      omega
    have hB1len : B1.length = k := hcomp_len Y1 hY1 hY1len
    have hB2len : B2.length = k := hcomp_len Y2 hY2 hY2len
    let P := bpPairProd hp a b c d B1 B2
    have hPdeg : HasTotDeg hp P (2 * k) := by
      have h := bpPairProd_totDeg hp a b c d B1 B2 (by omega)
      rw [hB1len] at h; exact h
    have hPvan : ∀ x1 ∈ X1, ∀ x2 ∈ X2, bpEval hp P x1 x2 = fZero (hp0 hp) := by
      intro x1 hx1 x2 hx2
      apply Classical.byContradiction
      intro hne0
      have hnotin : ∀ Y : List (Fp p), ∀ z : Fp p,
          (∀ u ∈ (allFin p).filter (fun w => w ∉ Y), z ≠ u) → z ∈ Y := by
        intro Y z hz
        apply Classical.byContradiction
        intro hnotY
        exact hz z (List.mem_filter.mpr ⟨mem_allFin z, decide_eq_true hnotY⟩) rfl
      -- Wait: if P(x1, x2) != 0, then a*x1+b*x2 not in B1 AND c*x1+d*x2 not in B2!
      -- Equivalently, by contrapositive of bpPairProd_eval_ne_zero:
      -- actually if either is in B1 or B2, P(x1, x2) = 0!
      have hpair_zero : ∀ (L1 L2 : List (Fp p)), L1.length = L2.length →
          ((∃ u ∈ L1, fAdd (hp0 hp) (fMul (hp0 hp) a x1) (fMul (hp0 hp) b x2) = u) ∨
           (∃ v ∈ L2, fAdd (hp0 hp) (fMul (hp0 hp) c x1) (fMul (hp0 hp) d x2) = v)) →
          bpEval hp (bpPairProd hp a b c d L1 L2) x1 x2 = fZero (hp0 hp) := by
        intro L1
        induction L1 with
        | nil =>
          intro L2 hlen hor
          cases L2 with
          | nil => rcases hor with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
          | cons _ _ => simp at hlen
        | cons u L1 ih =>
          intro L2 hlen hor
          cases L2 with
          | nil => simp at hlen
          | cons v L2 =>
            simp only [bpPairProd, bpEval_mulLinear' hp]
            rcases hor with ⟨u', hu', heq⟩ | ⟨v', hv', heq⟩
            · cases List.mem_cons.mp hu' with
              | inl h =>
                rw [← h, heq, fSub_self hp, fZero_mul hp]
              | inr h =>
                rw [ih L2 (by simp at hlen; omega) (Or.inl ⟨u', h, heq⟩), fMul_zero hp, fMul_zero hp]
            · cases List.mem_cons.mp hv' with
              | inl h =>
                rw [← h, heq, fSub_self hp, fZero_mul hp, fMul_zero hp]
              | inr h =>
                rw [ih L2 (by simp at hlen; omega) (Or.inr ⟨v', h, heq⟩), fMul_zero hp, fMul_zero hp]
      have h1in : fAdd (hp0 hp) (fMul (hp0 hp) a x1) (fMul (hp0 hp) b x2) ∈ Y1 := by
        apply Classical.byContradiction
        intro hnot
        exact hne0 (hpair_zero B1 B2 (by omega)
          (Or.inl ⟨_, List.mem_filter.mpr ⟨mem_allFin _, decide_eq_true hnot⟩, rfl⟩))
      have h2in : fAdd (hp0 hp) (fMul (hp0 hp) c x1) (fMul (hp0 hp) d x2) ∈ Y2 := by
        apply Classical.byContradiction
        intro hnot
        exact hne0 (hpair_zero B1 B2 (by omega)
          (Or.inr ⟨_, List.mem_filter.mpr ⟨mem_allFin _, decide_eq_true hnot⟩, rfl⟩))
      exact hno ⟨x1, hx1, x2, hx2, h1in, h2in⟩
    -- Apply 2D Combinatorial Nullstellensatz at i = k and i = k + 1!
    have hCNk := comb_nullstellensatz_2d hp hPdeg hX1 hX2 hPvan k (by omega) (by omega)
    have hCNk1 := comb_nullstellensatz_2d hp hPdeg hX1 hX2 hPvan (k + 1) (by omega) (by omega)
    -- Rewrite to prodHom coefficients!
    have htop_k := bpPairProd_topCoeff hp a b c d B1 B2 (by omega) k (by omega)
    have htop_k1 := bpPairProd_topCoeff hp a b c d B1 B2 (by omega) (k + 1) (by omega)
    rw [hB1len] at htop_k htop_k1
    rw [htop_k] at hCNk
    rw [htop_k1] at hCNk1
    -- Rescale to legPoly coefficients!
    let t := fMul (hp0 hp) (fMul (hp0 hp) a d) (fInv hp (fMul (hp0 hp) b c))
    let r := fMul (hp0 hp) c (fInv hp d)
    have hbd_ne : fMul (hp0 hp) b d ≠ fZero (hp0 hp) := fun h => (fMul_eq_zero hp h).elim hb hd
    have hr_ne : r ≠ fZero (hp0 hp) := fun h => (fMul_eq_zero hp h).elim hc (fInv_ne_zero hp hd)
    have ht_ne : t ≠ fZero (hp0 hp) := by
      have had_ne : fMul (hp0 hp) a d ≠ fZero (hp0 hp) := fun h => (fMul_eq_zero hp h).elim ha hd
      have hbc_ne : fMul (hp0 hp) b c ≠ fZero (hp0 hp) := fun h => (fMul_eq_zero hp h).elim hb hc
      exact fun h => (fMul_eq_zero hp h).elim had_ne (fInv_ne_zero hp hbc_ne)
    have hresc_k := prodHom_rescale hp (a := a) hb hc hd k k
    have hresc_k1 := prodHom_rescale hp (a := a) hb hc hd k (k + 1)
    dsimp only at hresc_k hresc_k1
    rw [hresc_k] at hCNk
    rw [hresc_k1] at hCNk1
    have hCk : pCoeff hp (legPoly hp t k) k = fZero (hp0 hp) := by
      cases fMul_eq_zero hp hCNk with
      | inl h0 => exact absurd h0 (fPow_ne_zero hp hbd_ne k)
      | inr h1 =>
        cases fMul_eq_zero hp h1 with
        | inl h0 => exact absurd h0 (fPow_ne_zero hp hr_ne k)
        | inr h2 => exact h2
    have hCk1 : pCoeff hp (legPoly hp t k) (k + 1) = fZero (hp0 hp) := by
      cases fMul_eq_zero hp hCNk1 with
      | inl h0 => exact absurd h0 (fPow_ne_zero hp hbd_ne k)
      | inr h1 =>
        cases fMul_eq_zero hp h1 with
        | inl h0 => exact absurd h0 (fPow_ne_zero hp hr_ne (k + 1))
        | inr h2 => exact h2
    exact legPoly_not_both_zero hp ht_ne (by omega) (by omega) hCk hCk1

/-- **DeVos's Choosability in `Z_p` Conjecture for `n = 2` (All Primes `p`, All `0 <= k <= p - 2`)**:
    Every invertible `2 x 2` matrix `A = ((a, b), (c, d))` over `Z_p` (with `a*d - b*c != 0`)
    is `(k + 2, p - k)`-choosable. -/
theorem devos_choosability_n2 {p : Nat} (hp : IsPrime p) {k : Nat} (hk : k + 2 ≤ p)
    (a b c d : Fp p)
    (hdet : fSub (hp0 hp) (fMul (hp0 hp) a d) (fMul (hp0 hp) b c) ≠ fZero (hp0 hp))
    (X1 X2 Y1 Y2 : List (Fp p))
    (hX1 : X1.Nodup) (hX2 : X2.Nodup) (hY1 : Y1.Nodup) (hY2 : Y2.Nodup)
    (hX1len : X1.length = k + 2) (hX2len : X2.length = k + 2)
    (hY1len : Y1.length = p - k) (hY2len : Y2.length = p - k) :
    ∃ x1 ∈ X1, ∃ x2 ∈ X2,
      fAdd (hp0 hp) (fMul (hp0 hp) a x1) (fMul (hp0 hp) b x2) ∈ Y1 ∧
      fAdd (hp0 hp) (fMul (hp0 hp) c x1) (fMul (hp0 hp) d x2) ∈ Y2 := by
  by_cases hhalf : 2 * k + 2 ≤ p
  · exact devos_choosability_n2_half hp hhalf a b c d hdet X1 X2 Y1 Y2 hX1 hX2 hY1 hY2
      hX1len hX2len hY1len hY2len
  · -- Duality: apply `devos_choosability_n2_half` to `A^{-1}` with `k' = p - 2 - k`!
    let k' := p - 2 - k
    have h2k' : 2 * k' + 2 ≤ p := by omega
    let det := fSub (hp0 hp) (fMul (hp0 hp) a d) (fMul (hp0 hp) b c)
    let invDet := fInv hp det
    let a' := fMul (hp0 hp) invDet d
    let b' := fMul (hp0 hp) invDet (fNeg (hp0 hp) b)
    let c' := fMul (hp0 hp) invDet (fNeg (hp0 hp) c)
    let d' := fMul (hp0 hp) invDet a
    have hdet' : fSub (hp0 hp) (fMul (hp0 hp) a' d') (fMul (hp0 hp) b' c') ≠ fZero (hp0 hp) := by
      -- det(A^{-1}) = invDet^2 * (d*a - (-b)*(-c)) = invDet^2 * det = invDet != 0
      have hneg_neg : fMul (hp0 hp) (fNeg (hp0 hp) b) (fNeg (hp0 hp) c) = fMul (hp0 hp) b c := by
        rw [fNeg_mul hp, fMul_neg hp]
        -- -(-x) = x
        have hnn : ∀ x : Fp p, fNeg (hp0 hp) (fNeg (hp0 hp) x) = x := by
          intro x
          have h1 := fAdd_neg hp (fNeg (hp0 hp) x)
          have h2 := fNeg_add hp x
          have h3 := congrArg (fAdd (hp0 hp) x) h1
          rw [← fAdd_assoc hp, fAdd_neg hp, fZero_add hp, fAdd_zero hp] at h3
          exact h3
        exact hnn _
      have heq : fSub (hp0 hp) (fMul (hp0 hp) a' d') (fMul (hp0 hp) b' c') = invDet := by
        have h1 : fMul (hp0 hp) a' d' = fMul (hp0 hp) (fMul (hp0 hp) invDet invDet) (fMul (hp0 hp) a d) := by
          simp only [a', d']
          rw [fMul_assoc hp invDet d, fMul_comm hp d (fMul (hp0 hp) invDet a),
              fMul_assoc hp invDet a d, ← fMul_assoc hp invDet invDet]
        have h2 : fMul (hp0 hp) b' c' = fMul (hp0 hp) (fMul (hp0 hp) invDet invDet) (fMul (hp0 hp) b c) := by
          simp only [b', c']
          rw [fMul_assoc hp invDet (fNeg (hp0 hp) b),
              fMul_comm hp (fNeg (hp0 hp) b) (fMul (hp0 hp) invDet (fNeg (hp0 hp) c)),
              fMul_assoc hp invDet (fNeg (hp0 hp) c) (fNeg (hp0 hp) b),
              fMul_comm hp (fNeg (hp0 hp) c) (fNeg (hp0 hp) b), hneg_neg,
              ← fMul_assoc hp invDet invDet]
        rw [h1, h2, ← fMul_sub hp, fMul_assoc hp invDet invDet det, fInv_fMul hp hdet, fMul_one hp]
      rw [heq]
      exact fInv_ne_zero hp hdet
    rcases devos_choosability_n2_half hp h2k' a' b' c' d' hdet' Y1 Y2 X1 X2 hY1 hY2 hX1 hX2
        (by omega) (by omega) (by omega) (by omega) with ⟨y1, hy1, y2, hy2, hx1, hx2⟩
    let x1 := fAdd (hp0 hp) (fMul (hp0 hp) a' y1) (fMul (hp0 hp) b' y2)
    let x2 := fAdd (hp0 hp) (fMul (hp0 hp) c' y1) (fMul (hp0 hp) d' y2)
    -- Verify A * x = y!
    have hAx1 : fAdd (hp0 hp) (fMul (hp0 hp) a x1) (fMul (hp0 hp) b x2) = y1 := by
      simp only [x1, x2, a', b', c', d']
      rw [fMul_add hp, fMul_add hp, fMul_neg hp, fMul_neg hp]
      -- a*(invDet*d*y1) + b*(-invDet*c*y1) = invDet*(a*d - b*c)*y1 = y1
      -- a*(-invDet*b*y2) + b*(invDet*a*y2) = 0
      have hterm1 : fAdd (hp0 hp)
          (fMul (hp0 hp) a (fMul (hp0 hp) (fMul (hp0 hp) invDet d) y1))
          (fMul (hp0 hp) b (fMul (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) invDet c)) y1)) = y1 := by
        rw [fNeg_mul hp, fMul_neg hp]
        have hL : fMul (hp0 hp) a (fMul (hp0 hp) (fMul (hp0 hp) invDet d) y1) =
                  fMul (hp0 hp) invDet (fMul (hp0 hp) (fMul (hp0 hp) a d) y1) := by
          rw [← fMul_assoc hp, ← fMul_assoc hp, fMul_comm hp a invDet, fMul_assoc hp invDet a d, fMul_assoc hp]
        have hR : fMul (hp0 hp) b (fMul (hp0 hp) (fMul (hp0 hp) invDet c) y1) =
                  fMul (hp0 hp) invDet (fMul (hp0 hp) (fMul (hp0 hp) b c) y1) := by
          rw [← fMul_assoc hp, ← fMul_assoc hp, fMul_comm hp b invDet, fMul_assoc hp invDet b c, fMul_assoc hp]
        rw [hL, hR, ← fSub, ← fMul_sub hp, ← fSub_mul hp, ← fMul_assoc hp, fInv_fMul hp hdet, fOne_mul hp]
      have hterm2 : fAdd (hp0 hp)
          (fMul (hp0 hp) a (fMul (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) invDet b)) y2))
          (fMul (hp0 hp) b (fMul (hp0 hp) (fMul (hp0 hp) invDet a) y2)) = fZero (hp0 hp) := by
        rw [fNeg_mul hp, fMul_neg hp]
        have hEq : fMul (hp0 hp) a (fMul (hp0 hp) (fMul (hp0 hp) invDet b) y2) =
                   fMul (hp0 hp) b (fMul (hp0 hp) (fMul (hp0 hp) invDet a) y2) := by
          rw [← fMul_assoc hp, ← fMul_assoc hp, ← fMul_assoc hp, ← fMul_assoc hp]
          congr 1
          rw [fMul_comm hp a invDet, fMul_assoc hp invDet a b, fMul_comm hp a b,
              ← fMul_assoc hp invDet b a, fMul_comm hp invDet b]
        rw [hEq, fNeg_add hp]
      let u1 := fMul (hp0 hp) a (fMul (hp0 hp) (fMul (hp0 hp) invDet d) y1)
      let u2 := fMul (hp0 hp) a (fMul (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) invDet b)) y2)
      let v1 := fMul (hp0 hp) b (fMul (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) invDet c)) y1)
      let v2 := fMul (hp0 hp) b (fMul (hp0 hp) (fMul (hp0 hp) invDet a) y2)
      calc fAdd (hp0 hp) (fAdd (hp0 hp) u1 u2) (fAdd (hp0 hp) v1 v2)
        _ = fAdd (hp0 hp) (fAdd (hp0 hp) u1 v1) (fAdd (hp0 hp) u2 v2) := by
            rw [fAdd_assoc hp u1 u2, fAdd_assoc hp u1 v1]
            congr 1
            rw [← fAdd_assoc hp u2 v1 v2, fAdd_comm hp u2 v1, fAdd_assoc hp v1 u2 v2]
        _ = y1 := by rw [hterm1, hterm2, fAdd_zero hp]
    have hAx2 : fAdd (hp0 hp) (fMul (hp0 hp) c x1) (fMul (hp0 hp) d x2) = y2 := by
      simp only [x1, x2, a', b', c', d']
      rw [fMul_add hp, fMul_add hp, fMul_neg hp, fMul_neg hp]
      have hterm1 : fAdd (hp0 hp)
          (fMul (hp0 hp) c (fMul (hp0 hp) (fMul (hp0 hp) invDet d) y1))
          (fMul (hp0 hp) d (fMul (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) invDet c)) y1)) = fZero (hp0 hp) := by
        rw [fNeg_mul hp, fMul_neg hp]
        have hEq : fMul (hp0 hp) c (fMul (hp0 hp) (fMul (hp0 hp) invDet d) y1) =
                   fMul (hp0 hp) d (fMul (hp0 hp) (fMul (hp0 hp) invDet c) y1) := by
          rw [← fMul_assoc hp, ← fMul_assoc hp, ← fMul_assoc hp, ← fMul_assoc hp]
          congr 1
          rw [fMul_comm hp c invDet, fMul_assoc hp invDet c d, fMul_comm hp c d,
              ← fMul_assoc hp invDet d c, fMul_comm hp invDet d]
        rw [hEq, fAdd_neg hp]
      have hterm2 : fAdd (hp0 hp)
          (fMul (hp0 hp) c (fMul (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) invDet b)) y2))
          (fMul (hp0 hp) d (fMul (hp0 hp) (fMul (hp0 hp) invDet a) y2)) = y2 := by
        rw [fNeg_mul hp, fMul_neg hp, fAdd_comm hp]
        have hL : fMul (hp0 hp) d (fMul (hp0 hp) (fMul (hp0 hp) invDet a) y2) =
                  fMul (hp0 hp) invDet (fMul (hp0 hp) (fMul (hp0 hp) a d) y2) := by
          rw [← fMul_assoc hp, ← fMul_assoc hp, fMul_comm hp d invDet, fMul_assoc hp invDet d a,
              fMul_comm hp d a, fMul_assoc hp]
        have hR : fMul (hp0 hp) c (fMul (hp0 hp) (fMul (hp0 hp) invDet b) y2) =
                  fMul (hp0 hp) invDet (fMul (hp0 hp) (fMul (hp0 hp) b c) y2) := by
          rw [← fMul_assoc hp, ← fMul_assoc hp, fMul_comm hp c invDet, fMul_assoc hp invDet c b,
              fMul_comm hp c b, fMul_assoc hp]
        rw [hL, hR, ← fSub, ← fMul_sub hp, ← fSub_mul hp, ← fMul_assoc hp, fInv_fMul hp hdet, fOne_mul hp]
      let u1 := fMul (hp0 hp) c (fMul (hp0 hp) (fMul (hp0 hp) invDet d) y1)
      let u2 := fMul (hp0 hp) c (fMul (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) invDet b)) y2)
      let v1 := fMul (hp0 hp) d (fMul (hp0 hp) (fNeg (hp0 hp) (fMul (hp0 hp) invDet c)) y1)
      let v2 := fMul (hp0 hp) d (fMul (hp0 hp) (fMul (hp0 hp) invDet a) y2)
      calc fAdd (hp0 hp) (fAdd (hp0 hp) u1 u2) (fAdd (hp0 hp) v1 v2)
        _ = fAdd (hp0 hp) (fAdd (hp0 hp) u1 v1) (fAdd (hp0 hp) u2 v2) := by
            rw [fAdd_assoc hp u1 u2, fAdd_assoc hp u1 v1]
            congr 1
            rw [← fAdd_assoc hp u2 v1 v2, fAdd_comm hp u2 v1, fAdd_assoc hp v1 u2 v2]
        _ = y2 := by rw [hterm1, hterm2, fZero_add hp]
    exact ⟨x1, hx1, x2, hx2, hAx1 ▸ hy1, hAx2 ▸ hy2⟩

end FpAlgebra

end DeVosZpChoosability

#print axioms DeVosZpChoosability.devos_choosability_n1
#print axioms DeVosZpChoosability.devos_choosability_n2
