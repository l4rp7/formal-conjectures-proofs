/-
  Barely Lonely Runners and Sum-Free Speed Sets (Yi-Gill-Kim-Bu Conjecture 1.20)
  ===============================================================================
  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
  Toolchain: Pure Lean 4 v4.33.1 (zero Mathlib, zero external imports, zero sorry)
  Reference: H. Yi, K. Gill, R. Kim, and B. Bu, "Barely lonely runners: four to seven
             speeds and short odd relations", arXiv:2610.40694v3 (3 Dec 2026),
             Conjecture 1.20; Left to Solve `barely-lonely-runners-sum-triple`.

  Conjecture 1.20 (Open for n >= 8):
    For every n >= 4, every set V of n distinct positive integers with
      ML(V) := sup_{t in R} min_{v in V} ||v * t|| < 1 / n
    contains three distinct elements a, b, c in V with a + b = c.
    Equivalently, every distinct-sum-free set V of n >= 4 positive integers has ML(V) >= 1 / n.

  Formalized Theorems (100% Pure Lean 4 v4.33.1, zero Mathlib):
    1. Exact Archimedean Ordered Field bridge (`ArchimedeanOrderedField R`):
       - Every rational witness `t = r / s` certifying `||v * (r/s)|| >= p/q`
         lifts unconditionally to `t = ofNat r * inv (ofNat s) in R` (e.g. R = ℝ).
       - Every closed rational interval cover of `[0, 1/2]` at threshold `p/q`
         lifts by reflection/periodicity to ALL `t in R` (`ML(V) <= p/q` over ℝ).
    2. Theorem 1 (`divisibility_obstruction`, `divisibility_obstruction_n`,
       `odd_speeds_ml_ge_half`, `not_div_three_ml_ge_third`):
       If `2 <= q <= n` divides no `v in V`, then `ML(V) >= 1/q >= 1/n`.
    3. Theorem 2 (`dilated_modular_lower_bound`, `dilated_modular_middle_third`,
       `dilated_modular_middle_third_n`):
       If `d <= (k * v) % m <= m - d` for all `v in V`, then `ML(V) >= d / m`.
       For `m >= 4`, `r = m / 3 + 1`, if `r <= (k * v) % m <= m - r` for all `v in V`,
       then `V` is strictly sum-free and `ML(V) >= r / m > 1 / 3 >= 1 / n` (all `n >= 3`).
    4. Theorem 3 (`hybrid_interval_lacunary_general`, `hybrid_interval_lacunary_conjecture_1_20`,
       `pure_lacunary_conjecture_1_20`):
       Unifies a dense head interval `A ⊆ [a, M]` with a lacunary tail `B = [b_1, ..., b_r]`
       at arbitrary threshold `p / q` (`0 < 2p < q`), via exact nested rational intervals:
         - Head condition: `0 < a`, `0 < M`, `p * M < (q - p) * a`
         - Bridge condition (if `B = b_1 :: _`): `b_1 * ((q - p) * a - p * M) >= 2 * (q - p) * a * M`
         - Lacunary tail step: `(q - 2 * p) * b_{j+1} >= 2 * (q - p) * b_j`
       Specializing to `p = 1, q = n` (`n >= 3`) yields an explicit rational witness `t*`
       certifying `ML(A ++ B) >= 1 / n` (extending Pandey 2009 / Barajas-Serra 2008 from
       pure lacunary `1/(n+1)` to hybrid head-interval + lacunary at the stronger `1/n` threshold).
    5. Theorem 4 (`interval_sum_free_sharp_bound`, `interval_sum_free_conjecture_1_20`):
       Every `V ⊆ [a, M]` with `0 < a` and `M < 2 * a` is strictly sum-free and
       satisfies `ML(V) >= a / (a + M) > 1 / 3 >= 1 / n` (all `n >= 3`).
    6. Theorem 5 (`sharp_boundary_1_2_6_11`, `barely_lonely_1_2_3_4`):
       - `V_0 = [1, 2, 6, 11]` is distinct-sum-free with exact `ML(V_0) = 1 / 4` over EVERY
         `ArchimedeanOrderedField R` (proving the strict `< 1/n` in Conjecture 1.20 is sharp).
       - `V_1 = [1, 2, 3, 4]` has distinct sum triple `1 + 2 = 3` and satisfies
         `ML(V_1) <= 1 / 5 < 1 / 4` over EVERY `ArchimedeanOrderedField R`.
-/

namespace BarelyLonelyRunners

/-! ## Section 1: Sum-Free Predicates and Exact Rational Distance to Nearest Integer -/

/-- Strictly sum-free: no `a, b, c ∈ V` satisfy `a + b = c` (even with `a = b`). -/
def StrictlySumFree (V : List Nat) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a + b ≠ c

/-- Distinct-sum-free (Conjecture 1.20): no three distinct `a, b, c ∈ V` satisfy `a + b = c`. -/
def DistinctSumFree (V : List Nat) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c → a + b ≠ c

theorem strictlySumFree_implies_distinctSumFree {V : List Nat}
    (h : StrictlySumFree V) : DistinctSumFree V :=
  fun a ha b hb c hc _ _ _ => h a ha b hb c hc

/-- Distance of `v * (r / s)` to the nearest integer, scaled by `s`:
    `distToIntScaled v r s = min ((v * r) % s) (s - (v * r) % s)`. -/
def distToIntScaled (v r s : Nat) : Nat :=
  Nat.min ((v * r) % s) (s - (v * r) % s)

/-- Exact integer-scaled predicate `||v * (r / s)|| >= p / q` (for `s > 0, q > 0`):
    `s * p <= q * min ((v * r) % s) (s - (v * r) % s)`. -/
def DistToIntGe (v r s p q : Nat) : Prop :=
  s * p ≤ q * distToIntScaled v r s

/-- Rational witness certificate for `ML(V) >= p / q`:
    there exists `t = r / s` (`s > 0`) such that `||v * t|| >= p / q` for all `v ∈ V`. -/
def HasRationalWitnessMLGe (V : List Nat) (p q : Nat) : Prop :=
  ∃ r s : Nat, 0 < s ∧ ∀ v ∈ V, DistToIntGe v r s p q

/-- Monotonicity of `DistToIntGe` in the threshold `p / q`. -/
theorem distToIntGe_mono {v r s p1 q1 p2 q2 : Nat}
    (hq2 : 0 < q2) (hle : p1 * q2 ≤ p2 * q1)
    (h : DistToIntGe v r s p2 q2) : DistToIntGe v r s p1 q1 := by
  unfold DistToIntGe at *
  have h1 : (s * p1) * q2 ≤ q1 * (s * p2) := by
    have hmul : s * (p1 * q2) ≤ s * (p2 * q1) := Nat.mul_le_mul_left s hle
    have c1 : (s * p1) * q2 = s * (p1 * q2) := Nat.mul_assoc s p1 q2
    have c2 : s * (p2 * q1) = q1 * (s * p2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (s * p2) q1]
    rw [c1, ← c2]
    exact hmul
  have h2 : q1 * (s * p2) ≤ q1 * (q2 * distToIntScaled v r s) :=
    Nat.mul_le_mul_left q1 h
  have h3 : (s * p1) * q2 ≤ (q1 * distToIntScaled v r s) * q2 := by
    have hcomm : q1 * (q2 * distToIntScaled v r s) = (q1 * distToIntScaled v r s) * q2 := by
      rw [← Nat.mul_assoc, Nat.mul_comm q1 q2, Nat.mul_assoc, Nat.mul_comm q2]
    exact Nat.le_trans h1 (hcomm ▸ h2)
  exact Nat.le_of_mul_le_mul_right h3 hq2

theorem hasRationalWitnessMLGe_mono {V : List Nat} {p1 q1 p2 q2 : Nat}
    (hq2 : 0 < q2) (hle : p1 * q2 ≤ p2 * q1)
    (h : HasRationalWitnessMLGe V p2 q2) : HasRationalWitnessMLGe V p1 q1 := by
  rcases h with ⟨r, s, hs, hv⟩
  exact ⟨r, s, hs, fun v hmem => distToIntGe_mono hq2 hle (hv v hmem)⟩

/-! ## Section 2: Abstract Archimedean Ordered Field (Real-Number Fidelity Bridge) -/

/-- Natural-number cast into any additive monoid with `zero`, `one`, `add`. -/
def ofNatRaw {R : Type} (zero one : R) (add : R → R → R) : Nat → R
  | 0 => zero
  | n + 1 => add (ofNatRaw zero one add n) one

/-- Integer cast into any additive group with `zero`, `one`, `add`, `neg`. -/
def ofIntRaw {R : Type} (zero one : R) (add : R → R → R) (neg : R → R) : Int → R
  | Int.ofNat n => ofNatRaw zero one add n
  | Int.negSucc n => neg (ofNatRaw zero one add (n + 1))

/-- Minimal axiomatization of an Archimedean ordered field (satisfied by `ℝ` and `ℚ`),
    so our theorems hold over ALL real numbers `t ∈ ℝ` with zero Mathlib dependencies. -/
class ArchimedeanOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  zero_ne_one : zero ≠ one
  zero_le_one : le zero one
  archimedean_floor : ∀ x : R, ∃ m : Int,
    le (ofIntRaw zero one add neg m) x ∧ ¬ le (ofIntRaw zero one add neg (m + 1)) x

namespace AOF

variable {R : Type} [F : ArchimedeanOrderedField R]

abbrev ofNat (n : Nat) : R := ofNatRaw F.zero F.one F.add n
abbrev ofInt (z : Int) : R := ofIntRaw F.zero F.one F.add F.neg z
def sub (a b : R) : R := F.add a (F.neg b)

theorem zero_add (a : R) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

theorem neg_add (a : R) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem one_mul (a : R) : F.mul F.one a = a := by
  rw [F.mul_comm, F.mul_one]

theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.add_zero]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h1
  rw [F.add_assoc, F.add_neg, F.add_zero] at h2
  exact h2

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : F.add a b = F.zero) : b = F.neg a := by
  have h1 := congrArg (fun x => F.add (F.neg a) x) h
  rw [← F.add_assoc, neg_add, zero_add, F.add_zero] at h1
  exact h1

theorem neg_neg (a : R) : F.neg (F.neg a) = a := by
  symm
  exact neg_eq_of_add_eq_zero (neg_add a)

theorem neg_add_distrib (a b : R) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc (F.neg a),
      F.add_neg, F.add_zero, F.add_neg]

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, F.add_neg, mul_zero]

theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_zero : F.neg (F.zero : R) = F.zero := by
  symm
  exact neg_eq_of_add_eq_zero (F.add_zero F.zero)

theorem add_le_add_right {a b : R} (c : R) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem sub_nonneg_of_le {a b : R} (h : F.le a b) : F.le F.zero (sub b a) := by
  have h1 := add_le_add_right (F.neg a) h
  rw [F.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (sub b a)) : F.le a b := by
  have h1 := add_le_add_right a h
  rw [zero_add] at h1
  unfold sub at h1
  rw [F.add_assoc, neg_add, F.add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : F.le F.zero c) (h : F.le a b) :
    F.le (F.mul c a) (F.mul c b) := by
  apply le_of_sub_nonneg
  have hsub : sub (F.mul c b) (F.mul c a) = F.mul c (sub b a) := by
    unfold sub
    rw [F.left_distrib, mul_neg]
  rw [hsub]
  exact F.mul_nonneg c (sub b a) hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : F.le F.zero c) (h : F.le a b) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc h

theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = F.add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, ofNatRaw, F.add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change F.add (ofNat (m + k)) F.one = F.add (ofNat m) (F.add (ofNat k) F.one)
    rw [ih, F.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = F.mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, ofNatRaw, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change F.add (F.mul (ofNat m) (ofNat k)) (ofNat m) =
           F.mul (ofNat m) (F.add (ofNat k) F.one)
    rw [F.left_distrib, F.mul_one]

theorem ofNat_nonneg (n : Nat) : F.le F.zero (ofNat (R := R) n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ k ih =>
    change F.le F.zero (F.add (ofNat k) F.one)
    have h1 := add_le_add ih F.zero_le_one
    rw [F.add_zero] at h1
    exact h1

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : F.le (ofNat (R := R) m) (ofNat (R := R) n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNat_add]
  have h1 := F.add_le_add_left F.zero (ofNat (R := R) k) (ofNat (R := R) m) (ofNat_nonneg k)
  rw [F.add_zero] at h1
  exact h1

theorem one_le_ofNat_of_pos {n : Nat} (h : 0 < n) : F.le F.one (ofNat (R := R) n) := by
  have h1 : ofNat (R := R) 1 = F.one := by simp [ofNat, ofNatRaw, zero_add]
  rw [← h1]
  exact ofNat_le_ofNat h

theorem ofInt_add_one (z : Int) : ofInt (R := R) (z + 1) = F.add (ofInt z) F.one := by
  cases z with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change ofNat 0 = F.add (F.neg (ofNat 1)) F.one
      simp [ofNat, ofNatRaw, zero_add, neg_add]
    | succ j =>
      change F.neg (ofNat (j + 1)) = F.add (F.neg (ofNat (j + 2))) F.one
      have h2 : ofNat (R := R) (j + 2) = F.add (ofNat (j + 1)) F.one := rfl
      rw [h2, neg_add_distrib, F.add_assoc, neg_add, F.add_zero]

theorem ofInt_sub_one (z : Int) : ofInt (R := R) (z - 1) = F.add (ofInt z) (F.neg F.one) := by
  have h1 := ofInt_add_one (R := R) (z - 1)
  have hz : z - 1 + 1 = z := by omega
  rw [hz] at h1
  have h2 := congrArg (fun x => F.add x (F.neg F.one)) h1
  rw [F.add_assoc, F.add_neg, F.add_zero] at h2
  exact h2.symm

theorem ofInt_neg (z : Int) : ofInt (R := R) (-z) = F.neg (ofInt z) := by
  cases z with
  | ofNat k =>
    cases k with
    | zero =>
      change ofNat 0 = F.neg (ofNat 0)
      simp [ofNat, ofNatRaw, neg_zero]
    | succ j => rfl
  | negSucc k =>
    change ofNat (k + 1) = F.neg (F.neg (ofNat (k + 1)))
    exact (neg_neg _).symm

theorem ofInt_add_ofNat (a : Int) (n : Nat) :
    ofInt (R := R) (a + Int.ofNat n) = F.add (ofInt a) (ofNat n) := by
  induction n with
  | zero =>
    have h0 : a + Int.ofNat 0 = a := Int.add_zero a
    rw [h0]
    change ofInt a = F.add (ofInt a) F.zero
    rw [F.add_zero]
  | succ k ih =>
    have h1 : a + Int.ofNat (k + 1) = (a + Int.ofNat k) + 1 := by
      change a + ((k : Int) + 1) = (a + (k : Int)) + 1; omega
    rw [h1, ofInt_add_one, ih]
    change F.add (F.add (ofInt a) (ofNat k)) F.one = F.add (ofInt a) (F.add (ofNat k) F.one)
    rw [F.add_assoc]

theorem ofInt_add (a b : Int) : ofInt (R := R) (a + b) = F.add (ofInt a) (ofInt b) := by
  cases b with
  | ofNat n => exact ofInt_add_ofNat a n
  | negSucc n =>
    have hneg : -(a + Int.negSucc n) = (-a) + Int.ofNat (n + 1) := by
      rw [Int.negSucc_eq]; change -(a + -((n + 1 : Nat) : Int)) = -a + ((n + 1 : Nat) : Int); omega
    have h1 := congrArg F.neg (ofInt_add_ofNat (R := R) (-a) (n + 1))
    rw [← hneg, ofInt_neg, neg_neg, ofInt_neg, neg_add_distrib, neg_neg] at h1
    exact h1

theorem ofInt_mul (a b : Int) : ofInt (R := R) (a * b) = F.mul (ofInt a) (ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
        rw [Int.negSucc_eq, Int.mul_neg]
        rfl
      rw [h1, ofInt_neg]
      change F.neg (ofNat (m * (n + 1))) = F.mul (ofNat m) (F.neg (ofNat (n + 1)))
      rw [mul_neg, ofNat_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        rw [Int.negSucc_eq, Int.neg_mul]
        rfl
      rw [h1, ofInt_neg]
      change F.neg (ofNat ((m + 1) * n)) = F.mul (F.neg (ofNat (m + 1))) (ofNat n)
      rw [neg_mul, ofNat_mul]
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]
        rfl
      rw [h1]
      change ofNat ((m + 1) * (n + 1)) = F.mul (F.neg (ofNat (m + 1))) (F.neg (ofNat (n + 1)))
      rw [neg_mul, mul_neg, neg_neg, ofNat_mul]

theorem ofInt_le_ofInt {a b : Int} (h : a ≤ b) : F.le (ofInt (R := R) a) (ofInt (R := R) b) := by
  have hk : b = a + Int.ofNat (b - a).toNat := by
    have hnn : 0 ≤ b - a := Int.sub_nonneg.mpr h
    have hto : Int.ofNat (b - a).toNat = b - a := Int.toNat_of_nonneg hnn
    omega
  rw [hk, ofInt_add_ofNat]
  have h1 := F.add_le_add_left F.zero (ofNat (R := R) (b - a).toNat) (ofInt (R := R) a) (ofNat_nonneg _)
  rw [F.add_zero] at h1
  exact h1

theorem not_one_le_zero : ¬ F.le (F.one : R) F.zero := by
  intro hle
  obtain ⟨m, hm1, hm2⟩ := F.archimedean_floor F.zero
  have hle' : F.le (ofInt (R := R) (m + 1)) (ofInt (R := R) m) := by
    rw [ofInt_add_one]
    have h1 := F.add_le_add_left F.one F.zero (ofInt (R := R) m) hle
    rw [F.add_zero] at h1
    exact h1
  exact hm2 (F.le_trans _ _ _ hle' hm1)

theorem ofNat_ne_zero_of_pos {n : Nat} (h : 0 < n) : ofNat (R := R) n ≠ F.zero := by
  intro heq
  apply not_one_le_zero (R := R)
  rw [← heq]
  exact one_le_ofNat_of_pos h

theorem inv_nonneg_of_pos {n : Nat} (h : 0 < n) : F.le F.zero (F.inv (ofNat (R := R) n)) := by
  rcases F.le_total F.zero (F.inv (ofNat (R := R) n)) with hpos | hneg
  · exact hpos
  · exfalso
    have hnn : F.le F.zero (ofNat (R := R) n) := ofNat_nonneg n
    have hmul := mul_le_mul_of_nonneg_left hnn hneg
    rw [F.mul_inv_cancel _ (ofNat_ne_zero_of_pos h), mul_zero] at hmul
    exact not_one_le_zero hmul

/-- Exact real-number predicate `||v * t|| >= p / q` (scaled by `q > 0`):
    for every integer `m`, either `q * (v * t - m) >= p` or `q * (m - v * t) >= p`. -/
def DistToIntGeReal (v : Nat) (t : R) (p q : Nat) : Prop :=
  ∀ m : Int,
    F.le (ofNat p) (F.mul (ofNat q) (sub (F.mul (ofNat v) t) (ofInt m))) ∨
    F.le (ofNat p) (F.mul (ofNat q) (sub (ofInt m) (F.mul (ofNat v) t)))

/-- Exact real-number predicate `||v * t|| <= p / q` (scaled by `q > 0`):
    there exists an integer `m` with `-p <= q * (v * t - m) <= p`. -/
def DistToIntLeReal (v : Nat) (t : R) (p q : Nat) : Prop :=
  ∃ m : Int,
    F.le (F.mul (ofNat q) (sub (F.mul (ofNat v) t) (ofInt m))) (ofNat p) ∧
    F.le (F.mul (ofNat q) (sub (ofInt m) (F.mul (ofNat v) t))) (ofNat p)

/-- Real-number lower bound `ML(V) >= p / q` over any `ArchimedeanOrderedField R`. -/
def MLGeReal (V : List Nat) (p q : Nat) : Prop :=
  ∃ t : R, ∀ v ∈ V, DistToIntGeReal v t p q

/-- Real-number upper bound `ML(V) <= p / q` over any `ArchimedeanOrderedField R`. -/
def MLLeReal (V : List Nat) (p q : Nat) : Prop :=
  ∀ t : R, ∃ v ∈ V, DistToIntLeReal v t p q

/-- **Bridge Theorem (Rational Witness -> Real Lower Bound)**:
    Every rational witness `HasRationalWitnessMLGe V p q` implies `MLGeReal V p q`
    over EVERY `ArchimedeanOrderedField R` (in particular, over `ℝ`). -/
theorem rational_witness_implies_real {V : List Nat} {p q : Nat}
    (h : HasRationalWitnessMLGe V p q) : MLGeReal (R := R) V p q := by
  rcases h with ⟨r, s, hs, hv⟩
  refine ⟨F.mul (ofNat r) (F.inv (ofNat s)), ?_⟩
  intro v hmem m
  have hge := hv v hmem
  unfold DistToIntGe distToIntScaled at hge
  have hs_ne : ofNat (R := R) s ≠ F.zero := ofNat_ne_zero_of_pos hs
  have hs_inv_nn : F.le F.zero (F.inv (ofNat (R := R) s)) := inv_nonneg_of_pos hs
  let k : Nat := (v * r) / s
  let rem : Nat := (v * r) % s
  have hdiv : v * r = k * s + rem := by
    have h0 := Nat.div_add_mod (v * r) s
    rw [Nat.mul_comm] at h0
    exact h0.symm
  have hrem_lt : rem < s := Nat.mod_lt (v * r) hs
  have hge_rem : s * p ≤ q * rem :=
    Nat.le_trans hge (Nat.mul_le_mul_left q (Nat.min_le_left _ _))
  have hge_comp : s * p ≤ q * (s - rem) :=
    Nat.le_trans hge (Nat.mul_le_mul_left q (Nat.min_le_right _ _))
  have h_ident : F.mul (ofNat (R := R) s)
                   (sub (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s)))) (ofInt m)) =
                 ofInt (R := R) ((v * r : Int) - m * (s : Int)) := by
    unfold sub
    rw [F.left_distrib, mul_neg]
    have h1 : F.mul (ofNat (R := R) s) (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s)))) =
              ofNat (R := R) (v * r) := by
      rw [← F.mul_assoc, F.mul_comm (ofNat s) (ofNat v), F.mul_assoc (ofNat v),
          ← F.mul_assoc (ofNat s), F.mul_comm (ofNat s) (ofNat r), F.mul_assoc (ofNat r),
          F.mul_inv_cancel _ hs_ne, F.mul_one, ← ofNat_mul]
    rw [h1]
    have h2 : ofInt (R := R) ((v * r : Int) - m * (s : Int)) =
              F.add (ofInt (v * r : Int)) (F.neg (ofInt (m * (s : Int)))) := by
      have : (v * r : Int) - m * (s : Int) = (v * r : Int) + -(m * (s : Int)) := by omega
      rw [this, ofInt_add, ofInt_neg]
    rw [h2, ofInt_mul m (s : Int), F.mul_comm (ofInt m) (ofInt (s : Int))]
    have hvr : ofInt (R := R) ((v : Int) * (r : Int)) = ofNat (R := R) (v * r) := by
      rw [ofInt_mul]
      change F.mul (ofNat v) (ofNat r) = ofNat (v * r)
      exact (ofNat_mul v r).symm
    rw [hvr]
    rfl
  have h_ident_rev : F.mul (ofNat (R := R) s)
                       (sub (ofInt m) (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s))))) =
                     ofInt (R := R) (m * (s : Int) - (v * r : Int)) := by
    have hneg : sub (ofInt (R := R) m) (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s)))) =
                F.neg (sub (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s)))) (ofInt m)) := by
      unfold sub
      rw [neg_add_distrib, neg_neg, F.add_comm]
    rw [hneg, mul_neg, h_ident, ← ofInt_neg]
    congr 1
    omega
  by_cases hmk : m ≤ (k : Int)
  · left
    have hint : (s : Int) * (p : Int) ≤ (q : Int) * ((v * r : Int) - m * (s : Int)) := by
      have hdiff_ge : (rem : Int) ≤ (v * r : Int) - m * (s : Int) := by
        have hks : (k : Int) * (s : Int) + (rem : Int) = (v * r : Int) := by
          have := congrArg (fun n : Nat => (n : Int)) hdiv
          push_cast at this
          exact this.symm
        have hms : m * (s : Int) ≤ (k : Int) * (s : Int) :=
          Int.mul_le_mul_of_nonneg_right hmk (Int.natCast_nonneg s)
        omega
      have hmul := Int.mul_le_mul_of_nonneg_left hdiff_ge (Int.natCast_nonneg q)
      have hsp : (s : Int) * (p : Int) ≤ (q : Int) * (rem : Int) := by
        exact_mod_cast hge_rem
      exact Int.le_trans hsp hmul
    have hR := ofInt_le_ofInt (R := R) hint
    rw [ofInt_mul, ofInt_mul, ← h_ident] at hR
    have hR2 := mul_le_mul_of_nonneg_left hs_inv_nn hR
    have hL : F.mul (F.inv (ofNat (R := R) s)) (F.mul (ofNat s) (ofNat p)) = ofNat p := by
      rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hs_ne, one_mul]
    have hRside : F.mul (F.inv (ofNat (R := R) s))
                    (F.mul (ofNat q) (F.mul (ofNat s) (sub (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s)))) (ofInt m)))) =
                  F.mul (ofNat q) (sub (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s)))) (ofInt m)) := by
      rw [← F.mul_assoc, F.mul_comm (F.inv _) (ofNat q), F.mul_assoc (ofNat q),
          ← F.mul_assoc (F.inv _), F.mul_comm (F.inv _) (ofNat s), F.mul_inv_cancel _ hs_ne, one_mul]
    change F.le (F.mul (F.inv (ofNat s)) (F.mul (ofNat s) (ofNat p)))
                (F.mul (F.inv (ofNat s)) (F.mul (ofNat q) (F.mul (ofNat s) _))) at hR2
    rw [hL, hRside] at hR2
    exact hR2
  · right
    have hint : (s : Int) * (p : Int) ≤ (q : Int) * (m * (s : Int) - (v * r : Int)) := by
      have hmk1 : (k : Int) + 1 ≤ m := by omega
      have hdiff_ge : ((s - rem : Nat) : Int) ≤ m * (s : Int) - (v * r : Int) := by
        have hks : (k : Int) * (s : Int) + (rem : Int) = (v * r : Int) := by
          have := congrArg (fun n : Nat => (n : Int)) hdiv
          push_cast at this
          exact this.symm
        have hms : ((k : Int) + 1) * (s : Int) ≤ m * (s : Int) :=
          Int.mul_le_mul_of_nonneg_right hmk1 (Int.natCast_nonneg s)
        have hks1 : ((k : Int) + 1) * (s : Int) = (k : Int) * (s : Int) + (s : Int) := by
          rw [Int.add_mul, Int.one_mul]
        omega
      have hmul := Int.mul_le_mul_of_nonneg_left hdiff_ge (Int.natCast_nonneg q)
      have hsp : (s : Int) * (p : Int) ≤ (q : Int) * ((s - rem : Nat) : Int) := by
        exact_mod_cast hge_comp
      exact Int.le_trans hsp hmul
    have hR := ofInt_le_ofInt (R := R) hint
    rw [ofInt_mul, ofInt_mul, ← h_ident_rev] at hR
    have hR2 := mul_le_mul_of_nonneg_left hs_inv_nn hR
    have hL : F.mul (F.inv (ofNat (R := R) s)) (F.mul (ofNat s) (ofNat p)) = ofNat p := by
      rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hs_ne, one_mul]
    have hRside : F.mul (F.inv (ofNat (R := R) s))
                    (F.mul (ofNat q) (F.mul (ofNat s) (sub (ofInt m) (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s))))))) =
                  F.mul (ofNat q) (sub (ofInt m) (F.mul (ofNat v) (F.mul (ofNat r) (F.inv (ofNat s))))) := by
      rw [← F.mul_assoc, F.mul_comm (F.inv _) (ofNat q), F.mul_assoc (ofNat q),
          ← F.mul_assoc (F.inv _), F.mul_comm (F.inv _) (ofNat s), F.mul_inv_cancel _ hs_ne, one_mul]
    change F.le (F.mul (F.inv (ofNat s)) (F.mul (ofNat s) (ofNat p)))
                (F.mul (F.inv (ofNat s)) (F.mul (ofNat q) (F.mul (ofNat s) _))) at hR2
    rw [hL, hRside] at hR2
    exact hR2

theorem sub_neg_swap (a b : R) : F.neg (sub a b) = sub b a := by
  unfold sub
  rw [neg_add_distrib, neg_neg, F.add_comm]

theorem sub_eq_of_add_eq {a b c d : R} (h : F.add a d = F.add c b) : sub a b = sub c d := by
  have h1 := congrArg (fun x => F.add x (F.add (F.neg b) (F.neg d))) h
  have hL : F.add (F.add a d) (F.add (F.neg b) (F.neg d)) = sub a b := by
    unfold sub
    rw [F.add_assoc a d, F.add_comm (F.neg b) (F.neg d), ← F.add_assoc d (F.neg d),
        F.add_neg, zero_add]
  have hR : F.add (F.add c b) (F.add (F.neg b) (F.neg d)) = sub c d := by
    unfold sub
    rw [F.add_assoc c b, ← F.add_assoc b (F.neg b), F.add_neg, zero_add]
  rw [hL, hR] at h1
  exact h1

/-- Symmetry & periodicity lemma for upper bounds: if `MLLeReal` holds on `[0, 1/2]`,
    then it holds for ALL `t ∈ R`. -/
theorem mlLeReal_of_half_interval {V : List Nat} {p q : Nat}
    (hhalf : ∀ u : R, F.le F.zero u → F.le (F.mul (ofNat 2) u) F.one →
      ∃ v ∈ V, DistToIntLeReal v u p q) :
    MLLeReal (R := R) V p q := by
  intro t
  obtain ⟨m, hm_le, hm_lt⟩ := F.archimedean_floor t
  let f : R := sub t (ofInt m)
  have hf_nn : F.le F.zero f := sub_nonneg_of_le hm_le
  have hf_le_one : F.le f F.one := by
    rcases F.le_total (ofInt (R := R) (m + 1)) t with hge | hle
    · exact absurd hge hm_lt
    · have h1 := add_le_add_right (F.neg (ofInt (R := R) m)) hle
      rw [ofInt_add_one, F.add_comm (ofInt m) F.one, F.add_assoc, F.add_neg, F.add_zero] at h1
      exact h1
  rcases F.le_total (F.mul (ofNat (R := R) 2) f) F.one with hle | hge
  · obtain ⟨v, hv, k, hk1, hk2⟩ := hhalf f hf_nn hle
    refine ⟨v, hv, k + (v : Int) * m, ?_, ?_⟩
    · have heq : sub (F.mul (ofNat (R := R) v) t) (ofInt (k + (v : Int) * m)) =
                 sub (F.mul (ofNat v) f) (ofInt k) := by
        apply sub_eq_of_add_eq
        rw [ofInt_add, ofInt_mul]
        show F.add (F.mul (ofNat v) t) (ofInt k) =
             F.add (F.mul (ofNat v) (sub t (ofInt m))) (F.add (ofInt k) (F.mul (ofNat v) (ofInt m)))
        unfold sub
        rw [F.left_distrib, mul_neg, F.add_comm (ofInt k), ← F.add_assoc,
            F.add_assoc (F.mul (ofNat v) t), neg_add, F.add_zero]
      rw [heq]; exact hk1
    · have heq : sub (ofInt (R := R) (k + (v : Int) * m)) (F.mul (ofNat v) t) =
                 sub (ofInt k) (F.mul (ofNat v) f) := by
        apply sub_eq_of_add_eq
        rw [ofInt_add, ofInt_mul]
        show F.add (F.add (ofInt k) (F.mul (ofNat v) (ofInt m))) (F.mul (ofNat v) (sub t (ofInt m))) =
             F.add (ofInt k) (F.mul (ofNat v) t)
        unfold sub
        rw [F.left_distrib, mul_neg, F.add_assoc (ofInt k),
            F.add_comm (F.mul (ofNat v) t) (F.neg (F.mul (ofNat v) (ofInt m))),
            ← F.add_assoc (F.mul (ofNat v) (ofInt m)), F.add_neg, zero_add]
      rw [heq]; exact hk2
  · let u : R := sub F.one f
    have hu_nn : F.le F.zero u := sub_nonneg_of_le hf_le_one
    have hu_half : F.le (F.mul (ofNat (R := R) 2) u) F.one := by
      have h21 : F.mul (ofNat (R := R) 2) F.one = F.add F.one F.one := by
        simp [ofNat, ofNatRaw, zero_add, F.mul_one]
      have h2u : F.mul (ofNat (R := R) 2) u = sub (F.add F.one F.one) (F.mul (ofNat 2) f) := by
        unfold u sub
        rw [F.left_distrib, mul_neg, h21]
      rw [h2u]
      have hstep := F.add_le_add_left F.one (F.mul (ofNat (R := R) 2) f) (F.neg (F.mul (ofNat 2) f)) hge
      rw [neg_add] at hstep
      have hstep2 := F.add_le_add_left _ _ F.one hstep
      rw [F.add_zero] at hstep2
      have hlhs : F.add F.one (F.add (F.neg (F.mul (ofNat (R := R) 2) f)) F.one) =
                  sub (F.add F.one F.one) (F.mul (ofNat 2) f) := by
        unfold sub
        rw [F.add_comm (F.neg _) F.one, ← F.add_assoc]
      rw [hlhs] at hstep2
      exact hstep2
    obtain ⟨v, hv, k, hk1, hk2⟩ := hhalf u hu_nn hu_half
    -- Note: t + u = t + (1 - (t - m)) = m + 1, so v * t + v * u = v * (m + 1).
    have htu : F.add t u = ofInt (R := R) (m + 1) := by
      unfold u f sub
      rw [neg_add_distrib, neg_neg, ofInt_add_one,
          F.add_comm F.one, F.add_assoc (F.neg t), F.add_comm (ofInt m) F.one,
          ← F.add_assoc t (F.neg t), F.add_neg, zero_add, F.add_comm]
    have hvtu : F.add (F.mul (ofNat (R := R) v) t) (F.mul (ofNat v) u) =
                ofInt (R := R) ((v : Int) * (m + 1)) := by
      rw [← F.left_distrib, htu, ofInt_mul]; rfl
    refine ⟨v, hv, (v : Int) * (m + 1) - k, ?_, ?_⟩
    · have heq : sub (F.mul (ofNat (R := R) v) t) (ofInt ((v : Int) * (m + 1) - k)) =
                 sub (ofInt k) (F.mul (ofNat v) u) := by
        apply sub_eq_of_add_eq
        have hsub1 : (v : Int) * (m + 1) - k = (v : Int) * (m + 1) + -k := by omega
        rw [hsub1, ofInt_add, ofInt_neg, F.add_comm (ofInt k), F.add_assoc, neg_add, F.add_zero]
        exact hvtu
      rw [heq]; exact hk2
    · have heq : sub (ofInt (R := R) ((v : Int) * (m + 1) - k)) (F.mul (ofNat v) t) =
                 sub (F.mul (ofNat v) u) (ofInt k) := by
        apply sub_eq_of_add_eq
        have hsub1 : (v : Int) * (m + 1) - k = (v : Int) * (m + 1) + -k := by omega
        rw [hsub1, ofInt_add, ofInt_neg, F.add_assoc, neg_add, F.add_zero, F.add_comm (F.mul (ofNat v) u)]
        exact hvtu.symm
      rw [heq]; exact hk1

/-- Helper: if `k * q - p <= q * (v * u) <= k * q + p` (as exact scaled inequalities in `R`),
    then `DistToIntLeReal v u p q`. -/
theorem distToIntLeReal_of_bounds {v k p q : Nat} {u : R}
    (hlo : F.le (ofInt (R := R) ((k * q : Int) - (p : Int))) (F.mul (ofNat (q * v)) u))
    (hhi : F.le (F.mul (ofNat (q * v)) u) (ofNat (k * q + p))) :
    DistToIntLeReal v u p q := by
  refine ⟨(k : Int), ?_, ?_⟩
  · -- q * (v * u - k) <= p  <=>  q * v * u <= k * q + p
    have h1 : F.mul (ofNat (R := R) q) (sub (F.mul (ofNat v) u) (ofInt (k : Int))) =
              sub (F.mul (ofNat (q * v)) u) (ofNat (k * q)) := by
      unfold sub
      rw [F.left_distrib, mul_neg, ← F.mul_assoc, ← ofNat_mul]
      change F.add (F.mul (ofNat (q * v)) u) (F.neg (F.mul (ofNat q) (ofNat k))) =
             F.add (F.mul (ofNat (q * v)) u) (F.neg (ofNat (k * q)))
      rw [← ofNat_mul, Nat.mul_comm q k]
    rw [h1]
    have h2 := add_le_add_right (F.neg (ofNat (R := R) (k * q))) hhi
    rw [ofNat_add, F.add_comm (ofNat (k * q)) (ofNat p), F.add_assoc, F.add_neg, F.add_zero] at h2
    exact h2
  · -- q * (k - v * u) <= p  <=>  k * q - p <= q * v * u
    have h1 : F.mul (ofNat (R := R) q) (sub (ofInt (k : Int)) (F.mul (ofNat v) u)) =
              sub (ofNat (k * q)) (F.mul (ofNat (q * v)) u) := by
      unfold sub
      rw [F.left_distrib, mul_neg, ← F.mul_assoc, ← ofNat_mul]
      change F.add (F.mul (ofNat q) (ofNat k)) (F.neg (F.mul (ofNat (q * v)) u)) =
             F.add (ofNat (k * q)) (F.neg (F.mul (ofNat (q * v)) u))
      rw [← ofNat_mul, Nat.mul_comm q k]
    rw [h1]
    have h2 : F.le (sub (ofNat (R := R) (k * q)) (ofNat p)) (F.mul (ofNat (q * v)) u) := by
      have heq : ofInt (R := R) ((k * q : Int) - (p : Int)) = sub (ofNat (k * q)) (ofNat p) := by
        have : (k * q : Int) - (p : Int) = (k * q : Int) + -(p : Int) := by omega
        rw [this, ofInt_add, ofInt_neg]; rfl
      rw [← heq]; exact hlo
    have h3 := add_le_add_right (F.add (ofNat (R := R) p) (F.neg (F.mul (ofNat (q * v)) u))) h2
    have hL : F.add (sub (ofNat (R := R) (k * q)) (ofNat p))
                    (F.add (ofNat p) (F.neg (F.mul (ofNat (q * v)) u))) =
              sub (ofNat (k * q)) (F.mul (ofNat (q * v)) u) := by
      unfold sub
      rw [F.add_assoc (ofNat (k * q)), ← F.add_assoc (F.neg (ofNat p)), neg_add, zero_add]
    have hR : F.add (F.mul (ofNat (R := R) (q * v)) u)
                    (F.add (ofNat p) (F.neg (F.mul (ofNat (q * v)) u))) =
              ofNat p := by
      rw [F.add_comm (ofNat p), ← F.add_assoc, F.add_neg, zero_add]
    rw [hL, hR] at h3
    exact h3

end AOF

/-! ## Section 3: Theorem 1 — Exact Divisibility Obstruction (All n >= 2) -/

/-- **Theorem 1 (Divisibility Obstruction)**:
    If `q >= 2` divides no element of `V`, then `t = 1 / q` certifies `ML(V) >= 1 / q`. -/
theorem divisibility_obstruction {V : List Nat} {q : Nat}
    (hq : 2 ≤ q) (hndiv : ∀ v ∈ V, ¬ (q ∣ v)) :
    HasRationalWitnessMLGe V 1 q := by
  refine ⟨1, q, by omega, ?_⟩
  intro v hv
  unfold DistToIntGe distToIntScaled
  rw [Nat.mul_one, Nat.mul_one]
  have hmod_ne : v % q ≠ 0 := fun h0 => hndiv v hv (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : v % q < q := Nat.mod_lt v (by omega)
  have hmin : 1 ≤ Nat.min (v % q) (q - v % q) := Nat.le_min.mpr ⟨by omega, by omega⟩
  have hmul := Nat.mul_le_mul_left q hmin
  omega

theorem divisibility_obstruction_n {V : List Nat} {q n : Nat}
    (hq : 2 ≤ q) (hqn : q ≤ n) (hndiv : ∀ v ∈ V, ¬ (q ∣ v)) :
    HasRationalWitnessMLGe V 1 n :=
  hasRationalWitnessMLGe_mono (by omega) (by omega) (divisibility_obstruction hq hndiv)

/-- Corollary 1a: Every set of odd speeds has `ML(V) >= 1/2`. -/
theorem odd_speeds_ml_ge_half {V : List Nat} (hodd : ∀ v ∈ V, v % 2 = 1) :
    HasRationalWitnessMLGe V 1 2 :=
  divisibility_obstruction (by omega) (fun v hv hdvd => by
    have h0 := Nat.mod_eq_zero_of_dvd hdvd
    have h1 := hodd v hv
    omega)

/-- Corollary 1b: Every set of speeds not divisible by 3 (e.g., powers of 2) has `ML(V) >= 1/3`. -/
theorem not_div_three_ml_ge_third {V : List Nat} (h3 : ∀ v ∈ V, ¬ (3 ∣ v)) :
    HasRationalWitnessMLGe V 1 3 :=
  divisibility_obstruction (by omega) h3

/-! ## Section 4: Theorem 2 — Dilated Modular Lower Bound & Middle-Third Theorem -/

/-- **Theorem 2a (Dilated Modular Lower Bound)**:
    If `m >= 2` and `d <= (k * v) % m <= m - d` for all `v ∈ V`,
    then `t = k / m` certifies `ML(V) >= d / m`. -/
theorem dilated_modular_lower_bound {V : List Nat} {m k d : Nat}
    (hm : 2 ≤ m) (hmod : ∀ v ∈ V, d ≤ (k * v) % m ∧ (k * v) % m ≤ m - d) :
    HasRationalWitnessMLGe V d m := by
  refine ⟨k, m, by omega, ?_⟩
  intro v hv
  unfold DistToIntGe distToIntScaled
  rw [Nat.mul_comm v k]
  have ⟨h1, h2⟩ := hmod v hv
  have hmin : d ≤ Nat.min ((k * v) % m) (m - (k * v) % m) := Nat.le_min.mpr ⟨h1, by omega⟩
  exact Nat.mul_le_mul_left m hmin

/-- **Theorem 2b (Dilated Modular Middle-Third Theorem)**:
    For any modulus `m >= 4` and dilate `k`, let `r = m / 3 + 1`.
    If `r <= (k * v) % m <= m - r` for all `v ∈ V`, then:
      (1) `V` is strictly sum-free (hence distinct-sum-free), and
      (2) `ML(V) >= r / m > 1 / 3` (`3 * r > m`). -/
theorem dilated_modular_middle_third {V : List Nat} {m k : Nat}
    (hm : 4 ≤ m)
    (hmod : ∀ v ∈ V, m / 3 + 1 ≤ (k * v) % m ∧ (k * v) % m ≤ m - (m / 3 + 1)) :
    StrictlySumFree V ∧ HasRationalWitnessMLGe V (m / 3 + 1) m ∧ 3 * (m / 3 + 1) > m := by
  refine ⟨?_, dilated_modular_lower_bound (by omega) hmod, by omega⟩
  intro a ha b hb c hc habc
  have ⟨ha1, ha2⟩ := hmod a ha
  have ⟨hb1, hb2⟩ := hmod b hb
  have ⟨hc1, hc2⟩ := hmod c hc
  have hsum : (k * c) % m = ((k * a) % m + (k * b) % m) % m := by
    rw [← habc, Nat.mul_add, Nat.add_mod]
  by_cases hlt : (k * a) % m + (k * b) % m < m
  · have hrc : (k * c) % m = (k * a) % m + (k * b) % m := by
      rw [hsum, Nat.mod_eq_of_lt hlt]
    omega
  · have hlt2 : (k * a) % m + (k * b) % m - m < m := by omega
    have hrc : (k * c) % m = (k * a) % m + (k * b) % m - m := by
      rw [hsum]
      have hsplit : (k * a) % m + (k * b) % m = ((k * a) % m + (k * b) % m - m) + m := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    omega

theorem dilated_modular_middle_third_n {V : List Nat} {m k n : Nat}
    (hm : 4 ≤ m) (hn : 3 ≤ n)
    (hmod : ∀ v ∈ V, m / 3 + 1 ≤ (k * v) % m ∧ (k * v) % m ≤ m - (m / 3 + 1)) :
    StrictlySumFree V ∧ HasRationalWitnessMLGe V 1 n := by
  have ⟨hsf, hml, hgt⟩ := dilated_modular_middle_third hm hmod
  refine ⟨hsf, hasRationalWitnessMLGe_mono (by omega) ?_ hml⟩
  have h2 : (m / 3 + 1) * 3 ≤ (m / 3 + 1) * n := Nat.mul_le_mul_left _ hn
  omega

/-! ## Section 5: Theorem 4 — Exact Interval Sum-Free Sharp Bound -/

/-- **Theorem 4 (Exact Interval Sum-Free Bound)**:
    If `0 < a`, `M < 2 * a`, and every `v ∈ V` satisfies `a <= v <= M`, then:
      (1) `V` is strictly sum-free, and
      (2) `t = 1 / (a + M)` certifies `ML(V) >= a / (a + M) > 1 / 3`. -/
theorem interval_sum_free_sharp_bound {V : List Nat} {a M : Nat}
    (_ha : 0 < a) (hM : M < 2 * a) (hV : ∀ v ∈ V, a ≤ v ∧ v ≤ M) :
    StrictlySumFree V ∧ HasRationalWitnessMLGe V a (a + M) ∧ 3 * a > a + M := by
  refine ⟨?_, ?_, by omega⟩
  · intro x hx y hy z hz hxyz
    have ⟨hx1, _⟩ := hV x hx
    have ⟨hy1, _⟩ := hV y hy
    have ⟨_, hz2⟩ := hV z hz
    omega
  · refine ⟨1, a + M, by omega, ?_⟩
    intro v hv
    unfold DistToIntGe distToIntScaled
    rw [Nat.mul_one]
    have ⟨hv1, hv2⟩ := hV v hv
    have hlt : v < a + M := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hmin : a ≤ Nat.min v (a + M - v) := Nat.le_min.mpr ⟨hv1, by omega⟩
    exact Nat.mul_le_mul_left (a + M) hmin

theorem interval_sum_free_conjecture_1_20 {V : List Nat} {a M n : Nat}
    (ha : 0 < a) (hM : M < 2 * a) (hn : 3 ≤ n) (hV : ∀ v ∈ V, a ≤ v ∧ v ≤ M) :
    StrictlySumFree V ∧ HasRationalWitnessMLGe V 1 n := by
  have ⟨hsf, hml, hgt⟩ := interval_sum_free_sharp_bound ha hM hV
  refine ⟨hsf, hasRationalWitnessMLGe_mono (by omega) ?_ hml⟩
  have h2 : a * 3 ≤ a * n := Nat.mul_le_mul_left a hn
  omega

/-! ## Section 6: Theorem 3 — Hybrid Head-Interval + Lacunary Tail Theorem -/

/-- Exact rational interval `[L_num / L_den, R_num / R_den]` in pure `Nat` arithmetic. -/
structure NatInterval where
  L_num : Nat
  L_den : Nat
  R_num : Nat
  R_den : Nat
  L_den_pos : 0 < L_den
  R_den_pos : 0 < R_den
  le_lr : L_num * R_den ≤ R_num * L_den

/-- `I2 ⊆ I1` as exact cross-multiplied `Nat` inequalities. -/
def SubInterval (I2 I1 : NatInterval) : Prop :=
  I1.L_num * I2.L_den ≤ I2.L_num * I1.L_den ∧
  I2.R_num * I1.R_den ≤ I1.R_num * I2.R_den

theorem subInterval_trans {I3 I2 I1 : NatInterval}
    (h32 : SubInterval I3 I2) (h21 : SubInterval I2 I1) : SubInterval I3 I1 := by
  constructor
  · have h1 : I1.L_num * I2.L_den * I3.L_den ≤ I2.L_num * I1.L_den * I3.L_den :=
      Nat.mul_le_mul_right I3.L_den h21.1
    have h2 : I2.L_num * I3.L_den * I1.L_den ≤ I3.L_num * I2.L_den * I1.L_den :=
      Nat.mul_le_mul_right I1.L_den h32.1
    have hcomb : (I1.L_num * I3.L_den) * I2.L_den ≤ (I3.L_num * I1.L_den) * I2.L_den := by
      have c1 : I1.L_num * I2.L_den * I3.L_den = (I1.L_num * I3.L_den) * I2.L_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I2.L_den I3.L_den, ← Nat.mul_assoc]
      have c2 : I2.L_num * I1.L_den * I3.L_den = I2.L_num * I3.L_den * I1.L_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I1.L_den I3.L_den, ← Nat.mul_assoc]
      have c3 : I3.L_num * I2.L_den * I1.L_den = (I3.L_num * I1.L_den) * I2.L_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I2.L_den I1.L_den, ← Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right hcomb I2.L_den_pos
  · have h1 : I3.R_num * I2.R_den * I1.R_den ≤ I2.R_num * I3.R_den * I1.R_den :=
      Nat.mul_le_mul_right I1.R_den h32.2
    have h2 : I2.R_num * I1.R_den * I3.R_den ≤ I1.R_num * I2.R_den * I3.R_den :=
      Nat.mul_le_mul_right I3.R_den h21.2
    have hcomb : (I3.R_num * I1.R_den) * I2.R_den ≤ (I1.R_num * I3.R_den) * I2.R_den := by
      have c1 : I3.R_num * I2.R_den * I1.R_den = (I3.R_num * I1.R_den) * I2.R_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I2.R_den I1.R_den, ← Nat.mul_assoc]
      have c2 : I2.R_num * I3.R_den * I1.R_den = I2.R_num * I1.R_den * I3.R_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I3.R_den I1.R_den, ← Nat.mul_assoc]
      have c3 : I1.R_num * I2.R_den * I3.R_den = (I1.R_num * I3.R_den) * I2.R_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I2.R_den I3.R_den, ← Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right hcomb I2.R_den_pos

/-- Speed `v` is safe on interval `I` at threshold `p / q` (`0 < 2p < q`) if there exists `k : Nat`
    such that `[L, R] ⊆ [(k + p/q)/v, (k + 1 - p/q)/v]`. -/
def SafeOnInterval (v p q : Nat) (I : NatInterval) : Prop :=
  ∃ k : Nat,
    (k * q + p) * I.L_den ≤ I.L_num * v * q ∧
    I.R_num * v * q ≤ ((k + 1) * q - p) * I.R_den

theorem safeOnInterval_sub {v p q : Nat} {I2 I1 : NatInterval}
    (hsub : SubInterval I2 I1) (hsafe : SafeOnInterval v p q I1) :
    SafeOnInterval v p q I2 := by
  rcases hsafe with ⟨k, hL, hR⟩
  refine ⟨k, ?_, ?_⟩
  · have h1 : (k * q + p) * I1.L_den * I2.L_den ≤ I1.L_num * v * q * I2.L_den :=
      Nat.mul_le_mul_right I2.L_den hL
    have h2 : I1.L_num * I2.L_den * (v * q) ≤ I2.L_num * I1.L_den * (v * q) :=
      Nat.mul_le_mul_right (v * q) hsub.1
    have hcomb : ((k * q + p) * I2.L_den) * I1.L_den ≤ (I2.L_num * v * q) * I1.L_den := by
      have c1 : (k * q + p) * I1.L_den * I2.L_den = ((k * q + p) * I2.L_den) * I1.L_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I1.L_den I2.L_den, ← Nat.mul_assoc]
      have c2 : I1.L_num * v * q * I2.L_den = I1.L_num * I2.L_den * (v * q) := by
        rw [Nat.mul_assoc I1.L_num v q, Nat.mul_assoc, Nat.mul_comm (v * q) I2.L_den, ← Nat.mul_assoc]
      have c3 : I2.L_num * I1.L_den * (v * q) = (I2.L_num * v * q) * I1.L_den := by
        rw [Nat.mul_assoc I2.L_num, Nat.mul_comm I1.L_den (v * q), ← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right hcomb I1.L_den_pos
  · have h1 : I2.R_num * I1.R_den * (v * q) ≤ I1.R_num * I2.R_den * (v * q) :=
      Nat.mul_le_mul_right (v * q) hsub.2
    have h2 : I1.R_num * v * q * I2.R_den ≤ ((k + 1) * q - p) * I1.R_den * I2.R_den :=
      Nat.mul_le_mul_right I2.R_den hR
    have hcomb : (I2.R_num * v * q) * I1.R_den ≤ (((k + 1) * q - p) * I2.R_den) * I1.R_den := by
      have c1 : I2.R_num * I1.R_den * (v * q) = (I2.R_num * v * q) * I1.R_den := by
        rw [Nat.mul_assoc I2.R_num, Nat.mul_comm I1.R_den (v * q), ← Nat.mul_assoc, ← Nat.mul_assoc]
      have c2 : I1.R_num * I2.R_den * (v * q) = I1.R_num * v * q * I2.R_den := by
        rw [Nat.mul_assoc I1.R_num, Nat.mul_comm I2.R_den (v * q), ← Nat.mul_assoc, ← Nat.mul_assoc]
      have c3 : ((k + 1) * q - p) * I1.R_den * I2.R_den = (((k + 1) * q - p) * I2.R_den) * I1.R_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I1.R_den I2.R_den, ← Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right hcomb I1.R_den_pos

/-- Any speed safe on `I` satisfies `DistToIntGe v I.L_num I.L_den p q` at the left endpoint! -/
theorem safeOnInterval_implies_distToIntGe {v p q : Nat} {I : NatInterval}
    (hp : 0 < p) (hpq : 2 * p < q) (hsafe : SafeOnInterval v p q I) :
    DistToIntGe v I.L_num I.L_den p q := by
  rcases hsafe with ⟨k, hL, hR⟩
  have hL_upper : I.L_num * v * q ≤ ((k + 1) * q - p) * I.L_den := by
    have h1 : I.L_num * I.R_den * (v * q) ≤ I.R_num * I.L_den * (v * q) :=
      Nat.mul_le_mul_right (v * q) I.le_lr
    have h2 : I.R_num * v * q * I.L_den ≤ ((k + 1) * q - p) * I.R_den * I.L_den :=
      Nat.mul_le_mul_right I.L_den hR
    have hcomb : (I.L_num * v * q) * I.R_den ≤ (((k + 1) * q - p) * I.L_den) * I.R_den := by
      have c1 : I.L_num * I.R_den * (v * q) = (I.L_num * v * q) * I.R_den := by
        rw [Nat.mul_assoc I.L_num, Nat.mul_comm I.R_den (v * q), ← Nat.mul_assoc, ← Nat.mul_assoc]
      have c2 : I.R_num * I.L_den * (v * q) = I.R_num * v * q * I.L_den := by
        rw [Nat.mul_assoc I.R_num, Nat.mul_comm I.L_den (v * q), ← Nat.mul_assoc, ← Nat.mul_assoc]
      have c3 : ((k + 1) * q - p) * I.R_den * I.L_den = (((k + 1) * q - p) * I.L_den) * I.R_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I.R_den I.L_den, ← Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right hcomb I.R_den_pos
  have hlow : k * I.L_den ≤ v * I.L_num := by
    have h1 : (k * I.L_den) * q ≤ (v * I.L_num) * q := by
      have c1 : (k * I.L_den) * q = (k * q) * I.L_den := by
        rw [Nat.mul_assoc, Nat.mul_comm I.L_den q, ← Nat.mul_assoc]
      have c2 : (k * q) * I.L_den ≤ (k * q + p) * I.L_den :=
        Nat.mul_le_mul_right I.L_den (Nat.le_add_right _ _)
      have c3 : I.L_num * v * q = (v * I.L_num) * q := by rw [Nat.mul_comm I.L_num v]
      omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hhi : v * I.L_num < (k + 1) * I.L_den := by
    have h1 : (v * I.L_num) * q < ((k + 1) * I.L_den) * q := by
      have c1 : I.L_num * v * q = (v * I.L_num) * q := by rw [Nat.mul_comm I.L_num v]
      have hlt : (k + 1) * q - p < (k + 1) * q := by
        have hpos : 0 < (k + 1) * q := Nat.mul_pos (Nat.succ_pos k) (by omega)
        omega
      have c2 : ((k + 1) * q - p) * I.L_den < ((k + 1) * q) * I.L_den :=
        Nat.mul_lt_mul_of_pos_right hlt I.L_den_pos
      have c3 : ((k + 1) * q) * I.L_den = ((k + 1) * I.L_den) * q := by
        rw [Nat.mul_assoc, Nat.mul_comm q I.L_den, ← Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Therefore (v * I.L_num) % I.L_den = v * I.L_num - k * I.L_den.
  have hmod : (v * I.L_num) % I.L_den = v * I.L_num - k * I.L_den := by
    have hsplit : v * I.L_num = (v * I.L_num - k * I.L_den) + I.L_den * k := by
      rw [Nat.mul_comm I.L_den k]; omega
    have hlt_rem : v * I.L_num - k * I.L_den < I.L_den := by
      rw [Nat.succ_mul] at hhi; omega
    conv => lhs; rw [hsplit]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
  unfold DistToIntGe distToIntScaled
  rw [hmod]
  have hrem_ge : I.L_den * p ≤ q * (v * I.L_num - k * I.L_den) := by
    have h1 : (k * q) * I.L_den + p * I.L_den ≤ (v * I.L_num) * q := by
      have c1 : I.L_num * v * q = (v * I.L_num) * q := by rw [Nat.mul_comm I.L_num v]
      rw [Nat.add_mul] at hL
      omega
    have h2 : q * (v * I.L_num - k * I.L_den) = (v * I.L_num) * q - (k * q) * I.L_den := by
      rw [Nat.mul_sub, Nat.mul_comm q (v * I.L_num), ← Nat.mul_assoc q k I.L_den, Nat.mul_comm q k]
    rw [h2, Nat.mul_comm I.L_den p]
    omega
  have hcomp_ge : I.L_den * p ≤ q * (I.L_den - (v * I.L_num - k * I.L_den)) := by
    have hsub_eq : I.L_den - (v * I.L_num - k * I.L_den) = (k + 1) * I.L_den - v * I.L_num := by
      rw [Nat.succ_mul]; omega
    rw [hsub_eq, Nat.mul_sub]
    have h1 : (v * I.L_num) * q + I.L_den * p ≤ ((k + 1) * q) * I.L_den := by
      have c1 : I.L_num * v * q = (v * I.L_num) * q := by rw [Nat.mul_comm I.L_num v]
      have c2 : ((k + 1) * q - p) * I.L_den + p * I.L_den = ((k + 1) * q) * I.L_den := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by
          have : q ≤ (k + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos k)
          omega)]
      rw [Nat.mul_comm I.L_den p]
      omega
    have c3 : q * ((k + 1) * I.L_den) = ((k + 1) * q) * I.L_den := by
      rw [← Nat.mul_assoc, Nat.mul_comm q (k + 1)]
    have c4 : q * (v * I.L_num) = (v * I.L_num) * q := Nat.mul_comm _ _
    omega
  by_cases hle : v * I.L_num - k * I.L_den ≤ I.L_den - (v * I.L_num - k * I.L_den)
  · rw [show Nat.min (v * I.L_num - k * I.L_den) (I.L_den - (v * I.L_num - k * I.L_den)) = v * I.L_num - k * I.L_den from Nat.min_eq_left hle]
    exact hrem_ge
  · rw [show Nat.min (v * I.L_num - k * I.L_den) (I.L_den - (v * I.L_num - k * I.L_den)) = I.L_den - (v * I.L_num - k * I.L_den) from Nat.min_eq_right (Nat.le_of_not_le hle)]
    exact hcomp_ge

/-- **Core Nested-Interval Step Lemma (Pure `Nat` Arithmetic)**:
    Given ANY interval `I = [L, R]` and speed `b > 0` satisfying the exact gap condition:
      `2 * (q - p) * L_den * R_den <= b * (R_num * L_den - L_num * R_den) * q`
    (equivalently `b * (R - L) >= 2 * (q - p) / q`),
    there exists a subinterval `I' = [(k*q + p)/(b*q), ((k+1)*q - p)/(b*q)] ⊆ I`
    on which `b` is safe (`SafeOnInterval b p q I'`). -/
theorem nested_interval_step {p q b : Nat} (hp : 0 < p) (hpq : 2 * p < q) (hb : 0 < b)
    (I : NatInterval)
    (hgap : 2 * (q - p) * I.L_den * I.R_den ≤
            b * (I.R_num * I.L_den - I.L_num * I.R_den) * q) :
    ∃ k : Nat, ∃ I' : NatInterval,
      I'.L_num = k * q + p ∧ I'.L_den = b * q ∧
      I'.R_num = (k + 1) * q - p ∧ I'.R_den = b * q ∧
      SubInterval I' I ∧ SafeOnInterval b p q I' := by
  let D : Nat := q * I.L_den
  have hD : 0 < D := Nat.mul_pos (by omega) I.L_den_pos
  let k : Nat :=
    if b * q * I.L_num ≤ p * I.L_den then 0
    else (b * q * I.L_num - p * I.L_den + D - 1) / D
  have hk_low : b * q * I.L_num ≤ (k * q + p) * I.L_den := by
    dsimp [k]
    split
    · rename_i hle
      simpa using hle
    · rename_i hgt
      let X := b * q * I.L_num - p * I.L_den
      have hceil : X ≤ ((X + D - 1) / D) * D := by
        have hdiv := Nat.div_add_mod (X + D - 1) D
        have hmod := Nat.mod_lt (X + D - 1) hD
        rw [Nat.mul_comm] at hdiv
        omega
      have hdist : ((X + D - 1) / D) * D = ((X + D - 1) / D) * q * I.L_den := by
        dsimp [D]; rw [Nat.mul_assoc]
      have hdist2 : (((X + D - 1) / D) * q + p) * I.L_den =
                    ((X + D - 1) / D) * q * I.L_den + p * I.L_den :=
        Nat.add_mul _ _ _
      dsimp only [X] at hceil hdist hdist2
      omega
  have hk_hi : k * D < b * q * I.L_num + (q - p) * I.L_den := by
    dsimp [k]
    split
    · have : 0 < (q - p) * I.L_den := Nat.mul_pos (by omega) I.L_den_pos
      omega
    · rename_i hgt
      let X := b * q * I.L_num - p * I.L_den
      have hdiv := Nat.div_add_mod (X + D - 1) D
      rw [Nat.mul_comm] at hdiv
      have hle : ((X + D - 1) / D) * D ≤ X + D - 1 := by omega
      have hqp : (q - p) * I.L_den + p * I.L_den = D := by
        dsimp [D]; rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      dsimp only [X] at hle
      omega
  have hbq : 0 < b * q := Nat.mul_pos hb (by omega)
  have hle_lr' : (k * q + p) * (b * q) ≤ ((k + 1) * q - p) * (b * q) := by
    apply Nat.mul_le_mul_right
    have : (k + 1) * q = k * q + q := Nat.succ_mul k q
    omega
  let I' : NatInterval := {
    L_num := k * q + p
    L_den := b * q
    R_num := (k + 1) * q - p
    R_den := b * q
    L_den_pos := hbq
    R_den_pos := hbq
    le_lr := hle_lr'
  }
  refine ⟨k, I', rfl, rfl, rfl, rfl, ?_, ?_⟩
  · constructor
    · rw [Nat.mul_comm I.L_num (b * q)]
      exact hk_low
    · have hmul : (((k + 1) * q - p) * I.R_den) * I.L_den ≤ (I.R_num * (b * q)) * I.L_den := by
        have hstep1 : ((k + 1) * q - p) * I.L_den = k * D + (q - p) * I.L_den := by
          have : (k + 1) * q - p = k * q + (q - p) := by
            rw [Nat.succ_mul]; omega
          rw [this, Nat.add_mul]
          dsimp [D]
          rw [Nat.mul_assoc]
        have hstep2 : ((k + 1) * q - p) * I.L_den ≤ b * q * I.L_num + 2 * (q - p) * I.L_den := by
          have h2 : 2 * (q - p) * I.L_den = (q - p) * I.L_den + (q - p) * I.L_den := by
            rw [Nat.two_mul, Nat.add_mul]
          omega
        have hstep3 := Nat.mul_le_mul_right I.R_den hstep2
        have hstep4 : (b * q * I.L_num + 2 * (q - p) * I.L_den) * I.R_den =
                      b * (I.L_num * I.R_den) * q + 2 * (q - p) * I.L_den * I.R_den := by
          rw [Nat.add_mul]
          congr 1
          rw [Nat.mul_assoc b q I.L_num, Nat.mul_comm q I.L_num, ← Nat.mul_assoc b I.L_num q,
              Nat.mul_assoc (b * I.L_num) q I.R_den, Nat.mul_comm q I.R_den,
              ← Nat.mul_assoc (b * I.L_num) I.R_den q, Nat.mul_assoc b I.L_num I.R_den]
        have hstep5 : b * (I.L_num * I.R_den) * q + b * (I.R_num * I.L_den - I.L_num * I.R_den) * q =
                      (I.R_num * (b * q)) * I.L_den := by
          rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_sub_of_le I.le_lr]
          rw [Nat.mul_comm b (I.R_num * I.L_den), Nat.mul_assoc I.R_num I.L_den b,
              Nat.mul_assoc I.R_num (I.L_den * b) q, Nat.mul_assoc I.L_den b q,
              Nat.mul_comm I.L_den (b * q), ← Nat.mul_assoc]
        have hcomm : (((k + 1) * q - p) * I.R_den) * I.L_den = ((k + 1) * q - p) * I.L_den * I.R_den := by
          rw [Nat.mul_assoc, Nat.mul_comm I.R_den I.L_den, ← Nat.mul_assoc]
        omega
      exact Nat.le_of_mul_le_mul_right hmul I.L_den_pos
  · refine ⟨k, ?_, ?_⟩
    · dsimp [I']; rw [Nat.mul_assoc (k * q + p) b q]; exact Nat.le_refl _
    · dsimp [I']; rw [Nat.mul_assoc ((k + 1) * q - p) b q]; exact Nat.le_refl _

/-- Recursive lacunary tail condition: every speed is positive and consecutive speeds satisfy
    `(q - 2 * p) * b_{j+1} >= 2 * (q - p) * b_j`. -/
def LacunaryTail (p q : Nat) : List Nat → Prop
  | [] => True
  | [b] => 0 < b
  | b1 :: b2 :: rest =>
    0 < b1 ∧ 2 * (q - p) * b1 ≤ (q - 2 * p) * b2 ∧ LacunaryTail p q (b2 :: rest)

/-- Inductive nested-interval engine for any lacunary tail `B` starting from an interval `I`. -/
theorem nested_interval_tail {p q : Nat} (hp : 0 < p) (hpq : 2 * p < q) :
    ∀ (B : List Nat) (I : NatInterval),
      LacunaryTail p q B →
      (∀ b1 rest, B = b1 :: rest →
        2 * (q - p) * I.L_den * I.R_den ≤
        b1 * (I.R_num * I.L_den - I.L_num * I.R_den) * q) →
      ∃ I_final : NatInterval,
        SubInterval I_final I ∧ ∀ b ∈ B, SafeOnInterval b p q I_final := by
  intro B
  induction B with
  | nil =>
    intro I _ _
    exact ⟨I, ⟨Nat.le_refl _, Nat.le_refl _⟩, fun _ h => nomatch h⟩
  | cons b1 rest ih =>
    intro I htail hbridge
    have hb1 : 0 < b1 := by
      cases rest with
      | nil => exact htail
      | cons b2 tl => exact htail.1
    have hgap1 := hbridge b1 rest rfl
    obtain ⟨k, I1, hLn, hLd, hRn, hRd, hsub1, hsafe1⟩ :=
      nested_interval_step hp hpq hb1 I hgap1
    have htail_rest : LacunaryTail p q rest := by
      cases rest with
      | nil => trivial
      | cons b2 tl => exact htail.2.2
    have hbridge_rest : ∀ b2 tl, rest = b2 :: tl →
        2 * (q - p) * I1.L_den * I1.R_den ≤
        b2 * (I1.R_num * I1.L_den - I1.L_num * I1.R_den) * q := by
      intro b2 tl hrest
      subst hrest
      have hstep : 2 * (q - p) * b1 ≤ (q - 2 * p) * b2 := htail.2.1
      rw [hLn, hLd, hRn, hRd]
      have hdiff : ((k + 1) * q - p) * (b1 * q) - (k * q + p) * (b1 * q) =
                   (q - 2 * p) * (b1 * q) := by
        rw [← Nat.sub_mul]
        congr 1
        rw [Nat.succ_mul]
        omega
      rw [hdiff]
      have hL : 2 * (q - p) * (b1 * q) * (b1 * q) = (2 * (q - p) * b1) * (q * (b1 * q)) := by
        rw [← Nat.mul_assoc (2 * (q - p)) b1 q, Nat.mul_assoc (2 * (q - p) * b1) q (b1 * q)]
      have hR : b2 * ((q - 2 * p) * (b1 * q)) * q = ((q - 2 * p) * b2) * (q * (b1 * q)) := by
        rw [Nat.mul_comm b2 ((q - 2 * p) * (b1 * q)), Nat.mul_assoc (q - 2 * p) (b1 * q) b2,
            Nat.mul_comm (b1 * q) b2, ← Nat.mul_assoc (q - 2 * p) b2 (b1 * q),
            Nat.mul_assoc ((q - 2 * p) * b2) (b1 * q) q, Nat.mul_comm (b1 * q) q]
      rw [hL, hR]
      exact Nat.mul_le_mul_right (q * (b1 * q)) hstep
    obtain ⟨I_final, hsub_f, hsafe_rest⟩ := ih I1 htail_rest hbridge_rest
    refine ⟨I_final, subInterval_trans hsub_f hsub1, ?_⟩
    intro b hb
    cases hb with
    | head => exact safeOnInterval_sub hsub_f hsafe1
    | tail _ hmem => exact hsafe_rest b hmem

/-- **Theorem 3a (Hybrid Head-Interval + Lacunary Tail Theorem, General Threshold `p / q`)**:
    Let `0 < p`, `2 * p < q`, `0 < a`, `0 < M`, and `p * M < (q - p) * a`.
    If `A ⊆ [a, M]` and `B` is a `(p, q)`-lacunary tail satisfying the exact bridge
    inequality `2 * (q - p) * a * M <= b_1 * ((q - p) * a - p * M)` (when `B = b_1 :: _`),
    then `A ++ B` has an explicit rational witness certifying `ML(A ++ B) >= p / q`. -/
theorem hybrid_interval_lacunary_general {A B : List Nat} {a M p q : Nat}
    (hp : 0 < p) (hpq : 2 * p < q) (ha : 0 < a) (hM_pos : 0 < M) (hM : p * M < (q - p) * a)
    (hA : ∀ v ∈ A, a ≤ v ∧ v ≤ M)
    (hB : LacunaryTail p q B)
    (hbridge : ∀ b1 rest, B = b1 :: rest →
      2 * (q - p) * a * M ≤ b1 * ((q - p) * a - p * M)) :
    HasRationalWitnessMLGe (A ++ B) p q := by
  let I0 : NatInterval := {
    L_num := p
    L_den := q * a
    R_num := q - p
    R_den := q * M
    L_den_pos := Nat.mul_pos (by omega) ha
    R_den_pos := Nat.mul_pos (by omega) hM_pos
    le_lr := by
      have h1 : p * (q * M) = (p * M) * q := by
        rw [Nat.mul_comm q M, ← Nat.mul_assoc]
      have h2 : (q - p) * (q * a) = ((q - p) * a) * q := by
        rw [Nat.mul_comm q a, ← Nat.mul_assoc]
      rw [h1, h2]
      exact Nat.mul_le_mul_right q (Nat.le_of_lt hM)
  }
  have hbridge_I0 : ∀ b1 rest, B = b1 :: rest →
      2 * (q - p) * I0.L_den * I0.R_den ≤
      b1 * (I0.R_num * I0.L_den - I0.L_num * I0.R_den) * q := by
    intro b1 rest hBeq
    have hb := hbridge b1 rest hBeq
    dsimp [I0]
    have hdiff : (q - p) * (q * a) - p * (q * M) = ((q - p) * a - p * M) * q := by
      have c1 : (q - p) * (q * a) = ((q - p) * a) * q := by
        rw [Nat.mul_comm q a, ← Nat.mul_assoc]
      have c2 : p * (q * M) = (p * M) * q := by
        rw [Nat.mul_comm q M, ← Nat.mul_assoc]
      rw [c1, c2, ← Nat.sub_mul]
    rw [hdiff]
    have hL : 2 * (q - p) * (q * a) * (q * M) = (2 * (q - p) * a * M) * (q * q) := by
      rw [← Nat.mul_assoc (2 * (q - p)) q a, Nat.mul_assoc (2 * (q - p)) q a,
          Nat.mul_comm q a, ← Nat.mul_assoc (2 * (q - p)) a q,
          Nat.mul_assoc (2 * (q - p) * a) q (q * M),
          ← Nat.mul_assoc q q M, Nat.mul_comm (q * q) M,
          ← Nat.mul_assoc (2 * (q - p) * a) M (q * q)]
    have hR : b1 * (((q - p) * a - p * M) * q) * q = (b1 * ((q - p) * a - p * M)) * (q * q) := by
      rw [← Nat.mul_assoc b1, Nat.mul_assoc (b1 * ((q - p) * a - p * M)) q q]
    rw [hL, hR]
    exact Nat.mul_le_mul_right (q * q) hb
  obtain ⟨I_final, hsub, hsafeB⟩ := nested_interval_tail hp hpq B I0 hB hbridge_I0
  refine ⟨I_final.L_num, I_final.L_den, I_final.L_den_pos, ?_⟩
  intro v hv
  rw [List.mem_append] at hv
  cases hv with
  | inl hvA =>
    have ⟨hv_lo, hv_hi⟩ := hA v hvA
    have hsafe0 : SafeOnInterval v p q I0 := by
      refine ⟨0, ?_, ?_⟩
      · dsimp [I0]
        rw [Nat.zero_mul, Nat.zero_add]
        have h1 : p * (q * a) = p * a * q := by
          rw [Nat.mul_comm q a, ← Nat.mul_assoc]
        rw [h1]
        exact Nat.mul_le_mul_right q (Nat.mul_le_mul_left p hv_lo)
      · dsimp [I0]
        rw [Nat.one_mul]
        have h1 : (q - p) * (q * M) = (q - p) * M * q := by
          rw [Nat.mul_comm q M, ← Nat.mul_assoc]
        rw [h1]
        exact Nat.mul_le_mul_right q (Nat.mul_le_mul_left (q - p) hv_hi)
    exact safeOnInterval_implies_distToIntGe hp hpq (safeOnInterval_sub hsub hsafe0)
  | inr hvB =>
    exact safeOnInterval_implies_distToIntGe hp hpq (hsafeB v hvB)

/-- **Theorem 3b (Hybrid Head-Interval + Lacunary Tail for Conjecture 1.20, all `n >= 3`)**:
    Instantiating Theorem 3a at `p = 1, q = n` (`n >= 3`):
    If `A ⊆ [a, M]` (`0 < a`, `0 < M`, `M < (n - 1) * a`), `B` is `(1, n)`-lacunary
    (`(n - 2) * b_{j+1} >= 2 * (n - 1) * b_j`), and `b_1 * ((n - 1) * a - M) >= 2 * (n - 1) * a * M`
    (when `B = b_1 :: _`), then `ML(A ++ B) >= 1 / n`. -/
theorem hybrid_interval_lacunary_conjecture_1_20 {A B : List Nat} {a M n : Nat}
    (hn : 3 ≤ n) (ha : 0 < a) (hM_pos : 0 < M) (hM : M < (n - 1) * a)
    (hA : ∀ v ∈ A, a ≤ v ∧ v ≤ M)
    (hB : LacunaryTail 1 n B)
    (hbridge : ∀ b1 rest, B = b1 :: rest →
      2 * (n - 1) * a * M ≤ b1 * ((n - 1) * a - M)) :
    HasRationalWitnessMLGe (A ++ B) 1 n := by
  apply hybrid_interval_lacunary_general (p := 1) (q := n) (by omega) (by omega) ha hM_pos
  · simpa using hM
  · exact hA
  · exact hB
  · intro b1 rest hBeq
    simpa using hbridge b1 rest hBeq

/-- **Corollary 3c (Pure Lacunary Speeds at Threshold `1 / n`, all `n >= 3`)**:
    Every non-empty speed list `b0 :: B` satisfying `LacunaryTail 1 n (b0 :: B)`
    (i.e. `(n - 2) * b_{j+1} >= 2 * (n - 1) * b_j`) satisfies `ML(b0 :: B) >= 1 / n`. -/
theorem pure_lacunary_conjecture_1_20 {b0 : Nat} {B : List Nat} {n : Nat}
    (hn : 3 ≤ n) (hlac : LacunaryTail 1 n (b0 :: B)) :
    HasRationalWitnessMLGe (b0 :: B) 1 n := by
  have hb0 : 0 < b0 := by
    cases B with
    | nil => exact hlac
    | cons _ _ => exact hlac.1
  have hB : LacunaryTail 1 n B := by
    cases B with
    | nil => trivial
    | cons _ _ => exact hlac.2.2
  have hA : ∀ v ∈ [b0], b0 ≤ v ∧ v ≤ b0 := by
    intro v hv
    simp at hv
    subst hv
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hM : b0 < (n - 1) * b0 := by
    have : 2 ≤ n - 1 := by omega
    have hmul : 2 * b0 ≤ (n - 1) * b0 := Nat.mul_le_mul_right b0 this
    omega
  have hbridge : ∀ b1 rest, B = b1 :: rest →
      2 * (n - 1) * b0 * b0 ≤ b1 * ((n - 1) * b0 - b0) := by
    intro b1 rest hBeq
    subst hBeq
    have hstep : 2 * (n - 1) * b0 ≤ (n - 2) * b1 := hlac.2.1
    have hsub : (n - 1) * b0 - b0 = (n - 2) * b0 := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, Nat.succ_mul]
      omega
    rw [hsub]
    have hR : b1 * ((n - 2) * b0) = ((n - 2) * b1) * b0 := by
      rw [← Nat.mul_assoc, Nat.mul_comm b1 (n - 2)]
    rw [hR]
    exact Nat.mul_le_mul_right b0 hstep
  exact hybrid_interval_lacunary_conjecture_1_20 hn hb0 hb0 hM hA hB hbridge

/-! ## Section 7: Theorem 5 — Exact Sharpness Certificate (`{1, 2, 6, 11}` and `{1, 2, 3, 4}`) -/

/-- Decidable check for `DistinctSumFree` on a concrete list. -/
def isDistinctSumFreeBool (V : List Nat) : Bool :=
  V.all fun a => V.all fun b => V.all fun c =>
    if a != b && a != c && b != c then a + b != c else true

theorem distinctSumFree_of_bool {V : List Nat} (h : isDistinctSumFreeBool V = true) :
    DistinctSumFree V := by
  intro a ha b hb c hc hab hac hbc habc
  unfold isDistinctSumFreeBool at h
  rw [List.all_eq_true] at h
  have h1 := h a ha
  rw [List.all_eq_true] at h1
  have h2 := h1 b hb
  rw [List.all_eq_true] at h2
  have h3 := h2 c hc
  have hcond : (a != b && a != c && b != c) = true := by
    simp [hab, hac, hbc]
  rw [hcond] at h3
  simp [habc] at h3

/-- Helper for closed-interval cover checks on `[0, 1/2]` in any `ArchimedeanOrderedField R`:
    if `a_num <= a_den * u` and `b_den * u <= b_num` and `k * q - p <= q * v * (a_num / a_den)`
    and `q * v * (b_num / b_den) <= k * q + p`, then `DistToIntLeReal v u p q`. -/
theorem distToIntLeReal_of_interval {R : Type} [F : ArchimedeanOrderedField R]
    {v k p q a_num a_den b_num b_den : Nat} {u : R}
    (ha_pos : 0 < a_den) (hb_pos : 0 < b_den)
    (hu_lo : F.le (AOF.ofNat a_num) (F.mul (AOF.ofNat a_den) u))
    (hu_hi : F.le (F.mul (AOF.ofNat b_den) u) (AOF.ofNat b_num))
    (hcheck_lo : ((k * q : Int) - (p : Int)) * (a_den : Int) ≤ (q * v * a_num : Int))
    (hcheck_hi : q * v * b_num ≤ (k * q + p) * b_den) :
    AOF.DistToIntLeReal v u p q := by
  apply AOF.distToIntLeReal_of_bounds (k := k)
  · -- Show (k*q - p) <= (q*v) * u by multiplying by a_den > 0 then by a_den⁻¹ >= 0
    have h1 : F.le (AOF.ofInt (R := R) (((k * q : Int) - (p : Int)) * (a_den : Int)))
                   (AOF.ofInt (R := R) (q * v * a_num : Int)) :=
      AOF.ofInt_le_ofInt hcheck_lo
    have h2 : F.le (F.mul (AOF.ofNat (R := R) (q * v)) (AOF.ofNat a_num))
                   (F.mul (AOF.ofNat (R := R) (q * v)) (F.mul (AOF.ofNat a_den) u)) :=
      AOF.mul_le_mul_of_nonneg_left (AOF.ofNat_nonneg (q * v)) hu_lo
    have h2L : AOF.ofInt (R := R) (q * v * a_num : Int) =
               F.mul (AOF.ofNat (q * v)) (AOF.ofNat a_num) := by
      change AOF.ofNat (q * v * a_num) = _
      exact AOF.ofNat_mul (q * v) a_num
    rw [h2L] at h1
    have h3 := F.le_trans _ _ _ h1 h2
    rw [AOF.ofInt_mul] at h3
    have hmul := AOF.mul_le_mul_of_nonneg_right (AOF.inv_nonneg_of_pos ha_pos) h3
    have ha_ne : AOF.ofNat (R := R) a_den ≠ F.zero := AOF.ofNat_ne_zero_of_pos ha_pos
    have hL : F.mul (F.mul (AOF.ofInt (R := R) ((k * q : Int) - (p : Int))) (AOF.ofNat a_den))
                    (F.inv (AOF.ofNat a_den)) =
              AOF.ofInt ((k * q : Int) - (p : Int)) := by
      rw [F.mul_assoc, F.mul_inv_cancel _ ha_ne, F.mul_one]
    have hR : F.mul (F.mul (AOF.ofNat (R := R) (q * v)) (F.mul (AOF.ofNat a_den) u))
                    (F.inv (AOF.ofNat a_den)) =
              F.mul (AOF.ofNat (q * v)) u := by
      rw [F.mul_assoc (AOF.ofNat (q * v)), F.mul_assoc (AOF.ofNat a_den),
          F.mul_comm u, ← F.mul_assoc (AOF.ofNat a_den), F.mul_inv_cancel _ ha_ne, AOF.one_mul]
    change F.le (F.mul (F.mul (AOF.ofInt ((k * q : Int) - (p : Int))) (AOF.ofNat a_den)) (F.inv (AOF.ofNat a_den)))
                (F.mul (F.mul (AOF.ofNat (q * v)) (F.mul (AOF.ofNat a_den) u)) (F.inv (AOF.ofNat a_den))) at hmul
    rw [hL, hR] at hmul
    exact hmul
  · -- Show (q*v) * u <= k*q + p by multiplying by b_den > 0 then by b_den⁻¹ >= 0
    have h1 : F.le (F.mul (AOF.ofNat (R := R) (q * v)) (F.mul (AOF.ofNat b_den) u))
                   (F.mul (AOF.ofNat (R := R) (q * v)) (AOF.ofNat b_num)) :=
      AOF.mul_le_mul_of_nonneg_left (AOF.ofNat_nonneg (q * v)) hu_hi
    have h2 : F.le (AOF.ofNat (R := R) (q * v * b_num))
                   (AOF.ofNat (R := R) ((k * q + p) * b_den)) :=
      AOF.ofNat_le_ofNat hcheck_hi
    rw [AOF.ofNat_mul (q * v) b_num] at h2
    have h3 := F.le_trans _ _ _ h1 h2
    rw [AOF.ofNat_mul (k * q + p) b_den] at h3
    have hmul := AOF.mul_le_mul_of_nonneg_right (AOF.inv_nonneg_of_pos hb_pos) h3
    have hb_ne : AOF.ofNat (R := R) b_den ≠ F.zero := AOF.ofNat_ne_zero_of_pos hb_pos
    have hL : F.mul (F.mul (AOF.ofNat (R := R) (q * v)) (F.mul (AOF.ofNat b_den) u))
                    (F.inv (AOF.ofNat b_den)) =
              F.mul (AOF.ofNat (q * v)) u := by
      rw [F.mul_assoc (AOF.ofNat (q * v)), F.mul_assoc (AOF.ofNat b_den),
          F.mul_comm u, ← F.mul_assoc (AOF.ofNat b_den), F.mul_inv_cancel _ hb_ne, AOF.one_mul]
    have hR : F.mul (F.mul (AOF.ofNat (R := R) (k * q + p)) (AOF.ofNat b_den))
                    (F.inv (AOF.ofNat b_den)) =
              AOF.ofNat (k * q + p) := by
      rw [F.mul_assoc, F.mul_inv_cancel _ hb_ne, F.mul_one]
    rw [hL, hR] at hmul
    exact hmul

/-- **Theorem 5a (Exact Sharpness of Strict `< 1/n` in Conjecture 1.20)**:
    The 4-element speed set `V_0 = [1, 2, 6, 11]` satisfies:
      (1) `DistinctSumFree [1, 2, 6, 11]` (no distinct `a, b, c` with `a + b = c`),
      (2) `ML([1, 2, 6, 11]) >= 1/4` (witnessed by `t = 1/4`), and
      (3) `ML([1, 2, 6, 11]) <= 1/4` over EVERY `ArchimedeanOrderedField R` (including `ℝ`),
          via the 4-interval closed cover `[0, 1/4], [1/4, 13/44], [7/24, 3/8], [3/8, 1/2]`. -/
theorem sharp_boundary_1_2_6_11 (R : Type) [F : ArchimedeanOrderedField R] :
    DistinctSumFree [1, 2, 6, 11] ∧
    AOF.MLGeReal (R := R) [1, 2, 6, 11] 1 4 ∧
    AOF.MLLeReal (R := R) [1, 2, 6, 11] 1 4 := by
  refine ⟨distinctSumFree_of_bool (by decide), ?_, ?_⟩
  · apply AOF.rational_witness_implies_real
    refine ⟨1, 4, by omega, ?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl | rfl <;> (unfold DistToIntGe distToIntScaled; decide)
  · apply AOF.mlLeReal_of_half_interval
    intro u hu0 hu_half
    -- 4-interval closed cover of [0, 1/2] at delta = 1/4:
    --   [0, 1/4]     covered by v=1,  k=0
    --   [1/4, 13/44] covered by v=11, k=3
    --   [13/44, 3/8] covered by v=6,  k=2  (since 7/24 < 13/44)
    --   [3/8, 1/2]   covered by v=2,  k=1
    rcases F.le_total (F.mul (AOF.ofNat 4) u) (AOF.ofNat 1) with h1 | h1
    · refine ⟨1, by simp, ?_⟩
      exact distToIntLeReal_of_interval (v := 1) (k := 0) (p := 1) (q := 4)
        (a_num := 0) (a_den := 1) (b_num := 1) (b_den := 4)
        (by omega) (by omega) (by simpa [AOF.ofNat, ofNatRaw, AOF.zero_add, AOF.one_mul] using hu0)
        h1 (by decide) (by decide)
    · rcases F.le_total (F.mul (AOF.ofNat 44) u) (AOF.ofNat 13) with h2 | h2
      · refine ⟨11, by simp, ?_⟩
        exact distToIntLeReal_of_interval (v := 11) (k := 3) (p := 1) (q := 4)
          (a_num := 1) (a_den := 4) (b_num := 13) (b_den := 44)
          (by omega) (by omega) h1 h2 (by decide) (by decide)
      · rcases F.le_total (F.mul (AOF.ofNat 8) u) (AOF.ofNat 3) with h3 | h3
        · refine ⟨6, by simp, ?_⟩
          exact distToIntLeReal_of_interval (v := 6) (k := 2) (p := 1) (q := 4)
            (a_num := 13) (a_den := 44) (b_num := 3) (b_den := 8)
            (by omega) (by omega) h2 h3 (by decide) (by decide)
        · refine ⟨2, by simp, ?_⟩
          have hu_half' : F.le (F.mul (AOF.ofNat 2) u) (AOF.ofNat 1) := by
            simpa [AOF.ofNat, ofNatRaw, AOF.zero_add] using hu_half
          exact distToIntLeReal_of_interval (v := 2) (k := 1) (p := 1) (q := 4)
            (a_num := 3) (a_den := 8) (b_num := 1) (b_den := 2)
            (by omega) (by omega) h3 hu_half' (by decide) (by decide)

/-- **Theorem 5b (Certified Barely-Lonely Set `[1, 2, 3, 4]` with `ML <= 1/5 < 1/4`)**:
    `V_1 = [1, 2, 3, 4]` contains the distinct sum triple `1 + 2 = 3` and satisfies
    `ML([1, 2, 3, 4]) <= 1 / 5` (strictly `< 1/4`) over EVERY `ArchimedeanOrderedField R`,
    via the 4-interval closed cover `[0, 1/5], [1/5, 3/10], [3/10, 2/5], [2/5, 1/2]`. -/
theorem barely_lonely_1_2_3_4 (R : Type) [F : ArchimedeanOrderedField R] :
    (∃ a ∈ [1, 2, 3, 4], ∃ b ∈ [1, 2, 3, 4], ∃ c ∈ [1, 2, 3, 4],
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b = c) ∧
    AOF.MLLeReal (R := R) [1, 2, 3, 4] 1 5 := by
  refine ⟨⟨1, by simp, 2, by simp, 3, by simp, by omega, by omega, by omega, by omega⟩, ?_⟩
  apply AOF.mlLeReal_of_half_interval
  intro u hu0 hu_half
  -- 4-interval closed cover of [0, 1/2] at delta = 1/5:
  --   [0, 1/5]    covered by v=1, k=0
  --   [1/5, 3/10] covered by v=4, k=1
  --   [3/10, 2/5] covered by v=3, k=1  (since 4/15 < 3/10)
  --   [2/5, 1/2]  covered by v=2, k=1
  rcases F.le_total (F.mul (AOF.ofNat 5) u) (AOF.ofNat 1) with h1 | h1
  · refine ⟨1, by simp, ?_⟩
    exact distToIntLeReal_of_interval (v := 1) (k := 0) (p := 1) (q := 5)
      (a_num := 0) (a_den := 1) (b_num := 1) (b_den := 5)
      (by omega) (by omega) (by simpa [AOF.ofNat, ofNatRaw, AOF.zero_add, AOF.one_mul] using hu0)
      h1 (by decide) (by decide)
  · rcases F.le_total (F.mul (AOF.ofNat 10) u) (AOF.ofNat 3) with h2 | h2
    · refine ⟨4, by simp, ?_⟩
      exact distToIntLeReal_of_interval (v := 4) (k := 1) (p := 1) (q := 5)
        (a_num := 1) (a_den := 5) (b_num := 3) (b_den := 10)
        (by omega) (by omega) h1 h2 (by decide) (by decide)
    · rcases F.le_total (F.mul (AOF.ofNat 5) u) (AOF.ofNat 2) with h3 | h3
      · refine ⟨3, by simp, ?_⟩
        exact distToIntLeReal_of_interval (v := 3) (k := 1) (p := 1) (q := 5)
          (a_num := 3) (a_den := 10) (b_num := 2) (b_den := 5)
          (by omega) (by omega) h2 h3 (by decide) (by decide)
      · refine ⟨2, by simp, ?_⟩
        have hu_half' : F.le (F.mul (AOF.ofNat 2) u) (AOF.ofNat 1) := by
          simpa [AOF.ofNat, ofNatRaw, AOF.zero_add] using hu_half
        exact distToIntLeReal_of_interval (v := 2) (k := 1) (p := 1) (q := 5)
          (a_num := 2) (a_den := 5) (b_num := 1) (b_den := 2)
          (by omega) (by omega) h3 hu_half' (by decide) (by decide)

end BarelyLonelyRunners

/-! ## Section 8: Explicit Kernel Axiom Audit -/

#print axioms BarelyLonelyRunners.AOF.rational_witness_implies_real
#print axioms BarelyLonelyRunners.AOF.mlLeReal_of_half_interval
#print axioms BarelyLonelyRunners.divisibility_obstruction
#print axioms BarelyLonelyRunners.divisibility_obstruction_n
#print axioms BarelyLonelyRunners.dilated_modular_lower_bound
#print axioms BarelyLonelyRunners.dilated_modular_middle_third
#print axioms BarelyLonelyRunners.dilated_modular_middle_third_n
#print axioms BarelyLonelyRunners.interval_sum_free_sharp_bound
#print axioms BarelyLonelyRunners.interval_sum_free_conjecture_1_20
#print axioms BarelyLonelyRunners.hybrid_interval_lacunary_general
#print axioms BarelyLonelyRunners.hybrid_interval_lacunary_conjecture_1_20
#print axioms BarelyLonelyRunners.pure_lacunary_conjecture_1_20
#print axioms BarelyLonelyRunners.sharp_boundary_1_2_6_11
#print axioms BarelyLonelyRunners.barely_lonely_1_2_3_4
