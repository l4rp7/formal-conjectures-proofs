/-
  Formal Refutation of MathOverflow #487821
  "An invertibility property of submatrices of a matrix"
  https://mathoverflow.net/questions/487821/an-invertibility-property-of-submatrices-of-a-matrix

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Toolchain: Pure Lean 4 v4.33.1 (zero Mathlib, zero sorry, zero native_decide, standard axioms only)

  Summary of Results:
  We construct the finite field GF(32) = F_2[t] / (t^5 + t^2 + 1) from scratch,
  prove all commutative field axioms, and define the 3 x 32 matrix M over GF(32)
  with rows (1, x, x^4) for x in GF(32) (a Segre translation oval in PG(2, 32)).
  We prove:
    1. Every k x k submatrix of the first k rows of M is invertible for k = 1, 2, 3
       (and hence rank(M) = 3).
    2. `refute_mo_487821_scaled`: M CANNOT be written as M_{i,x} = s(x) * phi_i(z(x))
       for ANY basis (phi_0, phi_1, phi_2) of degree-<=2 polynomials over GF(32),
       ANY column scalars s : GF32 -> GF32, and ANY evaluation points z : GF32 -> GF32.
       This refutes Will Sawin's column-scaled characterization at r = 3.
    3. `refute_mo_487821_literal`: Setting s(x) = 1 immediately refutes the original
       unscaled conjecture M_{i,x} = phi_i(z(x)) as well.
    4. `mo_487821_r2_holds`: Companion positive theorem confirming that Will Sawin's
       column-scaled characterization DOES hold for r = 2 over GF(32).
-/

namespace MO487821

/-! ## Part 1: Explicit Construction and Field Axioms for GF(32) = F_2[t] / (t^5 + t^2 + 1) -/

abbrev GF32 := Fin 32

private theorem xor_lt_32 (a b : GF32) : a.val ^^^ b.val < 32 :=
  Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt

def gfZero : GF32 := ⟨0, by decide⟩
def gfOne  : GF32 := ⟨1, by decide⟩

def gfAdd (a b : GF32) : GF32 := ⟨a.val ^^^ b.val, xor_lt_32 a b⟩

private theorem xtime_bound : ∀ a : GF32, ¬ (a.val <<< 1 < 32) → (a.val <<< 1) ^^^ 37 < 32 := by
  decide

/-- Multiplication by the generator `t` (represented by `2`) modulo `t^5 + t^2 + 1` (`37`). -/
def xtime (a : GF32) : GF32 :=
  if h : a.val <<< 1 < 32 then ⟨a.val <<< 1, h⟩
  else ⟨(a.val <<< 1) ^^^ 37, xtime_bound a h⟩

instance : Zero GF32 := ⟨gfZero⟩
instance : One  GF32 := ⟨gfOne⟩
instance : Add  GF32 := ⟨gfAdd⟩

def gfMul (a b : GF32) : GF32 :=
  let a1 := xtime a
  let a2 := xtime a1
  let a3 := xtime a2
  let a4 := xtime a3
  let t0 : GF32 := if b.val &&& 1 != 0 then a  else 0
  let t1 : GF32 := if b.val &&& 2 != 0 then a1 else 0
  let t2 : GF32 := if b.val &&& 4 != 0 then a2 else 0
  let t3 : GF32 := if b.val &&& 8 != 0 then a3 else 0
  let t4 : GF32 := if b.val &&& 16 != 0 then a4 else 0
  t0 + (t1 + (t2 + (t3 + t4)))

instance : Mul GF32 := ⟨gfMul⟩

def gfSq (a : GF32) : GF32 := a * a
def gfPow3 (a : GF32) : GF32 := a * gfSq a
def gfPow4 (a : GF32) : GF32 := gfSq (gfSq a)
def gfPow5 (a : GF32) : GF32 := a * gfPow4 a
def gfPow8 (a : GF32) : GF32 := gfSq (gfPow4 a)

/-- Multiplicative inverse via `a^30` in `GF(32)` (returns `0` on `0`). -/
def gfInv (a : GF32) : GF32 :=
  let a2  := gfSq a
  let a4  := gfSq a2
  let a8  := gfSq a4
  let a16 := gfSq a8
  a2 * (a4 * (a8 * a16))

/-- 21st power `a^21 = a * a^4 * a^16`, inverse of `a |-> a^3` on `GF(32)`. -/
def gfPow21 (a : GF32) : GF32 :=
  let a4  := gfPow4 a
  let a16 := gfSq (gfSq a4)
  a * (a4 * a16)

-- Additive group axioms (characteristic 2)
theorem gf_add_comm (a b : GF32) : a + b = b + a :=
  Fin.ext (Nat.xor_comm a.val b.val)

theorem gf_add_assoc (a b c : GF32) : (a + b) + c = a + (b + c) :=
  Fin.ext (Nat.xor_assoc a.val b.val c.val)

theorem gf_zero_add (a : GF32) : 0 + a = a :=
  Fin.ext (Nat.zero_xor a.val)

theorem gf_add_zero (a : GF32) : a + 0 = a :=
  Fin.ext (Nat.xor_zero a.val)

theorem gf_add_self (a : GF32) : a + a = 0 :=
  Fin.ext (Nat.xor_self a.val)

theorem gf_add_eq_zero_iff (a b : GF32) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a + (a + b) = a + 0 := congrArg (a + ·) h
    rw [← gf_add_assoc, gf_add_self, gf_zero_add, gf_add_zero] at h1
    exact h1.symm
  · intro h
    rw [h, gf_add_self]

-- Linear and bilinear properties proved via fast 1024-case kernel `decide`
theorem xtime_add (a b : GF32) : xtime (a + b) = xtime a + xtime b := by
  revert a b; decide

theorem xtime_zero : xtime 0 = 0 := by decide

theorem gf_mul_comm (a b : GF32) : a * b = b * a := by
  revert a b; decide

theorem gf_one_mul (a : GF32) : 1 * a = a := by
  revert a; decide

theorem gf_mul_one (a : GF32) : a * 1 = a := by
  rw [gf_mul_comm, gf_one_mul]

theorem gf_zero_mul (a : GF32) : 0 * a = 0 := by
  revert a; decide

theorem gf_mul_zero (a : GF32) : a * 0 = 0 := by
  rw [gf_mul_comm, gf_zero_mul]

theorem gf_one_ne_zero : (1 : GF32) ≠ 0 := by decide

theorem gf_mul_inv (a : GF32) (ha : a ≠ 0) : a * gfInv a = 1 := by
  revert a ha; decide

private theorem ite_add_ite (p : Bool) (x y : GF32) :
    (if p then x + y else (0 : GF32)) =
    (if p then x else (0 : GF32)) + (if p then y else (0 : GF32)) := by
  cases p
  · exact (gf_add_zero 0).symm
  · rfl

/-- Right distributivity proved structurally from `xtime_add` (zero 32^3 checks). -/
theorem gf_right_distrib (a b c : GF32) : (a + b) * c = a * c + b * c := by
  change gfMul (a + b) c = gfMul a c + gfMul b c
  unfold gfMul
  simp only [xtime_add, ite_add_ite]
  generalize (if (c.val &&& 1 != 0) = true then a else (0 : GF32)) = u0
  generalize (if (c.val &&& 1 != 0) = true then b else (0 : GF32)) = v0
  generalize (if (c.val &&& 2 != 0) = true then xtime a else (0 : GF32)) = u1
  generalize (if (c.val &&& 2 != 0) = true then xtime b else (0 : GF32)) = v1
  generalize (if (c.val &&& 4 != 0) = true then xtime (xtime a) else (0 : GF32)) = u2
  generalize (if (c.val &&& 4 != 0) = true then xtime (xtime b) else (0 : GF32)) = v2
  generalize (if (c.val &&& 8 != 0) = true then xtime (xtime (xtime a)) else (0 : GF32)) = u3
  generalize (if (c.val &&& 8 != 0) = true then xtime (xtime (xtime b)) else (0 : GF32)) = v3
  generalize (if (c.val &&& 16 != 0) = true then xtime (xtime (xtime (xtime a))) else (0 : GF32)) = u4
  generalize (if (c.val &&& 16 != 0) = true then xtime (xtime (xtime (xtime b))) else (0 : GF32)) = v4
  have swap4 : ∀ p q r s : GF32, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [gf_add_assoc, ← gf_add_assoc q r s, gf_add_comm q r, gf_add_assoc r q s, ← gf_add_assoc]
  rw [swap4 u3 v3 u4 v4, swap4 u2 v2 (u3 + u4) (v3 + v4),
      swap4 u1 v1 (u2 + (u3 + u4)) (v2 + (v3 + v4)),
      swap4 u0 v0 (u1 + (u2 + (u3 + u4))) (v1 + (v2 + (v3 + v4)))]

theorem gf_left_distrib (a b c : GF32) : a * (b + c) = a * b + a * c := by
  rw [gf_mul_comm, gf_right_distrib, gf_mul_comm b a, gf_mul_comm c a]

private theorem xtime_mul_right (a b : GF32) : xtime (a * b) = a * xtime b := by
  revert a b; decide

private theorem mul_ite (a : GF32) (p : Bool) (x : GF32) :
    a * (if p then x else (0 : GF32)) = if p then a * x else (0 : GF32) := by
  cases p
  · exact gf_mul_zero a
  · rfl

/-- Associativity of multiplication proved structurally from `xtime_mul_right` (zero 32^3 checks). -/
theorem gf_mul_assoc (a b c : GF32) : (a * b) * c = a * (b * c) := by
  change gfMul (a * b) c = a * gfMul b c
  unfold gfMul
  simp only [gf_left_distrib, mul_ite, xtime_mul_right]

/-- Field zero-divisor-freeness. -/
theorem gf_mul_eq_zero (a b : GF32) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : gfInv a * (a * b) = gfInv a * 0 := congrArg (gfInv a * ·) h
    rw [← gf_mul_assoc, gf_mul_comm (gfInv a) a, gf_mul_inv a ha, gf_one_mul, gf_mul_zero] at h1
    exact h1

theorem gf_mul_ne_zero {a b : GF32} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases gf_mul_eq_zero a b h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

/-- Complete commutative field axiom bundle for `GF32`. -/
structure IsCommFieldGF32 : Prop where
  add_comm     : ∀ a b : GF32, a + b = b + a
  add_assoc    : ∀ a b c : GF32, (a + b) + c = a + (b + c)
  zero_add     : ∀ a : GF32, 0 + a = a
  add_inv      : ∀ a : GF32, ∃ b : GF32, a + b = 0
  mul_comm     : ∀ a b : GF32, a * b = b * a
  mul_assoc    : ∀ a b c : GF32, (a * b) * c = a * (b * c)
  one_mul      : ∀ a : GF32, 1 * a = a
  left_distrib : ∀ a b c : GF32, a * (b + c) = a * b + a * c
  one_ne_zero  : (1 : GF32) ≠ 0
  mul_inv      : ∀ a : GF32, a ≠ 0 → ∃ b : GF32, a * b = 1

theorem gf32_is_field : IsCommFieldGF32 where
  add_comm := gf_add_comm
  add_assoc := gf_add_assoc
  zero_add := gf_zero_add
  add_inv a := ⟨a, gf_add_self a⟩
  mul_comm := gf_mul_comm
  mul_assoc := gf_mul_assoc
  one_mul := gf_one_mul
  left_distrib := gf_left_distrib
  one_ne_zero := gf_one_ne_zero
  mul_inv a ha := ⟨gfInv a, gf_mul_inv a ha⟩

-- Characteristic-2 Frobenius and cube-root identities
theorem gf_sq_add (a b : GF32) : gfSq (a + b) = gfSq a + gfSq b := by
  unfold gfSq
  rw [gf_left_distrib, gf_right_distrib, gf_right_distrib]
  rw [gf_mul_comm b a]
  rw [gf_add_assoc (a * a) (a * b), ← gf_add_assoc (a * b) (a * b), gf_add_self, gf_zero_add]

theorem gf_pow4_add (a b : GF32) : gfPow4 (a + b) = gfPow4 a + gfPow4 b := by
  unfold gfPow4
  rw [gf_sq_add, gf_sq_add]

theorem gf_pow21_pow3 (a : GF32) : gfPow21 (gfPow3 a) = a := by
  revert a; decide

theorem gf_pow3_inj {a b : GF32} (h : gfPow3 a = gfPow3 b) : a = b := by
  have h1 := congrArg gfPow21 h
  rw [gf_pow21_pow3, gf_pow21_pow3] at h1
  exact h1

/-! ## Part 2: Determinants, the 3 x 32 Counterexample Matrix M, and Invertibility of All k x k Minors -/

/-- Determinant of a 2 x 2 matrix over GF(32) (in char 2, subtraction = addition). -/
def det2 (a b c d : GF32) : GF32 := a * d + b * c

/-- Determinant of a 3 x 3 matrix over GF(32) (in char 2, all 6 signs are `+`). -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : GF32) : GF32 :=
  a00 * (a11 * a22 + a12 * a21) +
  a01 * (a10 * a22 + a12 * a20) +
  a02 * (a10 * a21 + a11 * a20)

/-- The counterexample matrix M in GF(32)^{3 x 32}:
    Row 0: 1, Row 1: x, Row 2: x^4. -/
def M (i : Fin 3) (x : GF32) : GF32 :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => gfPow4 x

/-- Every 1 x 1 submatrix of the first 1 row of M is invertible. -/
theorem M_k1_invertible (x : GF32) : M 0 x ≠ 0 :=
  gf_one_ne_zero

/-- Every 2 x 2 submatrix of the first 2 rows of M is invertible. -/
theorem M_k2_invertible {x y : GF32} (hxy : x ≠ y) :
    det2 (M 0 x) (M 0 y) (M 1 x) (M 1 y) ≠ 0 := by
  simp only [det2, M, gf_one_mul]
  intro h
  have : y = x := (gf_add_eq_zero_iff y x).mp h
  exact hxy this.symm

/-- Key algebraic factorization of every 3 x 3 minor of M in characteristic 2:
    det [[1, 1, 1], [x, y, z], [x^4, y^4, z^4]] = (y + x) * (z + x) * ((z + x)^3 + (y + x)^3). -/
theorem det3_M_factor (x y z : GF32) :
    det3 (M 0 x) (M 0 y) (M 0 z)
         (M 1 x) (M 1 y) (M 1 z)
         (M 2 x) (M 2 y) (M 2 z) =
    (y + x) * ((z + x) * (gfPow3 (z + x) + gfPow3 (y + x))) := by
  have hpow4 : ∀ u : GF32, u * gfPow3 u = gfPow4 u := by
    intro u
    unfold gfPow4 gfPow3 gfSq
    rw [← gf_mul_assoc]
  rw [gf_left_distrib (z + x) (gfPow3 (z + x)) (gfPow3 (y + x))]
  rw [hpow4 (z + x)]
  rw [gf_left_distrib (y + x) (gfPow4 (z + x)) ((z + x) * gfPow3 (y + x))]
  rw [← gf_mul_assoc (y + x) (z + x) (gfPow3 (y + x)),
      gf_mul_comm (y + x) (z + x),
      gf_mul_assoc (z + x) (y + x) (gfPow3 (y + x)),
      hpow4 (y + x)]
  rw [gf_pow4_add z x, gf_pow4_add y x]
  simp only [det3, M, gf_one_mul, gf_left_distrib, gf_right_distrib]
  generalize y * gfPow4 z = a
  generalize y * gfPow4 x = b
  generalize x * gfPow4 z = c
  generalize x * gfPow4 x = d
  generalize z * gfPow4 y = e
  generalize z * gfPow4 x = f
  generalize x * gfPow4 y = g
  -- Cancel the two `d` terms on RHS
  have cancel_d : (a + c) + (b + d) + ((e + g) + (f + d)) =
                  ((a + c) + b) + ((e + g) + f) := by
    rw [← gf_add_assoc (a + c) b d, gf_add_assoc ((a + c) + b) d ((e + g) + (f + d))]
    rw [gf_add_comm d ((e + g) + (f + d)), gf_add_assoc (e + g) (f + d) d,
        gf_add_assoc f d d, gf_add_self, gf_add_zero]
  rw [cancel_d]
  -- Normalize both sides to a + (b + (c + (e + (f + g))))
  have lhs_norm : (a + e) + (c + f) + (g + b) = a + (b + (c + (e + (f + g)))) := by
    rw [gf_add_assoc (a + e) (c + f) (g + b)]
    rw [gf_add_assoc a e ((c + f) + (g + b))]
    rw [gf_add_comm g b, ← gf_add_assoc (c + f) b g, gf_add_comm (c + f) b]
    rw [gf_add_assoc b (c + f) g, gf_add_assoc c f g]
    rw [gf_add_comm e (b + (c + (f + g)))]
    rw [gf_add_assoc b (c + (f + g)) e, gf_add_assoc c (f + g) e, gf_add_comm (f + g) e]
  have rhs_norm : ((a + c) + b) + ((e + g) + f) = a + (b + (c + (e + (f + g)))) := by
    rw [gf_add_assoc a c b, gf_add_comm c b, gf_add_assoc a (b + c) ((e + g) + f),
        gf_add_assoc b c ((e + g) + f), gf_add_assoc e g f, gf_add_comm g f]
  rw [lhs_norm, rhs_norm]

/-- Every 3 x 3 submatrix of M (all 3 rows) is invertible. -/
theorem M_k3_invertible {x y z : GF32} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    det3 (M 0 x) (M 0 y) (M 0 z)
         (M 1 x) (M 1 y) (M 1 z)
         (M 2 x) (M 2 y) (M 2 z) ≠ 0 := by
  rw [det3_M_factor]
  have hu : y + x ≠ 0 := fun h => hxy ((gf_add_eq_zero_iff y x).mp h).symm
  have hv : z + x ≠ 0 := fun h => hxz ((gf_add_eq_zero_iff z x).mp h).symm
  have huv : gfPow3 (z + x) + gfPow3 (y + x) ≠ 0 := by
    intro h
    have hcube : gfPow3 (z + x) = gfPow3 (y + x) := (gf_add_eq_zero_iff _ _).mp h
    have hzx : z + x = y + x := gf_pow3_inj hcube
    have h1 : (z + x) + x = (y + x) + x := congrArg (· + x) hzx
    rw [gf_add_assoc, gf_add_self, gf_add_zero, gf_add_assoc, gf_add_self, gf_add_zero] at h1
    exact hyz h1.symm
  exact gf_mul_ne_zero hu (gf_mul_ne_zero hv huv)

/-- In particular, M has full rank 3 (witnessed by the invertible 3 x 3 submatrix on columns 0, 1, 2). -/
theorem M_rank_3 :
    det3 (M 0 ⟨0, by decide⟩) (M 0 ⟨1, by decide⟩) (M 0 ⟨2, by decide⟩)
         (M 1 ⟨0, by decide⟩) (M 1 ⟨1, by decide⟩) (M 1 ⟨2, by decide⟩)
         (M 2 ⟨0, by decide⟩) (M 2 ⟨1, by decide⟩) (M 2 ⟨2, by decide⟩) ≠ 0 :=
  M_k3_invertible (by decide) (by decide) (by decide)

/-! ## Part 3: Algebraic Refutation of MathOverflow #487821 (Scaled & Literal Forms) -/

/-- Evaluation of a polynomial of degree <= 2 with coefficients `(c 0, c 1, c 2)` at `t`. -/
def evalPoly2 (c : Fin 3 → GF32) (t : GF32) : GF32 :=
  c 0 + c 1 * t + c 2 * (t * t)

/-- A triple of degree <= 2 polynomials `(phi_0, phi_1, phi_2)` represented by their
    3 x 3 coefficient matrix `B` (row `i` = coefficients of `phi_i` in basis `1, T, T^2`)
    forms a basis of the degree <= 2 polynomial space iff `det3 B ≠ 0`. -/
def IsPoly2Basis (B : Fin 3 → Fin 3 → GF32) : Prop :=
  det3 (B 0 0) (B 0 1) (B 0 2)
       (B 1 0) (B 1 1) (B 1 2)
       (B 2 0) (B 2 1) (B 2 2) ≠ 0

/-- Classical 3 x 3 adjugate matrix in characteristic 2: `(adj B) * B = (det B) * I_3`. -/
def adj3 (B : Fin 3 → Fin 3 → GF32) : Fin 3 → Fin 3 → GF32
  | ⟨0, _⟩, ⟨0, _⟩ => B 1 1 * B 2 2 + B 1 2 * B 2 1
  | ⟨0, _⟩, ⟨1, _⟩ => B 0 1 * B 2 2 + B 0 2 * B 2 1
  | ⟨0, _⟩, ⟨2, _⟩ => B 0 1 * B 1 2 + B 0 2 * B 1 1
  | ⟨1, _⟩, ⟨0, _⟩ => B 1 0 * B 2 2 + B 1 2 * B 2 0
  | ⟨1, _⟩, ⟨1, _⟩ => B 0 0 * B 2 2 + B 0 2 * B 2 0
  | ⟨1, _⟩, ⟨2, _⟩ => B 0 0 * B 1 2 + B 0 2 * B 1 0
  | ⟨2, _⟩, ⟨0, _⟩ => B 1 0 * B 2 1 + B 1 1 * B 2 0
  | ⟨2, _⟩, ⟨1, _⟩ => B 0 0 * B 2 1 + B 0 1 * B 2 0
  | ⟨2, _⟩, ⟨2, _⟩ => B 0 0 * B 1 1 + B 0 1 * B 1 0

/-- Helper: applying a row `(a0, a1, a2)` to `(phi_0(t), phi_1(t), phi_2(t))`
    gives the corresponding linear combination of `1, t, t^2`. -/
private theorem lincomb_evalPoly2 (a0 a1 a2 : GF32) (B : Fin 3 → Fin 3 → GF32) (t : GF32) :
    a0 * evalPoly2 (B 0) t + a1 * evalPoly2 (B 1) t + a2 * evalPoly2 (B 2) t =
    (a0 * B 0 0 + a1 * B 1 0 + a2 * B 2 0) +
    (a0 * B 0 1 + a1 * B 1 1 + a2 * B 2 1) * t +
    (a0 * B 0 2 + a1 * B 1 2 + a2 * B 2 2) * (t * t) := by
  simp only [evalPoly2, gf_left_distrib, gf_right_distrib, gf_mul_assoc]
  generalize a0 * B 0 0 = x0; generalize a0 * (B 0 1 * t) = y0; generalize a0 * (B 0 2 * (t * t)) = z0
  generalize a1 * B 1 0 = x1; generalize a1 * (B 1 1 * t) = y1; generalize a1 * (B 1 2 * (t * t)) = z1
  generalize a2 * B 2 0 = x2; generalize a2 * (B 2 1 * t) = y2; generalize a2 * (B 2 2 * (t * t)) = z2
  have swap4 : ∀ p q r s : GF32, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [gf_add_assoc, ← gf_add_assoc q r s, gf_add_comm q r, gf_add_assoc r q s, ← gf_add_assoc]
  rw [swap4 (x0 + y0) z0 (x1 + y1) z1, swap4 x0 y0 x1 y1]
  rw [swap4 ((x0 + x1) + (y0 + y1)) (z0 + z1) (x2 + y2) z2,
      swap4 (x0 + x1) (y0 + y1) x2 y2]

-- Adjugate identities: (adj3 B) * B = (det3 B) * I_3
private theorem cancel_pair (u v w : GF32) : (u + v) + (v + w) = u + w := by
  rw [gf_add_assoc u v (v + w), ← gf_add_assoc v v w, gf_add_self, gf_zero_add]

private theorem adj_row0_col0 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 0 0 * B 0 0 + adj3 B 0 1 * B 1 0 + adj3 B 0 2 * B 2 0 =
    det3 (B 0 0) (B 0 1) (B 0 2) (B 1 0) (B 1 1) (B 1 2) (B 2 0) (B 2 1) (B 2 2) := by
  simp only [adj3, det3, gf_right_distrib, gf_left_distrib]
  have m1 : B 1 1 * B 2 2 * B 0 0 = B 0 0 * (B 1 1 * B 2 2) := by rw [gf_mul_comm]
  have m2 : B 1 2 * B 2 1 * B 0 0 = B 0 0 * (B 1 2 * B 2 1) := by rw [gf_mul_comm]
  have m3 : B 0 1 * B 2 2 * B 1 0 = B 0 1 * (B 1 0 * B 2 2) := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 2) (B 1 0)]
  have m4 : B 0 2 * B 2 1 * B 1 0 = B 0 2 * (B 1 0 * B 2 1) := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 1) (B 1 0)]
  have m5 : B 0 1 * B 1 2 * B 2 0 = B 0 1 * (B 1 2 * B 2 0) := by rw [gf_mul_assoc]
  have m6 : B 0 2 * B 1 1 * B 2 0 = B 0 2 * (B 1 1 * B 2 0) := by rw [gf_mul_assoc]
  rw [m1, m2, m3, m4, m5, m6]
  generalize B 0 0 * (B 1 1 * B 2 2) = a1; generalize B 0 0 * (B 1 2 * B 2 1) = a2
  generalize B 0 1 * (B 1 0 * B 2 2) = b1; generalize B 0 2 * (B 1 0 * B 2 1) = c1
  generalize B 0 1 * (B 1 2 * B 2 0) = b2; generalize B 0 2 * (B 1 1 * B 2 0) = c2
  have swap4 : ∀ p q r s : GF32, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [gf_add_assoc, ← gf_add_assoc q r s, gf_add_comm q r, gf_add_assoc r q s, ← gf_add_assoc]
  rw [gf_add_assoc (a1 + a2) (b1 + c1) (b2 + c2), swap4 b1 c1 b2 c2, ← gf_add_assoc]

private theorem adj_row0_col1 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 0 0 * B 0 1 + adj3 B 0 1 * B 1 1 + adj3 B 0 2 * B 2 1 = 0 := by
  simp only [adj3, gf_right_distrib]
  have e1 : B 1 1 * B 2 2 * B 0 1 = B 0 1 * B 2 2 * B 1 1 := by
    rw [gf_mul_comm (B 1 1 * B 2 2) (B 0 1), ← gf_mul_assoc,
        gf_mul_assoc (B 0 1) (B 1 1) (B 2 2), gf_mul_comm (B 1 1) (B 2 2), ← gf_mul_assoc]
  have e2 : B 1 2 * B 2 1 * B 0 1 = B 0 1 * B 1 2 * B 2 1 := by
    rw [gf_mul_comm (B 1 2 * B 2 1) (B 0 1), ← gf_mul_assoc]
  have e3 : B 0 2 * B 2 1 * B 1 1 = B 0 2 * B 1 1 * B 2 1 := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 1) (B 1 1), ← gf_mul_assoc]
  rw [e1, e2, e3]
  generalize B 0 1 * B 2 2 * B 1 1 = u
  generalize B 0 1 * B 1 2 * B 2 1 = v
  generalize B 0 2 * B 1 1 * B 2 1 = w
  rw [gf_add_comm u v, cancel_pair v u w, gf_add_self]

private theorem adj_row0_col2 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 0 0 * B 0 2 + adj3 B 0 1 * B 1 2 + adj3 B 0 2 * B 2 2 = 0 := by
  simp only [adj3, gf_right_distrib]
  have e1 : B 1 1 * B 2 2 * B 0 2 = B 0 2 * B 1 1 * B 2 2 := by
    rw [gf_mul_comm (B 1 1 * B 2 2) (B 0 2), ← gf_mul_assoc]
  have e2 : B 1 2 * B 2 1 * B 0 2 = B 0 2 * B 2 1 * B 1 2 := by
    rw [gf_mul_comm (B 1 2 * B 2 1) (B 0 2), ← gf_mul_assoc,
        gf_mul_assoc (B 0 2) (B 1 2) (B 2 1), gf_mul_comm (B 1 2) (B 2 1), ← gf_mul_assoc]
  have e3 : B 0 1 * B 2 2 * B 1 2 = B 0 1 * B 1 2 * B 2 2 := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 2) (B 1 2), ← gf_mul_assoc]
  rw [e1, e2, e3]
  generalize B 0 2 * B 1 1 * B 2 2 = u
  generalize B 0 2 * B 2 1 * B 1 2 = v
  generalize B 0 1 * B 1 2 * B 2 2 = w
  rw [gf_add_comm w v, cancel_pair u v w, gf_add_comm u w, gf_add_self]

private theorem adj_row1_col0 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 1 0 * B 0 0 + adj3 B 1 1 * B 1 0 + adj3 B 1 2 * B 2 0 = 0 := by
  simp only [adj3, gf_right_distrib]
  have e1 : B 1 0 * B 2 2 * B 0 0 = B 0 0 * B 2 2 * B 1 0 := by
    rw [gf_mul_comm (B 1 0 * B 2 2) (B 0 0), ← gf_mul_assoc,
        gf_mul_assoc (B 0 0) (B 1 0) (B 2 2), gf_mul_comm (B 1 0) (B 2 2), ← gf_mul_assoc]
  have e2 : B 1 2 * B 2 0 * B 0 0 = B 0 0 * B 1 2 * B 2 0 := by
    rw [gf_mul_comm (B 1 2 * B 2 0) (B 0 0), ← gf_mul_assoc]
  have e3 : B 0 2 * B 2 0 * B 1 0 = B 0 2 * B 1 0 * B 2 0 := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 0) (B 1 0), ← gf_mul_assoc]
  rw [e1, e2, e3]
  generalize B 0 0 * B 2 2 * B 1 0 = u
  generalize B 0 0 * B 1 2 * B 2 0 = v
  generalize B 0 2 * B 1 0 * B 2 0 = w
  rw [gf_add_comm u v, cancel_pair v u w, gf_add_self]

private theorem adj_row1_col1 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 1 0 * B 0 1 + adj3 B 1 1 * B 1 1 + adj3 B 1 2 * B 2 1 =
    det3 (B 0 0) (B 0 1) (B 0 2) (B 1 0) (B 1 1) (B 1 2) (B 2 0) (B 2 1) (B 2 2) := by
  simp only [adj3, det3, gf_right_distrib, gf_left_distrib]
  have m1 : B 1 0 * B 2 2 * B 0 1 = B 0 1 * (B 1 0 * B 2 2) := by rw [gf_mul_comm]
  have m2 : B 1 2 * B 2 0 * B 0 1 = B 0 1 * (B 1 2 * B 2 0) := by rw [gf_mul_comm]
  have m3 : B 0 0 * B 2 2 * B 1 1 = B 0 0 * (B 1 1 * B 2 2) := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 2) (B 1 1)]
  have m4 : B 0 2 * B 2 0 * B 1 1 = B 0 2 * (B 1 1 * B 2 0) := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 0) (B 1 1)]
  have m5 : B 0 0 * B 1 2 * B 2 1 = B 0 0 * (B 1 2 * B 2 1) := by rw [gf_mul_assoc]
  have m6 : B 0 2 * B 1 0 * B 2 1 = B 0 2 * (B 1 0 * B 2 1) := by rw [gf_mul_assoc]
  rw [m1, m2, m3, m4, m5, m6]
  generalize B 0 0 * (B 1 1 * B 2 2) = a1; generalize B 0 0 * (B 1 2 * B 2 1) = a2
  generalize B 0 1 * (B 1 0 * B 2 2) = b1; generalize B 0 1 * (B 1 2 * B 2 0) = b2
  generalize B 0 2 * (B 1 0 * B 2 1) = c1; generalize B 0 2 * (B 1 1 * B 2 0) = c2
  have swap4 : ∀ p q r s : GF32, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [gf_add_assoc, ← gf_add_assoc q r s, gf_add_comm q r, gf_add_assoc r q s, ← gf_add_assoc]
  rw [gf_add_assoc (b1 + b2) (a1 + c2) (a2 + c1),
      swap4 a1 c2 a2 c1, gf_add_comm c2 c1,
      ← gf_add_assoc (b1 + b2) (a1 + a2) (c1 + c2),
      gf_add_comm (b1 + b2) (a1 + a2)]

private theorem adj_row1_col2 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 1 0 * B 0 2 + adj3 B 1 1 * B 1 2 + adj3 B 1 2 * B 2 2 = 0 := by
  simp only [adj3, gf_right_distrib]
  have e1 : B 1 0 * B 2 2 * B 0 2 = B 0 2 * B 1 0 * B 2 2 := by
    rw [gf_mul_comm (B 1 0 * B 2 2) (B 0 2), ← gf_mul_assoc]
  have e2 : B 1 2 * B 2 0 * B 0 2 = B 0 2 * B 2 0 * B 1 2 := by
    rw [gf_mul_comm (B 1 2 * B 2 0) (B 0 2), ← gf_mul_assoc,
        gf_mul_assoc (B 0 2) (B 1 2) (B 2 0), gf_mul_comm (B 1 2) (B 2 0), ← gf_mul_assoc]
  have e3 : B 0 0 * B 2 2 * B 1 2 = B 0 0 * B 1 2 * B 2 2 := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 2) (B 1 2), ← gf_mul_assoc]
  rw [e1, e2, e3]
  generalize B 0 2 * B 1 0 * B 2 2 = u
  generalize B 0 2 * B 2 0 * B 1 2 = v
  generalize B 0 0 * B 1 2 * B 2 2 = w
  rw [gf_add_comm w v, cancel_pair u v w, gf_add_comm u w, gf_add_self]

private theorem adj_row2_col0 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 2 0 * B 0 0 + adj3 B 2 1 * B 1 0 + adj3 B 2 2 * B 2 0 = 0 := by
  simp only [adj3, gf_right_distrib]
  have e1 : B 1 0 * B 2 1 * B 0 0 = B 0 0 * B 2 1 * B 1 0 := by
    rw [gf_mul_comm (B 1 0 * B 2 1) (B 0 0), ← gf_mul_assoc,
        gf_mul_assoc (B 0 0) (B 1 0) (B 2 1), gf_mul_comm (B 1 0) (B 2 1), ← gf_mul_assoc]
  have e2 : B 1 1 * B 2 0 * B 0 0 = B 0 0 * B 1 1 * B 2 0 := by
    rw [gf_mul_comm (B 1 1 * B 2 0) (B 0 0), ← gf_mul_assoc]
  have e3 : B 0 1 * B 2 0 * B 1 0 = B 0 1 * B 1 0 * B 2 0 := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 0) (B 1 0), ← gf_mul_assoc]
  rw [e1, e2, e3]
  generalize B 0 0 * B 2 1 * B 1 0 = u
  generalize B 0 0 * B 1 1 * B 2 0 = v
  generalize B 0 1 * B 1 0 * B 2 0 = w
  rw [gf_add_comm u v, cancel_pair v u w, gf_add_self]

private theorem adj_row2_col1 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 2 0 * B 0 1 + adj3 B 2 1 * B 1 1 + adj3 B 2 2 * B 2 1 = 0 := by
  simp only [adj3, gf_right_distrib]
  have e1 : B 1 0 * B 2 1 * B 0 1 = B 0 1 * B 1 0 * B 2 1 := by
    rw [gf_mul_comm (B 1 0 * B 2 1) (B 0 1), ← gf_mul_assoc]
  have e2 : B 1 1 * B 2 0 * B 0 1 = B 0 1 * B 2 0 * B 1 1 := by
    rw [gf_mul_comm (B 1 1 * B 2 0) (B 0 1), ← gf_mul_assoc,
        gf_mul_assoc (B 0 1) (B 1 1) (B 2 0), gf_mul_comm (B 1 1) (B 2 0), ← gf_mul_assoc]
  have e3 : B 0 0 * B 2 1 * B 1 1 = B 0 0 * B 1 1 * B 2 1 := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 1) (B 1 1), ← gf_mul_assoc]
  rw [e1, e2, e3]
  generalize B 0 1 * B 1 0 * B 2 1 = u
  generalize B 0 1 * B 2 0 * B 1 1 = v
  generalize B 0 0 * B 1 1 * B 2 1 = w
  rw [gf_add_comm w v, cancel_pair u v w, gf_add_comm u w, gf_add_self]

private theorem adj_row2_col2 (B : Fin 3 → Fin 3 → GF32) :
    adj3 B 2 0 * B 0 2 + adj3 B 2 1 * B 1 2 + adj3 B 2 2 * B 2 2 =
    det3 (B 0 0) (B 0 1) (B 0 2) (B 1 0) (B 1 1) (B 1 2) (B 2 0) (B 2 1) (B 2 2) := by
  simp only [adj3, det3, gf_right_distrib, gf_left_distrib]
  have m1 : B 1 0 * B 2 1 * B 0 2 = B 0 2 * (B 1 0 * B 2 1) := by rw [gf_mul_comm]
  have m2 : B 1 1 * B 2 0 * B 0 2 = B 0 2 * (B 1 1 * B 2 0) := by rw [gf_mul_comm]
  have m3 : B 0 0 * B 2 1 * B 1 2 = B 0 0 * (B 1 2 * B 2 1) := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 1) (B 1 2)]
  have m4 : B 0 1 * B 2 0 * B 1 2 = B 0 1 * (B 1 2 * B 2 0) := by
    rw [gf_mul_assoc, gf_mul_comm (B 2 0) (B 1 2)]
  have m5 : B 0 0 * B 1 1 * B 2 2 = B 0 0 * (B 1 1 * B 2 2) := by rw [gf_mul_assoc]
  have m6 : B 0 1 * B 1 0 * B 2 2 = B 0 1 * (B 1 0 * B 2 2) := by rw [gf_mul_assoc]
  rw [m1, m2, m3, m4, m5, m6]
  generalize B 0 0 * (B 1 1 * B 2 2) = a1; generalize B 0 0 * (B 1 2 * B 2 1) = a2
  generalize B 0 1 * (B 1 0 * B 2 2) = b1; generalize B 0 1 * (B 1 2 * B 2 0) = b2
  generalize B 0 2 * (B 1 0 * B 2 1) = c1; generalize B 0 2 * (B 1 1 * B 2 0) = c2
  have swap4 : ∀ p q r s : GF32, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [gf_add_assoc, ← gf_add_assoc q r s, gf_add_comm q r, gf_add_assoc r q s, ← gf_add_assoc]
  rw [gf_add_assoc (c1 + c2) (a2 + b2) (a1 + b1),
      swap4 a2 b2 a1 b1, gf_add_comm a2 a1, gf_add_comm b2 b1,
      gf_add_comm (c1 + c2) ((a1 + a2) + (b1 + b2))]

/-- Concrete 6-point linear independence of `{1, x, x^2, x^4, x^5, x^8}` over `GF(32)`:
    if `c0 + c1*x + c2*x^2 + c4*x^4 + c5*x^5 + c8*x^8 = 0` at `x in {0, 1, 2, 4, 8, 16}`,
    then `c0 = c1 = c2 = c4 = c5 = c8 = 0`.
    Proved using the explicit 6 x 6 inverse matrix `V^{-1}` verified by `decide`. -/
def eval6 (c0 c1 c2 c4 c5 c8 x : GF32) : GF32 :=
  c0 + c1 * x + c2 * gfSq x + c4 * gfPow4 x + c5 * gfPow5 x + c8 * gfPow8 x

private theorem lin_comb_6 (w0 w1 w2 w3 w4 w5 c0 c1 c2 c4 c5 c8 : GF32) :
    w0 * eval6 c0 c1 c2 c4 c5 c8 ⟨0, by decide⟩ +
    w1 * eval6 c0 c1 c2 c4 c5 c8 ⟨1, by decide⟩ +
    w2 * eval6 c0 c1 c2 c4 c5 c8 ⟨2, by decide⟩ +
    w3 * eval6 c0 c1 c2 c4 c5 c8 ⟨4, by decide⟩ +
    w4 * eval6 c0 c1 c2 c4 c5 c8 ⟨8, by decide⟩ +
    w5 * eval6 c0 c1 c2 c4 c5 c8 ⟨16, by decide⟩ =
    c0 * (w0 * 1 + w1 * 1 + w2 * 1 + w3 * 1 + w4 * 1 + w5 * 1) +
    c1 * (w0 * ⟨0, by decide⟩ + w1 * ⟨1, by decide⟩ + w2 * ⟨2, by decide⟩ +
          w3 * ⟨4, by decide⟩ + w4 * ⟨8, by decide⟩ + w5 * ⟨16, by decide⟩) +
    c2 * (w0 * gfSq ⟨0, by decide⟩ + w1 * gfSq ⟨1, by decide⟩ + w2 * gfSq ⟨2, by decide⟩ +
          w3 * gfSq ⟨4, by decide⟩ + w4 * gfSq ⟨8, by decide⟩ + w5 * gfSq ⟨16, by decide⟩) +
    c4 * (w0 * gfPow4 ⟨0, by decide⟩ + w1 * gfPow4 ⟨1, by decide⟩ + w2 * gfPow4 ⟨2, by decide⟩ +
          w3 * gfPow4 ⟨4, by decide⟩ + w4 * gfPow4 ⟨8, by decide⟩ + w5 * gfPow4 ⟨16, by decide⟩) +
    c5 * (w0 * gfPow5 ⟨0, by decide⟩ + w1 * gfPow5 ⟨1, by decide⟩ + w2 * gfPow5 ⟨2, by decide⟩ +
          w3 * gfPow5 ⟨4, by decide⟩ + w4 * gfPow5 ⟨8, by decide⟩ + w5 * gfPow5 ⟨16, by decide⟩) +
    c8 * (w0 * gfPow8 ⟨0, by decide⟩ + w1 * gfPow8 ⟨1, by decide⟩ + w2 * gfPow8 ⟨2, by decide⟩ +
          w3 * gfPow8 ⟨4, by decide⟩ + w4 * gfPow8 ⟨8, by decide⟩ + w5 * gfPow8 ⟨16, by decide⟩) := by
  have swap4 : ∀ p q r s : GF32, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [gf_add_assoc, ← gf_add_assoc q r s, gf_add_comm q r, gf_add_assoc r q s, ← gf_add_assoc]
  have add6 : ∀ a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : GF32,
      (a0 + a1 + a2 + a3 + a4 + a5) + (b0 + b1 + b2 + b3 + b4 + b5) =
      (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) := by
    intro a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
    rw [swap4 (a0 + a1 + a2 + a3 + a4) a5 (b0 + b1 + b2 + b3 + b4) b5,
        swap4 (a0 + a1 + a2 + a3) a4 (b0 + b1 + b2 + b3) b4,
        swap4 (a0 + a1 + a2) a3 (b0 + b1 + b2) b3,
        swap4 (a0 + a1) a2 (b0 + b1) b2,
        swap4 a0 a1 b0 b1]
  have dist1 : ∀ w x : GF32,
      w * eval6 c0 c1 c2 c4 c5 c8 x =
      c0 * (w * 1) + c1 * (w * x) + c2 * (w * gfSq x) +
      c4 * (w * gfPow4 x) + c5 * (w * gfPow5 x) + c8 * (w * gfPow8 x) := by
    intro w x
    simp only [eval6, gf_left_distrib, gf_mul_one]
    have hmul : ∀ c p : GF32, w * (c * p) = c * (w * p) := by
      intro c p; rw [← gf_mul_assoc, gf_mul_comm w c, gf_mul_assoc]
    rw [gf_mul_comm w c0, hmul c1 x, hmul c2 (gfSq x),
        hmul c4 (gfPow4 x), hmul c5 (gfPow5 x), hmul c8 (gfPow8 x)]
  rw [dist1 w0, dist1 w1, dist1 w2, dist1 w3, dist1 w4, dist1 w5]
  rw [add6 (c0 * (w0 * 1)) _ _ _ _ _ (c0 * (w1 * 1))]
  rw [add6 (c0 * (w0 * 1) + c0 * (w1 * 1)) _ _ _ _ _ (c0 * (w2 * 1))]
  rw [add6 (c0 * (w0 * 1) + c0 * (w1 * 1) + c0 * (w2 * 1)) _ _ _ _ _ (c0 * (w3 * 1))]
  rw [add6 (c0 * (w0 * 1) + c0 * (w1 * 1) + c0 * (w2 * 1) + c0 * (w3 * 1)) _ _ _ _ _ (c0 * (w4 * 1))]
  rw [add6 (c0 * (w0 * 1) + c0 * (w1 * 1) + c0 * (w2 * 1) + c0 * (w3 * 1) + c0 * (w4 * 1)) _ _ _ _ _ (c0 * (w5 * 1))]
  rw [← gf_left_distrib c0, ← gf_left_distrib c0, ← gf_left_distrib c0,
      ← gf_left_distrib c0, ← gf_left_distrib c0]
  rw [← gf_left_distrib c1, ← gf_left_distrib c1, ← gf_left_distrib c1,
      ← gf_left_distrib c1, ← gf_left_distrib c1]
  rw [← gf_left_distrib c2, ← gf_left_distrib c2, ← gf_left_distrib c2,
      ← gf_left_distrib c2, ← gf_left_distrib c2]
  rw [← gf_left_distrib c4, ← gf_left_distrib c4, ← gf_left_distrib c4,
      ← gf_left_distrib c4, ← gf_left_distrib c4]
  rw [← gf_left_distrib c5, ← gf_left_distrib c5, ← gf_left_distrib c5,
      ← gf_left_distrib c5, ← gf_left_distrib c5]
  rw [← gf_left_distrib c8, ← gf_left_distrib c8, ← gf_left_distrib c8,
      ← gf_left_distrib c8, ← gf_left_distrib c8]

theorem eval6_zero_imp_coeffs_zero {c0 c1 c2 c4 c5 c8 : GF32}
    (h : ∀ x : GF32, eval6 c0 c1 c2 c4 c5 c8 x = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c8 = 0 := by
  have extract : ∀ w0 w1 w2 w3 w4 w5 : GF32,
      c0 * (w0 * 1 + w1 * 1 + w2 * 1 + w3 * 1 + w4 * 1 + w5 * 1) +
      c1 * (w0 * ⟨0, by decide⟩ + w1 * ⟨1, by decide⟩ + w2 * ⟨2, by decide⟩ +
            w3 * ⟨4, by decide⟩ + w4 * ⟨8, by decide⟩ + w5 * ⟨16, by decide⟩) +
      c2 * (w0 * gfSq ⟨0, by decide⟩ + w1 * gfSq ⟨1, by decide⟩ + w2 * gfSq ⟨2, by decide⟩ +
            w3 * gfSq ⟨4, by decide⟩ + w4 * gfSq ⟨8, by decide⟩ + w5 * gfSq ⟨16, by decide⟩) +
      c4 * (w0 * gfPow4 ⟨0, by decide⟩ + w1 * gfPow4 ⟨1, by decide⟩ + w2 * gfPow4 ⟨2, by decide⟩ +
            w3 * gfPow4 ⟨4, by decide⟩ + w4 * gfPow4 ⟨8, by decide⟩ + w5 * gfPow4 ⟨16, by decide⟩) +
      c5 * (w0 * gfPow5 ⟨0, by decide⟩ + w1 * gfPow5 ⟨1, by decide⟩ + w2 * gfPow5 ⟨2, by decide⟩ +
            w3 * gfPow5 ⟨4, by decide⟩ + w4 * gfPow5 ⟨8, by decide⟩ + w5 * gfPow5 ⟨16, by decide⟩) +
      c8 * (w0 * gfPow8 ⟨0, by decide⟩ + w1 * gfPow8 ⟨1, by decide⟩ + w2 * gfPow8 ⟨2, by decide⟩ +
            w3 * gfPow8 ⟨4, by decide⟩ + w4 * gfPow8 ⟨8, by decide⟩ + w5 * gfPow8 ⟨16, by decide⟩) = 0 := by
    intro w0 w1 w2 w3 w4 w5
    rw [← lin_comb_6, h, h, h, h, h, h]
    simp only [gf_mul_zero, gf_add_zero]
  have hc0 : c0 = 0 := by
    have := extract ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    have r0 : (⟨1, by decide⟩ : GF32) * 1 + ⟨0, by decide⟩ * 1 + ⟨0, by decide⟩ * 1 + ⟨0, by decide⟩ * 1 + ⟨0, by decide⟩ * 1 + ⟨0, by decide⟩ * 1 = 1 := by decide
    have r1 : (⟨1, by decide⟩ : GF32) * ⟨0, by decide⟩ + ⟨0, by decide⟩ * ⟨1, by decide⟩ + ⟨0, by decide⟩ * ⟨2, by decide⟩ + ⟨0, by decide⟩ * ⟨4, by decide⟩ + ⟨0, by decide⟩ * ⟨8, by decide⟩ + ⟨0, by decide⟩ * ⟨16, by decide⟩ = 0 := by decide
    have r2 : (⟨1, by decide⟩ : GF32) * gfSq ⟨0, by decide⟩ + ⟨0, by decide⟩ * gfSq ⟨1, by decide⟩ + ⟨0, by decide⟩ * gfSq ⟨2, by decide⟩ + ⟨0, by decide⟩ * gfSq ⟨4, by decide⟩ + ⟨0, by decide⟩ * gfSq ⟨8, by decide⟩ + ⟨0, by decide⟩ * gfSq ⟨16, by decide⟩ = 0 := by decide
    have r4 : (⟨1, by decide⟩ : GF32) * gfPow4 ⟨0, by decide⟩ + ⟨0, by decide⟩ * gfPow4 ⟨1, by decide⟩ + ⟨0, by decide⟩ * gfPow4 ⟨2, by decide⟩ + ⟨0, by decide⟩ * gfPow4 ⟨4, by decide⟩ + ⟨0, by decide⟩ * gfPow4 ⟨8, by decide⟩ + ⟨0, by decide⟩ * gfPow4 ⟨16, by decide⟩ = 0 := by decide
    have r5 : (⟨1, by decide⟩ : GF32) * gfPow5 ⟨0, by decide⟩ + ⟨0, by decide⟩ * gfPow5 ⟨1, by decide⟩ + ⟨0, by decide⟩ * gfPow5 ⟨2, by decide⟩ + ⟨0, by decide⟩ * gfPow5 ⟨4, by decide⟩ + ⟨0, by decide⟩ * gfPow5 ⟨8, by decide⟩ + ⟨0, by decide⟩ * gfPow5 ⟨16, by decide⟩ = 0 := by decide
    have r8 : (⟨1, by decide⟩ : GF32) * gfPow8 ⟨0, by decide⟩ + ⟨0, by decide⟩ * gfPow8 ⟨1, by decide⟩ + ⟨0, by decide⟩ * gfPow8 ⟨2, by decide⟩ + ⟨0, by decide⟩ * gfPow8 ⟨4, by decide⟩ + ⟨0, by decide⟩ * gfPow8 ⟨8, by decide⟩ + ⟨0, by decide⟩ * gfPow8 ⟨16, by decide⟩ = 0 := by decide
    rw [r0, r1, r2, r4, r5, r8] at this
    simpa [gf_mul_one, gf_mul_zero, gf_add_zero, gf_zero_add] using this
  have hc1 : c1 = 0 := by
    have := extract ⟨27, by decide⟩ ⟨9, by decide⟩ ⟨20, by decide⟩ ⟨24, by decide⟩ ⟨15, by decide⟩ ⟨17, by decide⟩
    have r0 : (⟨27, by decide⟩ : GF32) * 1 + ⟨9, by decide⟩ * 1 + ⟨20, by decide⟩ * 1 + ⟨24, by decide⟩ * 1 + ⟨15, by decide⟩ * 1 + ⟨17, by decide⟩ * 1 = 0 := by decide
    have r1 : (⟨27, by decide⟩ : GF32) * ⟨0, by decide⟩ + ⟨9, by decide⟩ * ⟨1, by decide⟩ + ⟨20, by decide⟩ * ⟨2, by decide⟩ + ⟨24, by decide⟩ * ⟨4, by decide⟩ + ⟨15, by decide⟩ * ⟨8, by decide⟩ + ⟨17, by decide⟩ * ⟨16, by decide⟩ = 1 := by decide
    have r2 : (⟨27, by decide⟩ : GF32) * gfSq ⟨0, by decide⟩ + ⟨9, by decide⟩ * gfSq ⟨1, by decide⟩ + ⟨20, by decide⟩ * gfSq ⟨2, by decide⟩ + ⟨24, by decide⟩ * gfSq ⟨4, by decide⟩ + ⟨15, by decide⟩ * gfSq ⟨8, by decide⟩ + ⟨17, by decide⟩ * gfSq ⟨16, by decide⟩ = 0 := by decide
    have r4 : (⟨27, by decide⟩ : GF32) * gfPow4 ⟨0, by decide⟩ + ⟨9, by decide⟩ * gfPow4 ⟨1, by decide⟩ + ⟨20, by decide⟩ * gfPow4 ⟨2, by decide⟩ + ⟨24, by decide⟩ * gfPow4 ⟨4, by decide⟩ + ⟨15, by decide⟩ * gfPow4 ⟨8, by decide⟩ + ⟨17, by decide⟩ * gfPow4 ⟨16, by decide⟩ = 0 := by decide
    have r5 : (⟨27, by decide⟩ : GF32) * gfPow5 ⟨0, by decide⟩ + ⟨9, by decide⟩ * gfPow5 ⟨1, by decide⟩ + ⟨20, by decide⟩ * gfPow5 ⟨2, by decide⟩ + ⟨24, by decide⟩ * gfPow5 ⟨4, by decide⟩ + ⟨15, by decide⟩ * gfPow5 ⟨8, by decide⟩ + ⟨17, by decide⟩ * gfPow5 ⟨16, by decide⟩ = 0 := by decide
    have r8 : (⟨27, by decide⟩ : GF32) * gfPow8 ⟨0, by decide⟩ + ⟨9, by decide⟩ * gfPow8 ⟨1, by decide⟩ + ⟨20, by decide⟩ * gfPow8 ⟨2, by decide⟩ + ⟨24, by decide⟩ * gfPow8 ⟨4, by decide⟩ + ⟨15, by decide⟩ * gfPow8 ⟨8, by decide⟩ + ⟨17, by decide⟩ * gfPow8 ⟨16, by decide⟩ = 0 := by decide
    rw [r0, r1, r2, r4, r5, r8] at this
    simpa [gf_mul_one, gf_mul_zero, gf_add_zero, gf_zero_add] using this
  have hc2 : c2 = 0 := by
    have := extract ⟨23, by decide⟩ ⟨25, by decide⟩ ⟨25, by decide⟩ ⟨24, by decide⟩ ⟨27, by decide⟩ ⟨20, by decide⟩
    have r0 : (⟨23, by decide⟩ : GF32) * 1 + ⟨25, by decide⟩ * 1 + ⟨25, by decide⟩ * 1 + ⟨24, by decide⟩ * 1 + ⟨27, by decide⟩ * 1 + ⟨20, by decide⟩ * 1 = 0 := by decide
    have r1 : (⟨23, by decide⟩ : GF32) * ⟨0, by decide⟩ + ⟨25, by decide⟩ * ⟨1, by decide⟩ + ⟨25, by decide⟩ * ⟨2, by decide⟩ + ⟨24, by decide⟩ * ⟨4, by decide⟩ + ⟨27, by decide⟩ * ⟨8, by decide⟩ + ⟨20, by decide⟩ * ⟨16, by decide⟩ = 0 := by decide
    have r2 : (⟨23, by decide⟩ : GF32) * gfSq ⟨0, by decide⟩ + ⟨25, by decide⟩ * gfSq ⟨1, by decide⟩ + ⟨25, by decide⟩ * gfSq ⟨2, by decide⟩ + ⟨24, by decide⟩ * gfSq ⟨4, by decide⟩ + ⟨27, by decide⟩ * gfSq ⟨8, by decide⟩ + ⟨20, by decide⟩ * gfSq ⟨16, by decide⟩ = 1 := by decide
    have r4 : (⟨23, by decide⟩ : GF32) * gfPow4 ⟨0, by decide⟩ + ⟨25, by decide⟩ * gfPow4 ⟨1, by decide⟩ + ⟨25, by decide⟩ * gfPow4 ⟨2, by decide⟩ + ⟨24, by decide⟩ * gfPow4 ⟨4, by decide⟩ + ⟨27, by decide⟩ * gfPow4 ⟨8, by decide⟩ + ⟨20, by decide⟩ * gfPow4 ⟨16, by decide⟩ = 0 := by decide
    have r5 : (⟨23, by decide⟩ : GF32) * gfPow5 ⟨0, by decide⟩ + ⟨25, by decide⟩ * gfPow5 ⟨1, by decide⟩ + ⟨25, by decide⟩ * gfPow5 ⟨2, by decide⟩ + ⟨24, by decide⟩ * gfPow5 ⟨4, by decide⟩ + ⟨27, by decide⟩ * gfPow5 ⟨8, by decide⟩ + ⟨20, by decide⟩ * gfPow5 ⟨16, by decide⟩ = 0 := by decide
    have r8 : (⟨23, by decide⟩ : GF32) * gfPow8 ⟨0, by decide⟩ + ⟨25, by decide⟩ * gfPow8 ⟨1, by decide⟩ + ⟨25, by decide⟩ * gfPow8 ⟨2, by decide⟩ + ⟨24, by decide⟩ * gfPow8 ⟨4, by decide⟩ + ⟨27, by decide⟩ * gfPow8 ⟨8, by decide⟩ + ⟨20, by decide⟩ * gfPow8 ⟨16, by decide⟩ = 0 := by decide
    rw [r0, r1, r2, r4, r5, r8] at this
    simpa [gf_mul_one, gf_mul_zero, gf_add_zero, gf_zero_add] using this
  have hc4 : c4 = 0 := by
    have := extract ⟨8, by decide⟩ ⟨5, by decide⟩ ⟨15, by decide⟩ ⟨12, by decide⟩ ⟨2, by decide⟩ ⟨12, by decide⟩
    have r0 : (⟨8, by decide⟩ : GF32) * 1 + ⟨5, by decide⟩ * 1 + ⟨15, by decide⟩ * 1 + ⟨12, by decide⟩ * 1 + ⟨2, by decide⟩ * 1 + ⟨12, by decide⟩ * 1 = 0 := by decide
    have r1 : (⟨8, by decide⟩ : GF32) * ⟨0, by decide⟩ + ⟨5, by decide⟩ * ⟨1, by decide⟩ + ⟨15, by decide⟩ * ⟨2, by decide⟩ + ⟨12, by decide⟩ * ⟨4, by decide⟩ + ⟨2, by decide⟩ * ⟨8, by decide⟩ + ⟨12, by decide⟩ * ⟨16, by decide⟩ = 0 := by decide
    have r2 : (⟨8, by decide⟩ : GF32) * gfSq ⟨0, by decide⟩ + ⟨5, by decide⟩ * gfSq ⟨1, by decide⟩ + ⟨15, by decide⟩ * gfSq ⟨2, by decide⟩ + ⟨12, by decide⟩ * gfSq ⟨4, by decide⟩ + ⟨2, by decide⟩ * gfSq ⟨8, by decide⟩ + ⟨12, by decide⟩ * gfSq ⟨16, by decide⟩ = 0 := by decide
    have r4 : (⟨8, by decide⟩ : GF32) * gfPow4 ⟨0, by decide⟩ + ⟨5, by decide⟩ * gfPow4 ⟨1, by decide⟩ + ⟨15, by decide⟩ * gfPow4 ⟨2, by decide⟩ + ⟨12, by decide⟩ * gfPow4 ⟨4, by decide⟩ + ⟨2, by decide⟩ * gfPow4 ⟨8, by decide⟩ + ⟨12, by decide⟩ * gfPow4 ⟨16, by decide⟩ = 1 := by decide
    have r5 : (⟨8, by decide⟩ : GF32) * gfPow5 ⟨0, by decide⟩ + ⟨5, by decide⟩ * gfPow5 ⟨1, by decide⟩ + ⟨15, by decide⟩ * gfPow5 ⟨2, by decide⟩ + ⟨12, by decide⟩ * gfPow5 ⟨4, by decide⟩ + ⟨2, by decide⟩ * gfPow5 ⟨8, by decide⟩ + ⟨12, by decide⟩ * gfPow5 ⟨16, by decide⟩ = 0 := by decide
    have r8 : (⟨8, by decide⟩ : GF32) * gfPow8 ⟨0, by decide⟩ + ⟨5, by decide⟩ * gfPow8 ⟨1, by decide⟩ + ⟨15, by decide⟩ * gfPow8 ⟨2, by decide⟩ + ⟨12, by decide⟩ * gfPow8 ⟨4, by decide⟩ + ⟨2, by decide⟩ * gfPow8 ⟨8, by decide⟩ + ⟨12, by decide⟩ * gfPow8 ⟨16, by decide⟩ = 0 := by decide
    rw [r0, r1, r2, r4, r5, r8] at this
    simpa [gf_mul_one, gf_mul_zero, gf_add_zero, gf_zero_add] using this
  have hc5 : c5 = 0 := by
    have := extract ⟨19, by decide⟩ ⟨17, by decide⟩ ⟨25, by decide⟩ ⟨11, by decide⟩ ⟨7, by decide⟩ ⟨23, by decide⟩
    have r0 : (⟨19, by decide⟩ : GF32) * 1 + ⟨17, by decide⟩ * 1 + ⟨25, by decide⟩ * 1 + ⟨11, by decide⟩ * 1 + ⟨7, by decide⟩ * 1 + ⟨23, by decide⟩ * 1 = 0 := by decide
    have r1 : (⟨19, by decide⟩ : GF32) * ⟨0, by decide⟩ + ⟨17, by decide⟩ * ⟨1, by decide⟩ + ⟨25, by decide⟩ * ⟨2, by decide⟩ + ⟨11, by decide⟩ * ⟨4, by decide⟩ + ⟨7, by decide⟩ * ⟨8, by decide⟩ + ⟨23, by decide⟩ * ⟨16, by decide⟩ = 0 := by decide
    have r2 : (⟨19, by decide⟩ : GF32) * gfSq ⟨0, by decide⟩ + ⟨17, by decide⟩ * gfSq ⟨1, by decide⟩ + ⟨25, by decide⟩ * gfSq ⟨2, by decide⟩ + ⟨11, by decide⟩ * gfSq ⟨4, by decide⟩ + ⟨7, by decide⟩ * gfSq ⟨8, by decide⟩ + ⟨23, by decide⟩ * gfSq ⟨16, by decide⟩ = 0 := by decide
    have r4 : (⟨19, by decide⟩ : GF32) * gfPow4 ⟨0, by decide⟩ + ⟨17, by decide⟩ * gfPow4 ⟨1, by decide⟩ + ⟨25, by decide⟩ * gfPow4 ⟨2, by decide⟩ + ⟨11, by decide⟩ * gfPow4 ⟨4, by decide⟩ + ⟨7, by decide⟩ * gfPow4 ⟨8, by decide⟩ + ⟨23, by decide⟩ * gfPow4 ⟨16, by decide⟩ = 0 := by decide
    have r5 : (⟨19, by decide⟩ : GF32) * gfPow5 ⟨0, by decide⟩ + ⟨17, by decide⟩ * gfPow5 ⟨1, by decide⟩ + ⟨25, by decide⟩ * gfPow5 ⟨2, by decide⟩ + ⟨11, by decide⟩ * gfPow5 ⟨4, by decide⟩ + ⟨7, by decide⟩ * gfPow5 ⟨8, by decide⟩ + ⟨23, by decide⟩ * gfPow5 ⟨16, by decide⟩ = 1 := by decide
    have r8 : (⟨19, by decide⟩ : GF32) * gfPow8 ⟨0, by decide⟩ + ⟨17, by decide⟩ * gfPow8 ⟨1, by decide⟩ + ⟨25, by decide⟩ * gfPow8 ⟨2, by decide⟩ + ⟨11, by decide⟩ * gfPow8 ⟨4, by decide⟩ + ⟨7, by decide⟩ * gfPow8 ⟨8, by decide⟩ + ⟨23, by decide⟩ * gfPow8 ⟨16, by decide⟩ = 0 := by decide
    rw [r0, r1, r2, r4, r5, r8] at this
    simpa [gf_mul_one, gf_mul_zero, gf_add_zero, gf_zero_add] using this
  have hc8 : c8 = 0 := by
    have := extract ⟨22, by decide⟩ ⟨5, by decide⟩ ⟨27, by decide⟩ ⟨7, by decide⟩ ⟨17, by decide⟩ ⟨30, by decide⟩
    have r0 : (⟨22, by decide⟩ : GF32) * 1 + ⟨5, by decide⟩ * 1 + ⟨27, by decide⟩ * 1 + ⟨7, by decide⟩ * 1 + ⟨17, by decide⟩ * 1 + ⟨30, by decide⟩ * 1 = 0 := by decide
    have r1 : (⟨22, by decide⟩ : GF32) * ⟨0, by decide⟩ + ⟨5, by decide⟩ * ⟨1, by decide⟩ + ⟨27, by decide⟩ * ⟨2, by decide⟩ + ⟨7, by decide⟩ * ⟨4, by decide⟩ + ⟨17, by decide⟩ * ⟨8, by decide⟩ + ⟨30, by decide⟩ * ⟨16, by decide⟩ = 0 := by decide
    have r2 : (⟨22, by decide⟩ : GF32) * gfSq ⟨0, by decide⟩ + ⟨5, by decide⟩ * gfSq ⟨1, by decide⟩ + ⟨27, by decide⟩ * gfSq ⟨2, by decide⟩ + ⟨7, by decide⟩ * gfSq ⟨4, by decide⟩ + ⟨17, by decide⟩ * gfSq ⟨8, by decide⟩ + ⟨30, by decide⟩ * gfSq ⟨16, by decide⟩ = 0 := by decide
    have r4 : (⟨22, by decide⟩ : GF32) * gfPow4 ⟨0, by decide⟩ + ⟨5, by decide⟩ * gfPow4 ⟨1, by decide⟩ + ⟨27, by decide⟩ * gfPow4 ⟨2, by decide⟩ + ⟨7, by decide⟩ * gfPow4 ⟨4, by decide⟩ + ⟨17, by decide⟩ * gfPow4 ⟨8, by decide⟩ + ⟨30, by decide⟩ * gfPow4 ⟨16, by decide⟩ = 0 := by decide
    have r5 : (⟨22, by decide⟩ : GF32) * gfPow5 ⟨0, by decide⟩ + ⟨5, by decide⟩ * gfPow5 ⟨1, by decide⟩ + ⟨27, by decide⟩ * gfPow5 ⟨2, by decide⟩ + ⟨7, by decide⟩ * gfPow5 ⟨4, by decide⟩ + ⟨17, by decide⟩ * gfPow5 ⟨8, by decide⟩ + ⟨30, by decide⟩ * gfPow5 ⟨16, by decide⟩ = 0 := by decide
    have r8 : (⟨22, by decide⟩ : GF32) * gfPow8 ⟨0, by decide⟩ + ⟨5, by decide⟩ * gfPow8 ⟨1, by decide⟩ + ⟨27, by decide⟩ * gfPow8 ⟨2, by decide⟩ + ⟨7, by decide⟩ * gfPow8 ⟨4, by decide⟩ + ⟨17, by decide⟩ * gfPow8 ⟨8, by decide⟩ + ⟨30, by decide⟩ * gfPow8 ⟨16, by decide⟩ = 1 := by decide
    rw [r0, r1, r2, r4, r5, r8] at this
    simpa [gf_mul_one, gf_mul_zero, gf_add_zero, gf_zero_add] using this
  exact ⟨hc0, hc1, hc2, hc4, hc5, hc8⟩

/-- Quadratic form expansion in characteristic 2:
    `(a0*X + a1*Y + a2*Z)*(d0*X + d1*Y + d2*Z) + (b0*X + b1*Y + b2*Z)^2`
    equals `c0*X^2 + c1*X*Y + c2*Y^2 + c4*X*Z + c5*Y*Z + c8*Z^2`. -/
private theorem quad_form_expand (a0 a1 a2 b0 b1 b2 d0 d1 d2 X Y Z : GF32) :
    (a0 * X + a1 * Y + a2 * Z) * (d0 * X + d1 * Y + d2 * Z) +
    gfSq (b0 * X + b1 * Y + b2 * Z) =
    (a0 * d0 + gfSq b0) * gfSq X +
    (a0 * d1 + a1 * d0) * (X * Y) +
    (a1 * d1 + gfSq b1) * gfSq Y +
    (a0 * d2 + a2 * d0) * (X * Z) +
    (a1 * d2 + a2 * d1) * (Y * Z) +
    (a2 * d2 + gfSq b2) * gfSq Z := by
  have sq_mul : ∀ u v : GF32, gfSq (u * v) = gfSq u * gfSq v := by
    intro u v
    unfold gfSq
    rw [gf_mul_assoc, ← gf_mul_assoc v u v, gf_mul_comm v u, gf_mul_assoc u v v, ← gf_mul_assoc]
  rw [gf_sq_add, gf_sq_add, sq_mul b0 X, sq_mul b1 Y, sq_mul b2 Z]
  simp only [gf_left_distrib, gf_right_distrib]
  have rearrange : ∀ p q r s : GF32, p * q * (r * s) = p * r * (q * s) := by
    intro p q r s
    rw [gf_mul_assoc, ← gf_mul_assoc q r s, gf_mul_comm q r, gf_mul_assoc r q s, ← gf_mul_assoc]
  have h00 : a0 * X * (d0 * X) = a0 * d0 * gfSq X := rearrange a0 X d0 X
  have h01 : a0 * X * (d1 * Y) = a0 * d1 * (X * Y) := rearrange a0 X d1 Y
  have h02 : a0 * X * (d2 * Z) = a0 * d2 * (X * Z) := rearrange a0 X d2 Z
  have h10 : a1 * Y * (d0 * X) = a1 * d0 * (X * Y) := by
    rw [rearrange a1 Y d0 X, gf_mul_comm Y X]
  have h11 : a1 * Y * (d1 * Y) = a1 * d1 * gfSq Y := rearrange a1 Y d1 Y
  have h12 : a1 * Y * (d2 * Z) = a1 * d2 * (Y * Z) := rearrange a1 Y d2 Z
  have h20 : a2 * Z * (d0 * X) = a2 * d0 * (X * Z) := by
    rw [rearrange a2 Z d0 X, gf_mul_comm Z X]
  have h21 : a2 * Z * (d1 * Y) = a2 * d1 * (Y * Z) := by
    rw [rearrange a2 Z d1 Y, gf_mul_comm Z Y]
  have h22 : a2 * Z * (d2 * Z) = a2 * d2 * gfSq Z := rearrange a2 Z d2 Z
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  generalize a0 * d0 * gfSq X = t00
  generalize a0 * d1 * (X * Y) = t01
  generalize a0 * d2 * (X * Z) = t02
  generalize a1 * d0 * (X * Y) = t10
  generalize a1 * d1 * gfSq Y = t11
  generalize a1 * d2 * (Y * Z) = t12
  generalize a2 * d0 * (X * Z) = t20
  generalize a2 * d1 * (Y * Z) = t21
  generalize a2 * d2 * gfSq Z = t22
  generalize gfSq b0 * gfSq X = s0
  generalize gfSq b1 * gfSq Y = s1
  generalize gfSq b2 * gfSq Z = s2
  have swap4 : ∀ p q r s : GF32, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [gf_add_assoc, ← gf_add_assoc q r s, gf_add_comm q r, gf_add_assoc r q s, ← gf_add_assoc]
  rw [swap4 (t00 + t10 + t20 + (t01 + t11 + t21)) (t02 + t12 + t22) (s0 + s1) s2]
  rw [swap4 (t00 + t10 + t20) (t01 + t11 + t21) s0 s1]
  have g0 : t00 + t10 + t20 + s0 = (t00 + s0) + (t10 + t20) := by
    rw [gf_add_assoc t00 t10 t20, gf_add_assoc t00 (t10 + t20) s0, gf_add_comm (t10 + t20) s0, ← gf_add_assoc]
  have g1 : t01 + t11 + t21 + s1 = (t11 + s1) + (t01 + t21) := by
    rw [gf_add_comm t01 t11, gf_add_assoc t11 t01 t21, gf_add_assoc t11 (t01 + t21) s1,
        gf_add_comm (t01 + t21) s1, ← gf_add_assoc]
  have g2 : t02 + t12 + t22 + s2 = (t22 + s2) + (t02 + t12) := by
    rw [gf_add_comm (t02 + t12) t22, gf_add_assoc t22 (t02 + t12) s2,
        gf_add_comm (t02 + t12) s2, ← gf_add_assoc]
  rw [g0, g1, g2]
  generalize t00 + s0 = U0
  generalize t11 + s1 = U1
  generalize t22 + s2 = U2
  rw [swap4 U0 (t10 + t20) U1 (t01 + t21)]
  rw [swap4 (U0 + U1) ((t10 + t20) + (t01 + t21)) U2 (t02 + t12)]
  have rhs_re : U0 + (t01 + t10) + U1 + (t02 + t20) + (t12 + t21) + U2 =
      (U0 + U1 + U2) + ((t01 + t10) + (t02 + t20) + (t12 + t21)) := by
    rw [gf_add_assoc U0 (t01 + t10) U1, gf_add_comm (t01 + t10) U1, ← gf_add_assoc U0 U1 (t01 + t10)]
    rw [gf_add_assoc (U0 + U1) (t01 + t10) (t02 + t20)]
    rw [gf_add_assoc (U0 + U1) ((t01 + t10) + (t02 + t20)) (t12 + t21)]
    rw [gf_add_assoc (U0 + U1) (((t01 + t10) + (t02 + t20)) + (t12 + t21)) U2]
    rw [gf_add_comm (((t01 + t10) + (t02 + t20)) + (t12 + t21)) U2]
    rw [← gf_add_assoc (U0 + U1) U2]
  rw [rhs_re]
  congr 1
  rw [swap4 t10 t20 t01 t21, gf_add_comm t10 t01]
  rw [gf_add_assoc (t01 + t10) (t20 + t21) (t02 + t12)]
  rw [swap4 t20 t21 t02 t12, gf_add_comm t20 t02, gf_add_comm t21 t12]
  rw [← gf_add_assoc]

/-- **MAIN THEOREM 1 (Refutation of Will Sawin's column-scaled characterization at r = 3):**
    The 3 x 32 matrix `M` over `GF(32)` satisfies all hypotheses of MathOverflow #487821
    (`M_k1_invertible`, `M_k2_invertible`, `M_k3_invertible`, `M_rank_3`), yet CANNOT be
    represented as `M i x = s x * phi_i(z x)` for ANY basis `(phi_0, phi_1, phi_2)` of
    degree <= 2 polynomials over `GF(32)`, ANY column scalars `s`, and ANY points `z`. -/
theorem refute_mo_487821_scaled :
    ¬ ∃ (B : Fin 3 → Fin 3 → GF32) (s : GF32 → GF32) (z : GF32 → GF32),
        IsPoly2Basis B ∧
        ∀ (i : Fin 3) (x : GF32), M i x = s x * evalPoly2 (B i) (z x) := by
  rintro ⟨B, s, z, hBasis, hRep⟩
  let A := adj3 B
  let D := det3 (B 0 0) (B 0 1) (B 0 2) (B 1 0) (B 1 1) (B 1 2) (B 2 0) (B 2 1) (B 2 2)
  have hD : D ≠ 0 := hBasis
  -- Step 1: For every x in GF(32), applying A = adj3 B to column x of M yields s(x)*D*(1, z(x), z(x)^2).
  have hw0 : ∀ x : GF32, A 0 0 * 1 + A 0 1 * x + A 0 2 * gfPow4 x = s x * D := by
    intro x
    change A 0 0 * M 0 x + A 0 1 * M 1 x + A 0 2 * M 2 x = s x * D
    rw [hRep 0 x, hRep 1 x, hRep 2 x]
    rw [← gf_mul_assoc (A 0 0) (s x), gf_mul_comm (A 0 0) (s x), gf_mul_assoc (s x) (A 0 0),
        ← gf_mul_assoc (A 0 1) (s x), gf_mul_comm (A 0 1) (s x), gf_mul_assoc (s x) (A 0 1),
        ← gf_mul_assoc (A 0 2) (s x), gf_mul_comm (A 0 2) (s x), gf_mul_assoc (s x) (A 0 2)]
    rw [← gf_left_distrib, ← gf_left_distrib]
    rw [lincomb_evalPoly2]
    rw [adj_row0_col0, adj_row0_col1, adj_row0_col2]
    simp only [gf_zero_mul, gf_add_zero]; rfl
  have hw1 : ∀ x : GF32, A 1 0 * 1 + A 1 1 * x + A 1 2 * gfPow4 x = s x * (D * z x) := by
    intro x
    change A 1 0 * M 0 x + A 1 1 * M 1 x + A 1 2 * M 2 x = s x * (D * z x)
    rw [hRep 0 x, hRep 1 x, hRep 2 x]
    rw [← gf_mul_assoc (A 1 0) (s x), gf_mul_comm (A 1 0) (s x), gf_mul_assoc (s x) (A 1 0),
        ← gf_mul_assoc (A 1 1) (s x), gf_mul_comm (A 1 1) (s x), gf_mul_assoc (s x) (A 1 1),
        ← gf_mul_assoc (A 1 2) (s x), gf_mul_comm (A 1 2) (s x), gf_mul_assoc (s x) (A 1 2)]
    rw [← gf_left_distrib, ← gf_left_distrib]
    rw [lincomb_evalPoly2]
    rw [adj_row1_col0, adj_row1_col1, adj_row1_col2]
    simp only [gf_zero_mul, gf_zero_add, gf_add_zero]; rfl
  have hw2 : ∀ x : GF32, A 2 0 * 1 + A 2 1 * x + A 2 2 * gfPow4 x = s x * (D * (z x * z x)) := by
    intro x
    change A 2 0 * M 0 x + A 2 1 * M 1 x + A 2 2 * M 2 x = s x * (D * (z x * z x))
    rw [hRep 0 x, hRep 1 x, hRep 2 x]
    rw [← gf_mul_assoc (A 2 0) (s x), gf_mul_comm (A 2 0) (s x), gf_mul_assoc (s x) (A 2 0),
        ← gf_mul_assoc (A 2 1) (s x), gf_mul_comm (A 2 1) (s x), gf_mul_assoc (s x) (A 2 1),
        ← gf_mul_assoc (A 2 2) (s x), gf_mul_comm (A 2 2) (s x), gf_mul_assoc (s x) (A 2 2)]
    rw [← gf_left_distrib, ← gf_left_distrib]
    rw [lincomb_evalPoly2]
    rw [adj_row2_col0, adj_row2_col1, adj_row2_col2]
    simp only [gf_zero_mul, gf_zero_add]; rfl
  -- Step 2: Conic identity w_0(x) * w_2(x) + w_1(x)^2 = 0 for all x in GF(32).
  have hQuadZero : ∀ x : GF32,
      (A 0 0 * 1 + A 0 1 * x + A 0 2 * gfPow4 x) * (A 2 0 * 1 + A 2 1 * x + A 2 2 * gfPow4 x) +
      gfSq (A 1 0 * 1 + A 1 1 * x + A 1 2 * gfPow4 x) = 0 := by
    intro x
    rw [hw0 x, hw1 x, hw2 x]
    unfold gfSq
    have hEq : s x * D * (s x * (D * (z x * z x))) =
               s x * (D * z x) * (s x * (D * z x)) := by
      have normL : s x * D * (s x * (D * (z x * z x))) =
                   (s x * s x) * ((D * D) * (z x * z x)) := by
        rw [gf_mul_assoc (s x) D, ← gf_mul_assoc D (s x), gf_mul_comm D (s x),
            gf_mul_assoc (s x) D, ← gf_mul_assoc (s x) (s x), gf_mul_assoc D D]
      have normR : s x * (D * z x) * (s x * (D * z x)) =
                   (s x * s x) * ((D * D) * (z x * z x)) := by
        rw [gf_mul_assoc (s x) (D * z x), ← gf_mul_assoc (D * z x) (s x),
            gf_mul_comm (D * z x) (s x), gf_mul_assoc (s x) (D * z x),
            ← gf_mul_assoc (s x) (s x)]
        congr 1
        rw [gf_mul_assoc D (z x), ← gf_mul_assoc (z x) D, gf_mul_comm (z x) D,
            gf_mul_assoc D (z x), ← gf_mul_assoc D D]
      rw [normL, normR]
    rw [hEq, gf_add_self]
  -- Step 3: Expand Q(1, x, x^4) = eval6 c0 c1 c2 c4 c5 c8 x = 0 for all x in GF(32).
  have hEval6Zero : ∀ x : GF32,
      eval6 (A 0 0 * A 2 0 + gfSq (A 1 0))
            (A 0 0 * A 2 1 + A 0 1 * A 2 0)
            (A 0 1 * A 2 1 + gfSq (A 1 1))
            (A 0 0 * A 2 2 + A 0 2 * A 2 0)
            (A 0 1 * A 2 2 + A 0 2 * A 2 1)
            (A 0 2 * A 2 2 + gfSq (A 1 2)) x = 0 := by
    intro x
    have hq := hQuadZero x
    rw [quad_form_expand (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2)
                         (A 2 0) (A 2 1) (A 2 2) 1 x (gfPow4 x)] at hq
    have h1sq : gfSq (1 : GF32) = 1 := by decide
    have h1x : (1 : GF32) * x = x := gf_one_mul x
    have h1x4 : (1 : GF32) * gfPow4 x = gfPow4 x := gf_one_mul (gfPow4 x)
    have hxx4 : x * gfPow4 x = gfPow5 x := rfl
    have hx4sq : gfSq (gfPow4 x) = gfPow8 x := rfl
    rw [h1sq, gf_mul_one, h1x, h1x4, hxx4, hx4sq] at hq
    exact hq
  -- Step 4: By 6-point linear independence, all 6 quadratic coefficients vanish!
  rcases eval6_zero_imp_coeffs_zero hEval6Zero with ⟨hc0, hc1, hc2, hc4, hc5, hc8⟩
  -- Step 5: Evaluate the identically-zero quadratic form Q at (X, Y, Z) = (B 0 1, B 1 1, B 2 1).
  have hQ_zero :
      (A 0 0 * B 0 1 + A 0 1 * B 1 1 + A 0 2 * B 2 1) *
      (A 2 0 * B 0 1 + A 2 1 * B 1 1 + A 2 2 * B 2 1) +
      gfSq (A 1 0 * B 0 1 + A 1 1 * B 1 1 + A 1 2 * B 2 1) = 0 := by
    rw [quad_form_expand]
    rw [hc0, hc1, hc2, hc4, hc5, hc8]
    simp only [gf_zero_mul, gf_add_zero]
  -- On the other hand, A * (B 0 1, B 1 1, B 2 1)^T = (0, D, 0)^T, so Q = 0*0 + D^2 = D^2 != 0!
  rw [adj_row0_col1, adj_row1_col1, adj_row2_col1] at hQ_zero
  rw [gf_zero_mul, gf_zero_add] at hQ_zero
  exact gf_mul_ne_zero hD hD hQ_zero

/-- **MAIN THEOREM 2 (Refutation of the original literal MO #487821 conjecture at r = 3):**
    Even without column scaling (`s(x) = 1`), `M` cannot be written as `M i x = phi_i(z x)`. -/
theorem refute_mo_487821_literal :
    ¬ ∃ (B : Fin 3 → Fin 3 → GF32) (z : GF32 → GF32),
        IsPoly2Basis B ∧ Function.Injective z ∧
        ∀ (i : Fin 3) (x : GF32), M i x = evalPoly2 (B i) (z x) := by
  rintro ⟨B, z, hBasis, _, hRep⟩
  exact refute_mo_487821_scaled ⟨B, fun _ => 1, z, hBasis, fun i x => by
    rw [gf_one_mul]; exact hRep i x⟩

/-! ## Part 4: Companion Positive Theorem for r = 2 (Confirming Will Sawin's Comment) -/

/-- For `r = 2`, every matrix `N in GF(32)^{2 x 32}` whose 1 x 1 minors of row 0 and
    2 x 2 minors of rows 0..1 are all invertible DOES admit the column-scaled polynomial
    representation `N 0 j = s j * 1`, `N 1 j = s j * z j` with `s j ≠ 0` and `z` injective. -/
theorem mo_487821_r2_holds (N : Fin 2 → GF32 → GF32)
    (hk1 : ∀ j : GF32, N 0 j ≠ 0)
    (hk2 : ∀ j₁ j₂ : GF32, j₁ ≠ j₂ → det2 (N 0 j₁) (N 0 j₂) (N 1 j₁) (N 1 j₂) ≠ 0) :
    ∃ (s : GF32 → GF32) (z : GF32 → GF32),
      (∀ j, s j ≠ 0) ∧ Function.Injective z ∧
      (∀ j, N 0 j = s j * 1) ∧ (∀ j, N 1 j = s j * z j) := by
  refine ⟨fun j => N 0 j, fun j => gfInv (N 0 j) * N 1 j, hk1, ?_, ?_, ?_⟩
  · intro j₁ j₂ hz
    by_cases hEq : j₁ = j₂
    · exact hEq
    · exfalso
      have hdet := hk2 j₁ j₂ hEq
      apply hdet
      unfold det2
      have h1 : N 0 j₁ * (N 0 j₂ * (gfInv (N 0 j₁) * N 1 j₁)) =
                N 0 j₁ * (N 0 j₂ * (gfInv (N 0 j₂) * N 1 j₂)) :=
        congrArg (fun u => N 0 j₁ * (N 0 j₂ * u)) hz
      have hL : N 0 j₁ * (N 0 j₂ * (gfInv (N 0 j₁) * N 1 j₁)) = N 0 j₂ * N 1 j₁ := by
        rw [← gf_mul_assoc (N 0 j₁), gf_mul_comm (N 0 j₁) (N 0 j₂), gf_mul_assoc (N 0 j₂) (N 0 j₁),
            ← gf_mul_assoc (N 0 j₁), gf_mul_inv (N 0 j₁) (hk1 j₁), gf_one_mul]
      have hR : N 0 j₁ * (N 0 j₂ * (gfInv (N 0 j₂) * N 1 j₂)) = N 0 j₁ * N 1 j₂ := by
        rw [← gf_mul_assoc (N 0 j₂), gf_mul_inv (N 0 j₂) (hk1 j₂), gf_one_mul]
      rw [hL, hR] at h1
      exact (gf_add_eq_zero_iff (N 0 j₁ * N 1 j₂) (N 0 j₂ * N 1 j₁)).mpr h1.symm
  · intro j; exact (gf_mul_one (N 0 j)).symm
  · intro j; rw [← gf_mul_assoc, gf_mul_inv (N 0 j) (hk1 j), gf_one_mul]

end MO487821

#print axioms MO487821.gf32_is_field
#print axioms MO487821.M_k1_invertible
#print axioms MO487821.M_k2_invertible
#print axioms MO487821.M_k3_invertible
#print axioms MO487821.M_rank_3
#print axioms MO487821.refute_mo_487821_scaled
#print axioms MO487821.refute_mo_487821_literal
#print axioms MO487821.mo_487821_r2_holds
