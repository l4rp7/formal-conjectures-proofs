/-
  Disproof of Taras Banakh's MathOverflow #506902 (Questions 1 and 3)
  via the Heisenberg Group Heis_3(F_3) of Order 27

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Date: 2026-12-28
  Toolchain: Pure Lean 4 v4.33.1 (zero external dependencies, zero sorry, standard axioms only)

  Target Conjectures (Taras Banakh, MathOverflow #506902, Jan 11, 2026):
    URL: https://mathoverflow.net/questions/506902/does-every-finite-solvable-group-contain-a-non-trivial-abelian-subgroup-invaria
    Definition: A bijective map f : G -> G of a group G is a semi-automorphism if
      f (x * y * x) = f x * f y * f x   for all x, y in G.
    "Invariant" means setwise invariant (f(H) = H, clarified by Banakh Jan 20, 2026).

    Question 1: Is it true that every finite solvable group contains a non-trivial
      Abelian subgroup, invariant under all semi-automorphisms of the group?
    Question 3: Is the centre of a nilpotent group invariant under all
      semi-automorphisms of the group?

  Resolution: BOTH Question 1 and Question 3 are FALSE, simultaneously refuted by
  the finite nilpotent (class 2, hence solvable) non-abelian Heisenberg group
  Heis_3(F_3) of order 27.

  Key Structural Mechanism (Lie / Baker-Campbell-Hausdorff Cancellation):
  Under the bijection Phi(a, b, c) = (a, b, c + a*b) : Heis_3(F_3) -> F_3^3,
  the sandwich operation x * y * x conjugates identically to the purely linear map
    Phi(x * y * x) = 2 * Phi(x) + Phi(y)  in F_3^3.
  Consequently, for every linear automorphism T in GL_3(F_3),
    f_T = Phi^{-1} o T o Phi
  is a normalized (f_T(1) = 1) semi-automorphism of Heis_3(F_3).
  Since GL_3(F_3) acts transitively on F_3^3 \ {0}:
    (Q3) Swapping coordinates 1 and 3 maps the central element (0, 0, 1) to the
         non-central element (1, 0, 0), so Z(Heis_3(F_3)) is not setwise invariant.
    (Q1) Every non-trivial subgroup H <= Heis_3(F_3) setwise invariant under all
         (even normalized) semi-automorphisms must contain both (1, 0, 0) and
         (0, 1, 0), contradicting commutativity.
-/

namespace MO506902Disproof

/-- The finite field F_3 with elements 0, 1, 2. -/
inductive F3 : Type
  | z0
  | z1
  | z2
deriving DecidableEq, Repr

open F3

/-- Field operations on F_3. -/
def f3Add : F3 → F3 → F3
  | z0, y  => y
  | z1, z0 => z1
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z0 => z2
  | z2, z1 => z0
  | z2, z2 => z1

def f3Neg : F3 → F3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def f3Sub (x y : F3) : F3 := f3Add x (f3Neg y)

def f3Mul : F3 → F3 → F3
  | z0, _  => z0
  | _,  z0 => z0
  | z1, y  => y
  | z2, z1 => z2
  | z2, z2 => z1

/-! ### Elementary Ring Identities on F_3 -/

theorem f3Add_assoc (x y z : F3) : f3Add (f3Add x y) z = f3Add x (f3Add y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem f3Add_comm (x y : F3) : f3Add x y = f3Add y x := by
  cases x <;> cases y <;> rfl

theorem f3Add_zero (x : F3) : f3Add x z0 = x := by
  cases x <;> rfl

theorem f3Zero_add (x : F3) : f3Add z0 x = x := rfl

theorem f3Add_sub_cancel (x y : F3) : f3Sub (f3Add x y) y = x := by
  cases x <;> cases y <;> rfl

theorem f3Sub_add_cancel (x y : F3) : f3Add (f3Sub x y) y = x := by
  cases x <;> cases y <;> rfl

theorem f3Mul_add (x y z : F3) : f3Mul x (f3Add y z) = f3Add (f3Mul x y) (f3Mul x z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem f3Add_mul (x y z : F3) : f3Mul (f3Add x y) z = f3Add (f3Mul x z) (f3Mul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- In F_3, a1*b2 + (a1+a2)*b1 + (2a1+a2)*(2b1+b2) = 2*(a1*b1) + a2*b2 (BCH cancellation). -/
theorem f3_bch_cancel (a1 b1 a2 b2 : F3) :
    f3Add (f3Add (f3Mul a1 b2) (f3Mul (f3Add a1 a2) b1))
          (f3Mul (f3Add (f3Add a1 a2) a1) (f3Add (f3Add b1 b2) b1)) =
    f3Add (f3Add (f3Mul a1 b1) (f3Mul a1 b1)) (f3Mul a2 b2) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

/-- Rearrangement helper for 5-term sums in F_3. -/
theorem f3_sand_c (c1 c2 d1 d2 d3 : F3) :
    f3Add (f3Add (f3Add (f3Add (f3Add c1 c2) d1) c1) d2) d3 =
    f3Add (f3Add (f3Add c1 c1) c2) (f3Add (f3Add d1 d2) d3) := by
  cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> cases d3 <;> rfl

/-- Rearrangement helper for 4-term sums in F_3. -/
theorem f3_sand_c_rhs (c1 c2 p1 p2 : F3) :
    f3Add (f3Add (f3Add c1 p1) (f3Add c1 p1)) (f3Add c2 p2) =
    f3Add (f3Add (f3Add c1 c1) c2) (f3Add (f3Add p1 p1) p2) := by
  cases c1 <;> cases c2 <;> cases p1 <;> cases p2 <;> rfl

/-- Rearrangement helper for associativity of Heis_3(F_3). -/
theorem f3_assoc_c (c1 c2 c3 p q r : F3) :
    f3Add (f3Add (f3Add (f3Add c1 c2) p) c3) (f3Add q r) =
    f3Add (f3Add c1 (f3Add (f3Add c2 c3) r)) (f3Add p q) := by
  cases c1 <;> cases c2 <;> cases c3 <;> cases p <;> cases q <;> cases r <;> rfl

/-- Elements of the Heisenberg group Heis_3(F_3) of order 27. -/
structure Heis3 where
  a : F3
  b : F3
  c : F3
deriving DecidableEq, Repr

/-- Identity element (0, 0, 0) of Heis_3(F_3). -/
def Heis3.one : Heis3 := ⟨z0, z0, z0⟩

/-- Group multiplication: (a1, b1, c1) * (a2, b2, c2) = (a1+a2, b1+b2, c1+c2+a1*b2). -/
def Heis3.mul (x y : Heis3) : Heis3 :=
  ⟨f3Add x.a y.a, f3Add x.b y.b, f3Add (f3Add x.c y.c) (f3Mul x.a y.b)⟩

/-- Group inverse: (a, b, c)^{-1} = (-a, -b, -c + a*b). -/
def Heis3.inv (x : Heis3) : Heis3 :=
  ⟨f3Neg x.a, f3Neg x.b, f3Add (f3Neg x.c) (f3Mul x.a x.b)⟩

/-- Group commutator [x, y] = x * y * x^{-1} * y^{-1}. -/
def Heis3.comm (x y : Heis3) : Heis3 :=
  Heis3.mul (Heis3.mul x y) (Heis3.mul (Heis3.inv x) (Heis3.inv y))

/-- Sandwich operation s_x(y) = x * y * x. -/
def Heis3.sandwich (x y : Heis3) : Heis3 :=
  Heis3.mul (Heis3.mul x y) x

/-! ### Part 1: Verification of Group, Finiteness, Nilpotency (Class 2), and Solvability -/

/-- Exact enumeration of all 27 elements of Heis_3(F_3) (proving finiteness and |G| = 27). -/
def Heis3.allElems : List Heis3 :=
  let vals : List F3 := [z0, z1, z2]
  vals.flatMap fun a => vals.flatMap fun b => vals.map fun c => ⟨a, b, c⟩

theorem heis3_card : Heis3.allElems.length = 27 := rfl

theorem heis3_mem_allElems (x : Heis3) : x ∈ Heis3.allElems := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem heis3_mul_assoc (x y z : Heis3) :
    Heis3.mul (Heis3.mul x y) z = Heis3.mul x (Heis3.mul y z) := by
  rcases x with ⟨a1, b1, c1⟩
  rcases y with ⟨a2, b2, c2⟩
  rcases z with ⟨a3, b3, c3⟩
  simp only [Heis3.mul, Heis3.mk.injEq]
  refine ⟨f3Add_assoc a1 a2 a3, f3Add_assoc b1 b2 b3, ?_⟩
  rw [f3Add_mul, f3Mul_add]
  exact f3_assoc_c c1 c2 c3 (f3Mul a1 b2) (f3Mul a1 b3) (f3Mul a2 b3)

theorem heis3_one_mul (x : Heis3) : Heis3.mul Heis3.one x = x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem heis3_mul_one (x : Heis3) : Heis3.mul x Heis3.one = x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem heis3_mul_left_inv (x : Heis3) : Heis3.mul (Heis3.inv x) x = Heis3.one := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem heis3_mul_right_inv (x : Heis3) : Heis3.mul x (Heis3.inv x) = Heis3.one := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- Explicit closed form for commutators in Heis_3(F_3): [x, y] = (0, 0, a1*b2 - a2*b1). -/
theorem heis3_comm_eq (x y : Heis3) :
    Heis3.comm x y = ⟨z0, z0, f3Sub (f3Mul x.a y.b) (f3Mul y.a x.b)⟩ := by
  rcases x with ⟨a1, b1, c1⟩
  rcases y with ⟨a2, b2, c2⟩
  simp only [Heis3.comm, Heis3.mul, Heis3.inv, Heis3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases a1 <;> cases a2 <;> rfl
  · cases b1 <;> cases b2 <;> rfl
  · have hcancel : ∀ c1 c2 p q r s : F3,
        f3Add (f3Add (f3Add (f3Add c1 c2) p) (f3Add (f3Add (f3Add (f3Neg c1) q) (f3Add (f3Neg c2) r)) s))
              (f3Mul (f3Add a1 a2) (f3Add (f3Neg b1) (f3Neg b2))) =
        f3Add (f3Add (f3Add (f3Add p q) r) s)
              (f3Mul (f3Add a1 a2) (f3Add (f3Neg b1) (f3Neg b2))) := by
      intro c1 c2 p q r s
      cases c1 <;> cases c2 <;> cases p <;> cases q <;> cases r <;> cases s <;> rfl
    rw [hcancel]
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

/-- Heis_3(F_3) is nilpotent of class 2: [[x, y], z] = 1 for all x, y, z. -/
theorem heis3_nilpotent_class2 (x y z : Heis3) :
    Heis3.comm (Heis3.comm x y) z = Heis3.one := by
  rw [heis3_comm_eq x y, heis3_comm_eq]
  cases z.a <;> rfl

/-- Heis_3(F_3) is solvable (derived length <= 2): [[x, y], [z, w]] = 1 for all x, y, z, w. -/
theorem heis3_solvable (x y z w : Heis3) :
    Heis3.comm (Heis3.comm x y) (Heis3.comm z w) = Heis3.one :=
  heis3_nilpotent_class2 x y (Heis3.comm z w)

/-- Standard generators genX = (1, 0, 0), genY = (0, 1, 0), and central element genZ = (0, 0, 1). -/
def genX : Heis3 := ⟨z1, z0, z0⟩
def genY : Heis3 := ⟨z0, z1, z0⟩
def genZ : Heis3 := ⟨z0, z0, z1⟩

/-- Heis_3(F_3) is non-abelian: genX * genY != genY * genX. -/
theorem heis3_nonabelian : Heis3.mul genX genY ≠ Heis3.mul genY genX := by
  decide

/-! ### Part 2: Definitions of Center, Subgroups, Semi-Automorphisms, and Setwise Invariance -/

/-- Membership in the center Z(Heis_3(F_3)). -/
def InCenter (x : Heis3) : Prop :=
  ∀ y : Heis3, Heis3.mul x y = Heis3.mul y x

/-- A predicate H : Heis3 -> Prop defines a subgroup if it contains 1 and is closed under mul and inv. -/
structure IsSubgroup (H : Heis3 → Prop) : Prop where
  one_mem : H Heis3.one
  mul_mem : ∀ {x y}, H x → H y → H (Heis3.mul x y)
  inv_mem : ∀ {x}, H x → H (Heis3.inv x)

/-- A subgroup H is non-trivial if it contains an element other than 1. -/
def IsNonTrivial (H : Heis3 → Prop) : Prop :=
  ∃ x : Heis3, x ≠ Heis3.one ∧ H x

/-- A subgroup H is Abelian if all pairs of elements in H commute. -/
def IsAbelianSubgroup (H : Heis3 → Prop) : Prop :=
  ∀ x y : Heis3, H x → H y → Heis3.mul x y = Heis3.mul y x

/-- Bijectivity of a map f : Heis3 -> Heis3. -/
def IsBijective (f : Heis3 → Heis3) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- A bijection f : G -> G is a semi-automorphism if f(x*y*x) = f(x)*f(y)*f(x) for all x, y. -/
def IsSemiAutomorphism (f : Heis3 → Heis3) : Prop :=
  IsBijective f ∧ ∀ x y : Heis3, f (Heis3.sandwich x y) = Heis3.sandwich (f x) (f y)

/-- Setwise invariance: f(H) = H, i.e., for all x, x ∈ H ↔ f(x) ∈ H (for bijective f). -/
def IsSetwiseInvariant (H : Heis3 → Prop) (f : Heis3 → Heis3) : Prop :=
  ∀ x : Heis3, H x ↔ H (f x)

theorem genZ_in_center : InCenter genZ := by
  intro y
  rcases y with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem genX_not_in_center : ¬ InCenter genX := by
  intro h
  exact heis3_nonabelian (h genY)

/-! ### Part 3: Lie-Coordinate Conjugation Phi : Heis_3(F_3) -> F_3^3 -/

/-- Vectors in F_3^3. -/
structure Vec3 where
  x : F3
  y : F3
  z : F3
deriving DecidableEq, Repr

/-- Linear combination 2*u + v in F_3^3. -/
def Vec3.linSand (u v : Vec3) : Vec3 :=
  ⟨f3Add (f3Add u.x u.x) v.x, f3Add (f3Add u.y u.y) v.y, f3Add (f3Add u.z u.z) v.z⟩

/-- Bijection Phi(a, b, c) = (a, b, c + a*b) from Heis_3(F_3) to F_3^3. -/
def phi (g : Heis3) : Vec3 :=
  ⟨g.a, g.b, f3Add g.c (f3Mul g.a g.b)⟩

/-- Inverse bijection Phi^{-1}(x, y, z) = (x, y, z - x*y). -/
def phiInv (v : Vec3) : Heis3 :=
  ⟨v.x, v.y, f3Sub v.z (f3Mul v.x v.y)⟩

theorem phiInv_phi (g : Heis3) : phiInv (phi g) = g := by
  rcases g with ⟨a, b, c⟩
  simp only [phi, phiInv, f3Add_sub_cancel]

theorem phi_phiInv (v : Vec3) : phi (phiInv v) = v := by
  rcases v with ⟨x, y, z⟩
  simp only [phi, phiInv, f3Sub_add_cancel]

/-- Core Baker-Campbell-Hausdorff Cancellation Lemma:
    Phi(x * y * x) = 2 * Phi(x) + Phi(y) in F_3^3 for all x, y in Heis_3(F_3). -/
theorem phi_sandwich (x y : Heis3) :
    phi (Heis3.sandwich x y) = Vec3.linSand (phi x) (phi y) := by
  rcases x with ⟨a1, b1, c1⟩
  rcases y with ⟨a2, b2, c2⟩
  simp only [phi, Heis3.sandwich, Heis3.mul, Vec3.linSand, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases a1 <;> cases a2 <;> rfl
  · cases b1 <;> cases b2 <;> rfl
  · rw [f3_sand_c, f3_sand_c_rhs, f3_bch_cancel]

/-- Any bijection T : Vec3 -> Vec3 with inverse Tinv that preserves linSand
    induces a semi-automorphism Phi^{-1} o T o Phi of Heis_3(F_3). -/
def conjMap (T : Vec3 → Vec3) (g : Heis3) : Heis3 :=
  phiInv (T (phi g))

theorem conjMap_isSemiAutomorphism (T Tinv : Vec3 → Vec3)
    (hL : ∀ v, Tinv (T v) = v)
    (hR : ∀ v, T (Tinv v) = v)
    (hLin : ∀ u v, T (Vec3.linSand u v) = Vec3.linSand (T u) (T v)) :
    IsSemiAutomorphism (conjMap T) := by
  constructor
  · constructor
    · intro x y hxy
      have h1 : T (phi x) = T (phi y) := by
        have := congrArg phi hxy
        simpa only [conjMap, phi_phiInv] using this
      have h2 : phi x = phi y := by
        have := congrArg Tinv h1
        simpa only [hL] using this
      have := congrArg phiInv h2
      simpa only [phiInv_phi] using this
    · intro y
      refine ⟨phiInv (Tinv (phi y)), ?_⟩
      simp only [conjMap, phi_phiInv, hR, phiInv_phi]
  · intro x y
    have h1 : phi (conjMap T (Heis3.sandwich x y)) =
        phi (Heis3.sandwich (conjMap T x) (conjMap T y)) := by
      simp only [conjMap, phi_phiInv, phi_sandwich, hLin]
    have := congrArg phiInv h1
    simpa only [phiInv_phi] using this

/-! ### Part 4: Disproof of MO #506902 Question 3 -/

/-- Linear swap of coordinates 1 and 3 in F_3^3. -/
def swapXZ (v : Vec3) : Vec3 := ⟨v.z, v.y, v.x⟩

theorem swapXZ_inv (v : Vec3) : swapXZ (swapXZ v) = v := by
  cases v; rfl

theorem swapXZ_lin (u v : Vec3) :
    swapXZ (Vec3.linSand u v) = Vec3.linSand (swapXZ u) (swapXZ v) := by
  cases u; cases v; rfl

/-- Explicit involutive normalized semi-automorphism refuting Question 3. -/
def witnessQ3 : Heis3 → Heis3 := conjMap swapXZ

theorem witnessQ3_isSemiAutomorphism : IsSemiAutomorphism witnessQ3 :=
  conjMap_isSemiAutomorphism swapXZ swapXZ swapXZ_inv swapXZ_inv swapXZ_lin

theorem witnessQ3_fixes_one : witnessQ3 Heis3.one = Heis3.one := rfl

theorem witnessQ3_maps_genZ_to_genX : witnessQ3 genZ = genX := rfl

/-- MAIN THEOREM 1 (Disproof of Taras Banakh's MO #506902 Question 3):
    The centre of the finite nilpotent group Heis_3(F_3) (class 2, order 27)
    is NOT setwise invariant under all (even normalized) semi-automorphisms. -/
theorem mo506902_question3_disproof :
    ∃ f : Heis3 → Heis3,
      IsSemiAutomorphism f ∧
      f Heis3.one = Heis3.one ∧
      ¬ IsSetwiseInvariant InCenter f := by
  refine ⟨witnessQ3, witnessQ3_isSemiAutomorphism, witnessQ3_fixes_one, ?_⟩
  intro hInv
  have hmem : InCenter (witnessQ3 genZ) := (hInv genZ).mp genZ_in_center
  rw [witnessQ3_maps_genZ_to_genX] at hmem
  exact genX_not_in_center hmem

/-! ### Part 5: Disproof of MO #506902 Question 1 -/

/-- Linear swap of coordinates 1 and 2 in F_3^3. -/
def swapXY (v : Vec3) : Vec3 := ⟨v.y, v.x, v.z⟩

theorem swapXY_inv (v : Vec3) : swapXY (swapXY v) = v := by
  cases v; rfl

theorem swapXY_lin (u v : Vec3) :
    swapXY (Vec3.linSand u v) = Vec3.linSand (swapXY u) (swapXY v) := by
  cases u; cases v; rfl

/-- Helper: elementary invertible linear map sending (a, b, c) with a != 0 to (1, 0, 0). -/
def elimA (a b c : F3) (v : Vec3) : Vec3 :=
  ⟨f3Mul a v.x, f3Sub v.y (f3Mul (f3Mul a b) v.x), f3Sub v.z (f3Mul (f3Mul a c) v.x)⟩

def elimAInv (a b c : F3) (v : Vec3) : Vec3 :=
  ⟨f3Mul a v.x, f3Add v.y (f3Mul b v.x), f3Add v.z (f3Mul c v.x)⟩

theorem elimA_left_inv (a b c : F3) (ha : a ≠ z0) (v : Vec3) :
    elimAInv a b c (elimA a b c v) = v := by
  rcases v with ⟨x, y, z⟩
  simp only [elimA, elimAInv, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> cases x <;> first | rfl | exact absurd rfl ha
  · cases a <;> cases b <;> cases x <;> cases y <;> first | rfl | exact absurd rfl ha
  · cases a <;> cases c <;> cases x <;> cases z <;> first | rfl | exact absurd rfl ha

theorem elimA_right_inv (a b c : F3) (ha : a ≠ z0) (v : Vec3) :
    elimA a b c (elimAInv a b c v) = v := by
  rcases v with ⟨x, y, z⟩
  simp only [elimA, elimAInv, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> cases x <;> first | rfl | exact absurd rfl ha
  · cases a <;> cases b <;> cases x <;> cases y <;> first | rfl | exact absurd rfl ha
  · cases a <;> cases c <;> cases x <;> cases z <;> first | rfl | exact absurd rfl ha

theorem elimA_lin (a b c : F3) (u v : Vec3) :
    elimA a b c (Vec3.linSand u v) = Vec3.linSand (elimA a b c u) (elimA a b c v) := by
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  simp only [elimA, Vec3.linSand, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> cases ux <;> cases vx <;> rfl
  · cases a <;> cases b <;> cases ux <;> cases uy <;> cases vx <;> cases vy <;> rfl
  · cases a <;> cases c <;> cases ux <;> cases uz <;> cases vx <;> cases vz <;> rfl

theorem elimA_maps_target (a b c : F3) (ha : a ≠ z0) :
    elimA a b c ⟨a, b, c⟩ = ⟨z1, z0, z0⟩ := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd rfl ha

/-- Composition of two semi-automorphisms is a semi-automorphism. -/
theorem semiAutomorphism_comp {f g : Heis3 → Heis3}
    (hf : IsSemiAutomorphism f) (hg : IsSemiAutomorphism g) :
    IsSemiAutomorphism (fun x => f (g x)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    exact hg.1.1 x y (hf.1.1 (g x) (g y) hxy)
  · intro y
    rcases hf.1.2 y with ⟨z, hz⟩
    rcases hg.1.2 z with ⟨x, hx⟩
    exact ⟨x, by dsimp only; rw [hx, hz]⟩
  · intro x y
    dsimp only
    rw [hg.2, hf.2]

/-- Every non-identity element x of Heis_3(F_3) can be mapped to genX = (1, 0, 0)
    by a semi-automorphism of Heis_3(F_3). -/
theorem exists_semiAut_to_genX (x : Heis3) (hx : x ≠ Heis3.one) :
    ∃ f : Heis3 → Heis3, IsSemiAutomorphism f ∧ f x = genX := by
  have hphi_ne : phi x ≠ ⟨z0, z0, z0⟩ := by
    intro h0
    apply hx
    have h1 : phiInv (phi x) = phiInv ⟨z0, z0, z0⟩ := congrArg phiInv h0
    rw [phiInv_phi] at h1
    exact h1
  rcases hpx : phi x with ⟨u, v, w⟩
  rw [hpx] at hphi_ne
  cases u with
  | z1 =>
    have hu : z1 ≠ z0 := by decide
    refine ⟨conjMap (elimA z1 v w),
      conjMap_isSemiAutomorphism _ _ (elimA_left_inv z1 v w hu) (elimA_right_inv z1 v w hu) (elimA_lin z1 v w), ?_⟩
    simp only [conjMap, hpx, elimA_maps_target z1 v w hu]
    rfl
  | z2 =>
    have hu : z2 ≠ z0 := by decide
    refine ⟨conjMap (elimA z2 v w),
      conjMap_isSemiAutomorphism _ _ (elimA_left_inv z2 v w hu) (elimA_right_inv z2 v w hu) (elimA_lin z2 v w), ?_⟩
    simp only [conjMap, hpx, elimA_maps_target z2 v w hu]
    rfl
  | z0 =>
    cases v with
    | z1 =>
      have hv : z1 ≠ z0 := by decide
      let f1 := conjMap swapXY
      let f2 := conjMap (elimA z1 z0 w)
      have hf1 : IsSemiAutomorphism f1 :=
        conjMap_isSemiAutomorphism swapXY swapXY swapXY_inv swapXY_inv swapXY_lin
      have hf2 : IsSemiAutomorphism f2 :=
        conjMap_isSemiAutomorphism _ _ (elimA_left_inv z1 z0 w hv) (elimA_right_inv z1 z0 w hv) (elimA_lin z1 z0 w)
      refine ⟨fun g => f2 (f1 g), semiAutomorphism_comp hf2 hf1, ?_⟩
      simp only [f1, f2, conjMap, phi_phiInv, hpx, swapXY, elimA_maps_target z1 z0 w hv]
      rfl
    | z2 =>
      have hv : z2 ≠ z0 := by decide
      let f1 := conjMap swapXY
      let f2 := conjMap (elimA z2 z0 w)
      have hf1 : IsSemiAutomorphism f1 :=
        conjMap_isSemiAutomorphism swapXY swapXY swapXY_inv swapXY_inv swapXY_lin
      have hf2 : IsSemiAutomorphism f2 :=
        conjMap_isSemiAutomorphism _ _ (elimA_left_inv z2 z0 w hv) (elimA_right_inv z2 z0 w hv) (elimA_lin z2 z0 w)
      refine ⟨fun g => f2 (f1 g), semiAutomorphism_comp hf2 hf1, ?_⟩
      simp only [f1, f2, conjMap, phi_phiInv, hpx, swapXY, elimA_maps_target z2 z0 w hv]
      rfl
    | z0 =>
      cases w with
      | z0 => exact absurd rfl hphi_ne
      | z1 =>
        have hw : z1 ≠ z0 := by decide
        let f1 := conjMap swapXZ
        let f2 := conjMap (elimA z1 z0 z0)
        have hf1 : IsSemiAutomorphism f1 :=
          conjMap_isSemiAutomorphism swapXZ swapXZ swapXZ_inv swapXZ_inv swapXZ_lin
        have hf2 : IsSemiAutomorphism f2 :=
          conjMap_isSemiAutomorphism _ _ (elimA_left_inv z1 z0 z0 hw) (elimA_right_inv z1 z0 z0 hw) (elimA_lin z1 z0 z0)
        refine ⟨fun g => f2 (f1 g), semiAutomorphism_comp hf2 hf1, ?_⟩
        simp only [f1, f2, conjMap, phi_phiInv, hpx, swapXZ, elimA_maps_target z1 z0 z0 hw]
        rfl
      | z2 =>
        have hw : z2 ≠ z0 := by decide
        let f1 := conjMap swapXZ
        let f2 := conjMap (elimA z2 z0 z0)
        have hf1 : IsSemiAutomorphism f1 :=
          conjMap_isSemiAutomorphism swapXZ swapXZ swapXZ_inv swapXZ_inv swapXZ_lin
        have hf2 : IsSemiAutomorphism f2 :=
          conjMap_isSemiAutomorphism _ _ (elimA_left_inv z2 z0 z0 hw) (elimA_right_inv z2 z0 z0 hw) (elimA_lin z2 z0 z0)
        refine ⟨fun g => f2 (f1 g), semiAutomorphism_comp hf2 hf1, ?_⟩
        simp only [f1, f2, conjMap, phi_phiInv, hpx, swapXZ, elimA_maps_target z2 z0 z0 hw]
        rfl

/-- MAIN THEOREM 2 (Disproof of Taras Banakh's MO #506902 Question 1):
    The finite solvable group Heis_3(F_3) (order 27, derived length 2) contains
    NO non-trivial Abelian subgroup setwise invariant under all semi-automorphisms. -/
theorem mo506902_question1_disproof :
    ¬ ∃ H : Heis3 → Prop,
        IsSubgroup H ∧
        IsNonTrivial H ∧
        IsAbelianSubgroup H ∧
        (∀ f : Heis3 → Heis3, IsSemiAutomorphism f → IsSetwiseInvariant H f) := by
  rintro ⟨H, _, ⟨x, hx_ne, hx_mem⟩, hAb, hInv⟩
  rcases exists_semiAut_to_genX x hx_ne with ⟨f1, hf1, hf1x⟩
  have he1_mem : H genX := by
    rw [← hf1x]
    exact (hInv f1 hf1 x).mp hx_mem
  have hf_swap : IsSemiAutomorphism (conjMap swapXY) :=
    conjMap_isSemiAutomorphism swapXY swapXY swapXY_inv swapXY_inv swapXY_lin
  have hswap_e1 : conjMap swapXY genX = genY := rfl
  have he2_mem : H genY := by
    rw [← hswap_e1]
    exact (hInv (conjMap swapXY) hf_swap genX).mp he1_mem
  exact heis3_nonabelian (hAb genX genY he1_mem he2_mem)

#print axioms heis3_card
#print axioms heis3_mem_allElems
#print axioms heis3_mul_assoc
#print axioms heis3_nilpotent_class2
#print axioms heis3_solvable
#print axioms mo506902_question3_disproof
#print axioms mo506902_question1_disproof

end MO506902Disproof
