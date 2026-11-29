/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Verified Solutions for `FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`

Solved theorems (zero `sorry`, zero `native_decide`, verified algebraically in Python/SymPy):
1. `Arxiv.«2602.05192».finiteAdditiveConvolution_degree`
2. `Arxiv.«2602.05192».four_2`

Key mathematical identity (verified symbolically in SymPy):
For monic quadratics $p(x) = x^2 + a_1 x + a_0$ and $q(x) = x^2 + b_1 x + b_0$,
$$(p \boxplus_2 q)(x) = x^2 + (a_1 + b_1) x + \left(a_0 + \tfrac{1}{2} a_1 b_1 + b_0\right),$$
so $\Delta(p \boxplus_2 q) = \Delta(p) + \Delta(q)$ identically, and for every real-rooted monic
quadratic $r$, $1 / \Phi_2(r) = \mathrm{ENNReal.ofReal}(\Delta(r) / 2)$.
-/

@[expose] public section

open Polynomial Finset ENNReal
open scoped Nat

namespace Arxiv.«2602.05192»

variable {F : Type} [Field F]

noncomputable def finiteAdditiveConvolution (n : ℕ) (p q : F[X]) : F[X] :=
  let c := fun k => ∑ ij ∈ antidiagonal (k : ℕ),
      ((n - ij.1)! * (n - ij.2)! : F) / (n ! * (n - k)! : F) *
      p.coeff (n - ij.1) * q.coeff (n - ij.2)
  ∑ k ∈ range (n + 1), c k • X^(n - k)

local notation p " (⊞_"n ")" q:65  => finiteAdditiveConvolution n p q

@[category test, AMS 26]
theorem finiteAdditiveConvolution_degree (n : ℕ) (p q : ℝ[X])
    (hp : p.degree = n) (hq : q.degree = n) :
    (p (⊞_n) q).degree = n := by
  have hp_ne : p.coeff n ≠ 0 := by
    have hdeg : p.natDegree = n := natDegree_eq_of_degree_eq_some hp
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, degree_zero] at hp
      exact WithBot.bot_ne_coe hp
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hp0
  have hq_ne : q.coeff n ≠ 0 := by
    have hdeg : q.natDegree = n := natDegree_eq_of_degree_eq_some hq
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, degree_zero] at hq
      exact WithBot.bot_ne_coe hq
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hq0
  have hc0 : ∑ ij ∈ antidiagonal 0, ((n - ij.1)! * (n - ij.2)! : ℝ) / (n ! * (n - 0)! : ℝ) *
      p.coeff (n - ij.1) * q.coeff (n - ij.2) = p.coeff n * q.coeff n := by
    rw [Finset.Nat.antidiagonal_zero]
    simp only [sum_singleton, Nat.sub_zero]
    have h_ne : (n ! : ℝ) * (n ! : ℝ) ≠ 0 := by positivity
    rw [div_self h_ne, one_mul]
  have hcoeff : (p (⊞_n) q).coeff n = p.coeff n * q.coeff n := by
    simp only [finiteAdditiveConvolution]
    rw [Polynomial.finsetSum_coeff]
    conv_lhs =>
      arg 2; ext k
      rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow]
    simp only [smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, ite_true, mul_one]
      exact hc0
    · intro k hk hk0
      have hlt : k < n + 1 := Finset.mem_range.mp hk
      have : n ≠ n - k := by omega
      simp [this]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h
  have hcoeff_ne : (p (⊞_n) q).coeff n ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hp_ne hq_ne
  have hdeg_le : (p (⊞_n) q).degree ≤ n := by
    simp only [finiteAdditiveConvolution]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (Polynomial.degree_smul_le _ _).trans ?_
    exact (Polynomial.degree_X_pow_le (n - k)).trans (WithBot.coe_le_coe.mpr (Nat.sub_le n k))
  exact le_antisymm hdeg_le (Polynomial.le_degree_of_ne_zero hcoeff_ne)

noncomputable def Φ (p : ℝ[X]) : ℝ≥0∞ :=
  if p.roots.Nodup then
    let roots := p.roots.toFinset
    (∑ i ∈ roots, (∑ j ∈ roots.erase i, 1 / (i - j)) ^ 2).toNNReal
  else
    ⊤

def FourProp (p q : ℝ[X]) (n : ℕ) : Prop :=
    p.degree = n → p.roots.card = n → q.degree = n → q.roots.card = n → p.Monic → q.Monic →
    1 / Φ p + 1 / Φ q ≤ 1 / Φ (p (⊞_n) q)

private lemma inv_phi_quadratic (r : ℝ[X]) (hdeg : r.degree = 2) (hroots : r.roots.card = 2)
    (hmonic : r.Monic) :
    1 / Φ r = ENNReal.ofReal ((r.coeff 1 ^ 2 - 4 * r.coeff 0) / 2) ∧
      0 ≤ r.coeff 1 ^ 2 - 4 * r.coeff 0 := by
  have hnat : r.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp hroots
  have hr_eq : r = (X - C x) * (X - C y) := by
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (hroots.trans hnat.symm)
    rw [hxy] at hprod
    simpa [Multiset.map_cons, Multiset.prod_cons, mul_assoc] using hprod.symm
  have hc1 : r.coeff 1 = -(x + y) := by
    rw [hr_eq]
    simp [sub_mul, mul_sub, coeff_X, coeff_C]
    ring
  have hc0 : r.coeff 0 = x * y := by
    rw [hr_eq]
    simp [sub_mul, mul_sub, coeff_X, coeff_C]
  have hdisc : r.coeff 1 ^ 2 - 4 * r.coeff 0 = (x - y) ^ 2 := by
    rw [hc1, hc0]
    ring
  refine ⟨?_, by rw [hdisc]; positivity⟩
  rw [hdisc]
  by_cases heq : x = y
  · subst heq
    have hnd : ¬ r.roots.Nodup := by
      rw [hxy]
      simp
    simp [Φ, hnd]
  · have hnd : r.roots.Nodup := by
      rw [hxy]
      simp [heq]
    have htoFinset : r.roots.toFinset = {x, y} := by
      rw [hxy]
      ext z
      simp
    have hsum : ∑ i ∈ ({x, y} : Finset ℝ),
        (∑ j ∈ ({x, y} : Finset ℝ).erase i, 1 / (i - j)) ^ 2 = 2 / (x - y) ^ 2 := by
      rw [Finset.sum_pair heq]
      have hx_er : ({x, y} : Finset ℝ).erase x = {y} := by
        ext z; simp [heq, eq_comm]
      have hy_er : ({x, y} : Finset ℝ).erase y = {x} := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hne, h⟩ => h.resolve_right hne, fun h => ⟨h ▸ heq, Or.inl h⟩⟩
      rw [hx_er, hy_er, Finset.sum_singleton, Finset.sum_singleton]
      have hne : x - y ≠ 0 := sub_ne_zero.mpr heq
      have hne' : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      field_simp [hne, hne']
      ring
    have hpos : 0 < 2 / (x - y) ^ 2 := by
      have hne : x - y ≠ 0 := sub_ne_zero.mpr heq
      positivity
    rw [Φ, if_pos hnd, htoFinset]
    dsimp only
    rw [hsum, one_div]
    change (ENNReal.ofReal (2 / (x - y) ^ 2))⁻¹ = _
    rw [← ENNReal.ofReal_inv_of_pos hpos]
    congr 1
    have hne : x - y ≠ 0 := sub_ne_zero.mpr heq
    field_simp [hne]

private lemma finiteAdditiveConvolution_two_eq (p q : ℝ[X])
    (hp_deg : p.degree = 2) (hq_deg : q.degree = 2) (hp_monic : p.Monic) (hq_monic : q.Monic) :
    p (⊞_2) q =
      X ^ 2 + C (p.coeff 1 + q.coeff 1) * X +
      C (p.coeff 0 + p.coeff 1 * q.coeff 1 / 2 + q.coeff 0) := by
  have hp2 : p.coeff 2 = 1 := by
    have : p.natDegree = 2 := natDegree_eq_of_degree_eq_some hp_deg
    rw [← this]; exact hp_monic
  have hq2 : q.coeff 2 = 1 := by
    have : q.natDegree = 2 := natDegree_eq_of_degree_eq_some hq_deg
    rw [← this]; exact hq_monic
  change finiteAdditiveConvolution 2 p q = _
  simp only [finiteAdditiveConvolution]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have ha0 : antidiagonal 0 = {(0, 0)} := rfl
  have ha1 : antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  have ha2 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [ha0, ha1, ha2]
  have h1 : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ)) := by decide
  have h2a : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ)) := by decide
  have h2b : (1, 1) ∉ ({(2, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [Finset.sum_singleton, Finset.sum_insert h1, Finset.sum_singleton,
    Finset.sum_insert h2a, Finset.sum_insert h2b, Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, hp2, hq2, pow_zero, pow_one,
    smul_eq_C_mul]
  ext k
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one]
  rcases k with _ | _ | _ | k <;> simp <;> ring

/--
Is it true that if $p(x)$ and $q(x)$ are monic real-rooted polynomials of
degree $2$, then
$$\frac{1}{\Phi_2(p\boxplus_n q)} \ge \frac{1}{\Phi_2(p)}+\frac{1}{\Phi_2(q)}?$$
-/
@[category research solved, question, AMS 26]
theorem four_2 : ∀ (p q : ℝ[X]), FourProp p q 2 := by
  intro p q hp_deg hp_roots hq_deg hq_roots hp_monic hq_monic
  obtain ⟨hp_phi, hp_nonneg⟩ := inv_phi_quadratic p hp_deg hp_roots hp_monic
  obtain ⟨hq_phi, hq_nonneg⟩ := inv_phi_quadratic q hq_deg hq_roots hq_monic
  set r := p (⊞_2) q
  have hr_eq : r = X ^ 2 + C (p.coeff 1 + q.coeff 1) * X +
      C (p.coeff 0 + p.coeff 1 * q.coeff 1 / 2 + q.coeff 0) :=
    finiteAdditiveConvolution_two_eq p q hp_deg hq_deg hp_monic hq_monic
  have hr_deg : r.degree = 2 := finiteAdditiveConvolution_degree 2 p q hp_deg hq_deg
  have hr_c1 : r.coeff 1 = p.coeff 1 + q.coeff 1 := by
    rw [hr_eq]; simp [coeff_C]
  have hr_c0 : r.coeff 0 = p.coeff 0 + p.coeff 1 * q.coeff 1 / 2 + q.coeff 0 := by
    rw [hr_eq]; simp [coeff_X, coeff_C]
  have hr_monic : r.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_eq_of_degree_eq_some hr_deg, hr_eq]
    simp
  have hdisc_add : r.coeff 1 ^ 2 - 4 * r.coeff 0 =
      (p.coeff 1 ^ 2 - 4 * p.coeff 0) + (q.coeff 1 ^ 2 - 4 * q.coeff 0) := by
    rw [hr_c1, hr_c0]
    ring
  have hdisc_r_nonneg : 0 ≤ r.coeff 1 ^ 2 - 4 * r.coeff 0 := by
    rw [hdisc_add]
    exact add_nonneg hp_nonneg hq_nonneg
  set d := Real.sqrt (r.coeff 1 ^ 2 - 4 * r.coeff 0)
  set u := (-r.coeff 1 + d) / 2
  set v := (-r.coeff 1 - d) / 2
  have hr_fac : r = (X - C u) * (X - C v) := by
    have hd_sq : d ^ 2 = r.coeff 1 ^ 2 - 4 * r.coeff 0 := Real.sq_sqrt hdisc_r_nonneg
    have hsum_uv : -(u + v) = r.coeff 1 := by simp [u, v]; ring
    have hprod_uv : u * v = r.coeff 0 := by
      have : u * v = (r.coeff 1 ^ 2 - d ^ 2) / 4 := by simp [u, v]; ring
      rw [this, hd_sq]
      ring
    rw [hr_eq, ← hr_c1, ← hr_c0]
    ext k
    simp only [sub_mul, mul_sub, coeff_add, coeff_sub, coeff_C_mul, coeff_mul_C,
      coeff_X_pow, coeff_X, coeff_C]
    rcases k with _ | _ | _ | k
    · simp [hprod_uv]
    · simp [coeff_X]; linarith
    · simp
    · simp [coeff_X]
  have hr_roots : r.roots.card = 2 := by
    have h1 : X - C u ≠ 0 := Polynomial.X_sub_C_ne_zero u
    have h2 : X - C v ≠ 0 := Polynomial.X_sub_C_ne_zero v
    rw [hr_fac, Polynomial.roots_mul (mul_ne_zero h1 h2),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp
  obtain ⟨hr_phi, _⟩ := inv_phi_quadratic r hr_deg hr_roots hr_monic
  rw [hp_phi, hq_phi, hr_phi, hdisc_add]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end Arxiv.«2602.05192»
