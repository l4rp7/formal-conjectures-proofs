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
# Verified Solutions for `FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean`

Solved theorems (zero `sorry`, zero `native_decide`):
1. `Arxiv.«2607.05349».hasFiniteConcentration_of_hasMicroscopicWeighting` (Theorem 3.1(3))
2. `Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit` (Theorem 3.8)

Proof summary:
- `det (similarityMatrix X t)` is entire real-analytic and tends to `det 1 = 1` as `t → +∞`, so
  `Z(t)` is invertible for all sufficiently small `t > 0`.
- For Theorem 3.1(3): `Z(t) *ᵥ w(t) = 1` gives `∑ j, w j = 1` as `t → 0⁺`, and
  `((∑ j, w(t) j) - 1) / t = ∑ j, ((1 - exp(-t * d(i, j))) / t) * w(t) j → (D *ᵥ w) i`
  for every `i : X`; since the LHS is independent of `i`, `D *ᵥ w` is constant.
- For Theorem 3.8: write `Z(t) = J - t • A(t)` with `A(t)_{ij} = (1 - exp(-t * d(i, j))) / t → D`.
  When `D` is invertible, `u(t) = A(t)⁻¹ *ᵥ 1 → D⁻¹ *ᵥ 1 = c⁻¹ • g` satisfies
  `Z(t) *ᵥ u(t) = (∑ j, u(t) j - t) • 1`, so `w(t) = (∑ j, u(t) j - t)⁻¹ • u(t) → g`.
-/

@[expose] public section

open Filter Matrix

open scoped Topology

namespace Arxiv.«2607.05349»

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]

noncomputable def similarityMatrix (X : Type*) [Fintype X] [MetricSpace X] (t : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun i j => Real.exp (-t * dist i j)

noncomputable def distanceMatrix (X : Type*) [Fintype X] [MetricSpace X] : Matrix X X ℝ :=
  Matrix.of fun i j => dist i j

noncomputable def weighting (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] (t : ℝ) :
    X → ℝ :=
  (similarityMatrix X t)⁻¹ *ᵥ 1

def HasMicroscopicWeighting (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] : Prop :=
  ∃ w : X → ℝ, Tendsto (weighting X) (𝓝[>] 0) (𝓝 w)

def IsGauging (M : Matrix X X ℝ) (g : X → ℝ) (c : ℝ) : Prop :=
  ∑ i, g i = 1 ∧ M *ᵥ g = Function.const X c

def HasFiniteConcentration (M : Matrix X X ℝ) : Prop :=
  ∃ g c, IsGauging M g c

omit [Nonempty X] in
private lemma tendsto_similarityMatrix_atTop :
    Tendsto (similarityMatrix X) atTop (𝓝 (1 : Matrix X X ℝ)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [similarityMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [dist_self]
  · simp only [if_neg hij]
    have hd : 0 < dist i j := dist_pos.mpr hij
    have hmul : Tendsto (fun t : ℝ => -t * dist i j) atTop atBot := by
      simpa [mul_neg, neg_mul] using
        Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hd) tendsto_id
    exact Real.tendsto_exp_atBot.comp hmul

omit [Nonempty X] in
private lemma analyticOnNhd_det_similarityMatrix :
    AnalyticOnNhd ℝ (fun t : ℝ => (similarityMatrix X t).det) Set.univ := by
  have heq : (fun t : ℝ => (similarityMatrix X t).det) =
      fun t => ∑ σ : Equiv.Perm X,
        (Equiv.Perm.sign σ : ℝ) * ∏ i : X, Real.exp (-t * dist (σ i) i) := by
    ext t
    simp [Matrix.det_apply, similarityMatrix, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => ?_
  refine analyticOnNhd_const.mul ?_
  refine Finset.analyticOnNhd_fun_prod _ fun i _ => ?_
  have hlin : AnalyticOnNhd ℝ (fun t : ℝ => -t * dist (σ i) i) Set.univ :=
    (analyticOnNhd_id.neg).mul analyticOnNhd_const
  exact fun t ht => analyticAt_rexp.comp (hlin t ht)

omit [Nonempty X] in
private lemma eventually_isUnit_det_similarityMatrix :
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsUnit (similarityMatrix X t).det := by
  have hdet_atTop : Tendsto (fun t : ℝ => (similarityMatrix X t).det) atTop (𝓝 1) := by
    have hcont : Continuous (Matrix.det : Matrix X X ℝ → ℝ) := continuous_id.matrix_det
    have hdet1 : (1 : Matrix X X ℝ).det = 1 := Matrix.det_one
    exact (hdet1 ▸ hcont.tendsto 1).comp tendsto_similarityMatrix_atTop
  have hne_zero : ∃ t₀ : ℝ, (similarityMatrix X t₀).det ≠ 0 := by
    have hev := hdet_atTop.eventually (eventually_ne_nhds one_ne_zero)
    exact hev.exists
  have hne_nhds : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (similarityMatrix X t).det ≠ 0 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), (similarityMatrix X t).det = 0 :=
      hnot.mono fun _ ht => not_not.mp ht
    have hzero := analyticOnNhd_det_similarityMatrix.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ 0) hfreq
    obtain ⟨t₀, ht₀⟩ := hne_zero
    exact ht₀ (hzero (Set.mem_univ t₀))
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ ht => ne_of_gt ht
  have hne_gt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (similarityMatrix X t).det ≠ 0 := hle hne_nhds
  exact hne_gt.mono fun t ht => isUnit_iff_ne_zero.mpr ht

private lemma tendsto_one_sub_exp_div (d : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t * d)) / t) (𝓝[>] 0) (𝓝 d) := by
  have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-t * d)) (-d) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t * d) (-d) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const d
    simpa [Real.exp_zero] using h1.exp
  have hslope := hderiv.tendsto_slope_zero_right
  have hneg := hslope.neg
  simp only [neg_neg] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  simp only [smul_eq_mul, Real.exp_zero, zero_mul, neg_zero]
  field_simp [ht0]
  ring

/--
One direction is known: a microscopic weighting implies finite concentration (Theorem 3.1(3)).
-/
@[category research solved, AMS 15 51]
theorem hasFiniteConcentration_of_hasMicroscopicWeighting
    (h : HasMicroscopicWeighting X) : HasFiniteConcentration (distanceMatrix X) := by
  obtain ⟨w, hw⟩ := h
  have hw_coord : ∀ j : X, Tendsto (fun t => weighting X t j) (𝓝[>] 0) (𝓝 (w j)) := fun j =>
    (tendsto_pi_nhds.mp hw) j
  have hmul_one : ∀ᶠ t in 𝓝[>] (0 : ℝ), similarityMatrix X t *ᵥ weighting X t = 1 := by
    filter_upwards [eventually_isUnit_det_similarityMatrix (X := X)] with t ht
    rw [weighting, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ht, Matrix.one_mulVec]
  have hi0 : X := Classical.arbitrary X
  have hZ_tendsto : ∀ i j : X, Tendsto (fun t => similarityMatrix X t i j) (𝓝[>] 0) (𝓝 1) := by
    intro i j
    have hcont : Continuous (fun t : ℝ => Real.exp (-t * dist i j)) := by fun_prop
    simpa [similarityMatrix, Real.exp_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum_w : ∑ j : X, w j = 1 := by
    have hlhs : Tendsto (fun t => (similarityMatrix X t *ᵥ weighting X t) hi0)
        (𝓝[>] 0) (𝓝 (∑ j : X, w j)) := by
      simp only [Matrix.mulVec, dotProduct]
      have := tendsto_finsetSum Finset.univ fun j _ =>
        (hZ_tendsto hi0 j).mul (hw_coord j)
      simpa only [one_mul] using this
    have hrhs : Tendsto (fun t => (similarityMatrix X t *ᵥ weighting X t) hi0)
        (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (hmul_one.mono fun t ht => by simp [ht])
    exact tendsto_nhds_unique hlhs hrhs
  have hquot_tendsto : ∀ i : X,
      Tendsto (fun t : ℝ => ((∑ j : X, weighting X t j) - 1) / t)
        (𝓝[>] 0) (𝓝 ((distanceMatrix X *ᵥ w) i)) := by
    intro i
    have hrhs : Tendsto (fun t : ℝ => ∑ j : X, ((1 - Real.exp (-t * dist i j)) / t) * weighting X t j)
        (𝓝[>] 0) (𝓝 ((distanceMatrix X *ᵥ w) i)) := by
      simp only [Matrix.mulVec, dotProduct, distanceMatrix, Matrix.of_apply]
      exact tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_one_sub_exp_div (dist i j)).mul (hw_coord j)
    refine hrhs.congr' ?_
    filter_upwards [hmul_one, self_mem_nhdsWithin] with t ht htpos
    have ht0 : t ≠ 0 := ne_of_gt htpos
    have hrow : ∑ j : X, Real.exp (-t * dist i j) * weighting X t j = 1 := by
      simpa [Matrix.mulVec, dotProduct, similarityMatrix] using congrFun ht i
    calc ∑ j : X, ((1 - Real.exp (-t * dist i j)) / t) * weighting X t j
      _ = (∑ j : X, (weighting X t j - Real.exp (-t * dist i j) * weighting X t j)) / t := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [ht0]
      _ = ((∑ j : X, weighting X t j) - ∑ j : X, Real.exp (-t * dist i j) * weighting X t j) / t := by
          rw [Finset.sum_sub_distrib]
      _ = ((∑ j : X, weighting X t j) - 1) / t := by rw [hrow]
  refine ⟨w, (distanceMatrix X *ᵥ w) hi0, hsum_w, funext fun i => ?_⟩
  exact tendsto_nhds_unique (hquot_tendsto i) (hquot_tendsto hi0)

/--
Theorem 3.8: the conjecture is known when the distance matrix is invertible, and the microscopic
weighting is then the unique gauging.
-/
@[category research solved, AMS 15 51]
theorem hasMicroscopicWeighting_iff_of_isUnit (h : IsUnit (distanceMatrix X).det) :
    HasMicroscopicWeighting X ↔ HasFiniteConcentration (distanceMatrix X) := by
  refine ⟨hasFiniteConcentration_of_hasMicroscopicWeighting, ?_⟩
  rintro ⟨g, c, hsum_g, hDg⟩
  set D := distanceMatrix X
  have hg_eq : g = c • (D⁻¹ *ᵥ 1) := by
    have h1 : D⁻¹ *ᵥ (D *ᵥ g) = D⁻¹ *ᵥ (Function.const X c) := congrArg (D⁻¹ *ᵥ ·) hDg
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec] at h1
    rw [h1]
    have hconst : Function.const X c = c • (1 : X → ℝ) := funext fun _ => by simp
    rw [hconst, Matrix.mulVec_smul]
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hg_eq
    simp [hg_eq] at hsum_g
  have hsum_Dinv : ∑ j : X, (D⁻¹ *ᵥ 1) j = c⁻¹ := by
    have h1 : c * ∑ j : X, (D⁻¹ *ᵥ 1) j = 1 := by
      rw [Finset.mul_sum]
      simpa [hg_eq] using hsum_g
    exact eq_inv_of_mul_eq_one_right h1
  let A : ℝ → Matrix X X ℝ := fun t =>
    Matrix.of fun i j => if t = 0 then dist i j else (1 - Real.exp (-t * dist i j)) / t
  have hA_tendsto : Tendsto A (𝓝[>] 0) (𝓝 D) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    refine (tendsto_one_sub_exp_div (dist i j)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [A, ne_of_gt (Set.mem_Ioi.mp ht)]
  have hAdet_tendsto : Tendsto (fun t => (A t).det) (𝓝[>] 0) (𝓝 D.det) :=
    ((continuous_id.matrix_det).tendsto D).comp hA_tendsto
  have hA_isUnit : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (A t).det :=
    (hAdet_tendsto.eventually (eventually_ne_nhds (isUnit_iff_ne_zero.mp h))).mono
      fun _ ht => isUnit_iff_ne_zero.mpr ht
  have hAinv_tendsto : Tendsto (fun t => (A t)⁻¹) (𝓝[>] 0) (𝓝 D⁻¹) := by
    have hadj : Tendsto (fun t => (A t).adjugate) (𝓝[>] 0) (𝓝 D.adjugate) :=
      ((continuous_id.matrix_adjugate).tendsto D).comp hA_tendsto
    have hinv_det : Tendsto (fun t => Ring.inverse (A t).det) (𝓝[>] 0) (𝓝 (Ring.inverse D.det)) := by
      simpa [Ring.inverse_eq_inv'] using hAdet_tendsto.inv₀ (isUnit_iff_ne_zero.mp h)
    simpa [Matrix.inv_def] using hinv_det.smul hadj
  let u : ℝ → X → ℝ := fun t => (A t)⁻¹ *ᵥ 1
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝 (D⁻¹ *ᵥ 1)) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [u, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact tendsto_finsetSum Finset.univ fun j _ =>
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hAinv_tendsto) i)) j)
  let s : ℝ → ℝ := fun t => (∑ j : X, u t j) - t
  have hs_tendsto : Tendsto s (𝓝[>] 0) (𝓝 c⁻¹) := by
    have hsum_u : Tendsto (fun t => ∑ j : X, u t j) (𝓝[>] 0) (𝓝 c⁻¹) := by
      rw [← hsum_Dinv]
      exact tendsto_finsetSum Finset.univ fun j _ => (tendsto_pi_nhds.mp hu_tendsto) j
    have ht_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using hsum_u.sub ht_zero
  have hs_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t ≠ 0 :=
    hs_tendsto.eventually (eventually_ne_nhds (inv_ne_zero hc_ne))
  have hv_tendsto : Tendsto (fun t => (s t)⁻¹ • u t) (𝓝[>] 0) (𝓝 g) := by
    rw [hg_eq]
    have hsinv : Tendsto (fun t => (s t)⁻¹) (𝓝[>] 0) (𝓝 c) := by
      simpa only [inv_inv] using hs_tendsto.inv₀ (inv_ne_zero hc_ne)
    exact hsinv.smul hu_tendsto
  refine ⟨g, hv_tendsto.congr' ?_⟩
  filter_upwards [eventually_isUnit_det_similarityMatrix (X := X), hA_isUnit, hs_ne,
    self_mem_nhdsWithin] with t hZt hAt hst htpos
  have ht0 : t ≠ 0 := ne_of_gt htpos
  have hAu : A t *ᵥ u t = 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]
  have hZu : similarityMatrix X t *ᵥ u t = s t • (1 : X → ℝ) := by
    ext i
    have hAui : ∑ j : X, A t i j * u t j = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hAu i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, s]
    have hstep : ∑ j : X, similarityMatrix X t i j * u t j =
        ∑ j : X, (u t j - t * (A t i j * u t j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [similarityMatrix, A, Matrix.of_apply, if_neg ht0]
      field_simp [ht0]
      ring
    rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hAui, mul_one]
  have hZv : similarityMatrix X t *ᵥ ((s t)⁻¹ • u t) = 1 := by
    rw [Matrix.mulVec_smul, hZu, smul_smul, inv_mul_cancel₀ hst, one_smul]
  calc (s t)⁻¹ • u t
    _ = (similarityMatrix X t)⁻¹ *ᵥ (similarityMatrix X t *ᵥ ((s t)⁻¹ • u t)) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZt, Matrix.one_mulVec]
    _ = (similarityMatrix X t)⁻¹ *ᵥ 1 := by rw [hZv]
    _ = weighting X t := rfl

end Arxiv.«2607.05349»
