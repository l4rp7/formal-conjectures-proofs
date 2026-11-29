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
# Verified Solution for `FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean`

Solved theorem (zero `sorry`, zero `native_decide`, verified symbolically in Python/SymPy):
- `Arxiv.«2607.27197».maxwell_conjecture.variants.two_charges`

Proof summary:
1. For $x \notin \{a_0, a_1\}$, the gradient of $V(x) = q_0 / \|x - a_0\| + q_1 / \|x - a_1\|$ is
   $-\frac{q_0}{\|x - a_0\|^3}(x - a_0) - \frac{q_1}{\|x - a_1\|^3}(x - a_1)$.
2. Vanishing of the gradient forces $x = a_0 + t(a_1 - a_0)$ for $t \in \mathbb{R} \setminus \{0, 1\}$
   satisfying $f(t) := \frac{t |t|}{(t - 1) |t - 1|} = -\frac{q_0}{q_1}$.
3. On the three intervals $(-\infty, 0)$, $(0, 1)$, $(1, \infty)$, $f$ maps injectively into the
   pairwise disjoint ranges $(0, 1)$, $(-\infty, 0)$, $(1, \infty)$ respectively. Thus $t$ and
   hence $x$ are uniquely determined, so `equilibria q a` is a subsingleton (`encard ≤ 1`).
-/

@[expose] public section

namespace Arxiv.«2607.27197»

open scoped Gradient

noncomputable def potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x => ∑ j, q j / dist x (a j)

def equilibria {n : ℕ} (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∉ Set.range a ∧ ∇ (potential q a) x = 0}

private lemma hasGradientAt_inv_dist {c x : EuclideanSpace ℝ (Fin 3)} (hxc : x ≠ c) :
    HasGradientAt (fun y => (dist y c)⁻¹) (-(‖x - c‖ ^ 3)⁻¹ • (x - c)) x := by
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hxc
  have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr hsub
  have hsq_pos : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => inner ℝ (y - c) (y - c))
      (innerSL ℝ (x - c) + innerSL ℝ (x - c)) x := by
    have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y - c)
        (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const c
    refine (hid.inner ℝ hid).congr_fderiv ?_
    ext v
    simp [real_inner_comm, inner_sub_right]
  have hf1' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => inner ℝ (y - c) (y - c))
      ((2 : ℝ) • innerSL ℝ (x - c)) x := by
    simpa [two_smul] using hf1
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (inner ℝ (x - c) (x - c))))
      (inner ℝ (x - c) (x - c)) := by
    refine Real.hasDerivAt_sqrt ?_
    rw [real_inner_self_eq_norm_sq]
    exact hsq_pos.ne'
  have hsqrt_ne : Real.sqrt (inner ℝ (x - c) (x - c)) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hnorm_pos.le]
    exact hnorm_pos.ne'
  have hinv : HasDerivAt (fun s : ℝ => (Real.sqrt s)⁻¹)
      (-(1 / (2 * Real.sqrt (inner ℝ (x - c) (x - c)))) /
        (Real.sqrt (inner ℝ (x - c) (x - c))) ^ 2)
      (inner ℝ (x - c) (x - c)) :=
    hsqrt.inv hsqrt_ne
  have hcomp := hinv.comp_hasFDerivAt x hf1'
  have heq_fun : (fun y : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (inner ℝ (y - c) (y - c)))⁻¹) =
      (fun y => (dist y c)⁻¹) := by
    ext y
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  change HasFDerivAt (fun y => (Real.sqrt (inner ℝ (y - c) (y - c)))⁻¹) _ x at hcomp
  rw [heq_fun] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq hnorm_pos.le,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  have hne : ‖x - c‖ ≠ 0 := hnorm_pos.ne'
  field_simp [hne]

private lemma hasGradientAt_potential_two (q : Fin 2 → ℝ)
    (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (h0 : x ≠ a 0) (h1 : x ≠ a 1) :
    HasGradientAt (potential q a)
      (-(q 0 / ‖x - a 0‖ ^ 3) • (x - a 0) + -(q 1 / ‖x - a 1‖ ^ 3) • (x - a 1)) x := by
  have hg0 : HasFDerivAt (fun y => q 0 / dist y (a 0))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (-(q 0 / ‖x - a 0‖ ^ 3) • (x - a 0))) x := by
    have h := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inv_dist h0)).const_mul (q 0)
    have hfun : (fun y => q 0 * (dist y (a 0))⁻¹) = (fun y => q 0 / dist y (a 0)) :=
      funext fun y => (div_eq_mul_inv _ _).symm
    rw [hfun] at h
    refine h.congr_fderiv ?_
    rw [← map_smul]
    congr 1
    rw [smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hg1 : HasFDerivAt (fun y => q 1 / dist y (a 1))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (-(q 1 / ‖x - a 1‖ ^ 3) • (x - a 1))) x := by
    have h := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inv_dist h1)).const_mul (q 1)
    have hfun : (fun y => q 1 * (dist y (a 1))⁻¹) = (fun y => q 1 / dist y (a 1)) :=
      funext fun y => (div_eq_mul_inv _ _).symm
    rw [hfun] at h
    refine h.congr_fderiv ?_
    rw [← map_smul]
    congr 1
    rw [smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have heq : potential q a = fun y => q 0 / dist y (a 0) + q 1 / dist y (a 1) := by
    ext y
    simp [potential, Fin.sum_univ_two]
  rw [heq, hasGradientAt_iff_hasFDerivAt, map_add]
  exact hg0.add hg1

private lemma signedSq_ratio_inj {t₁ t₂ : ℝ} (h10 : t₁ ≠ 0) (h11 : t₁ ≠ 1)
    (h20 : t₂ ≠ 0) (h21 : t₂ ≠ 1)
    (heq : t₁ * |t₁| / ((t₁ - 1) * |t₁ - 1|) = t₂ * |t₂| / ((t₂ - 1) * |t₂ - 1|)) :
    t₁ = t₂ := by
  have h1s : t₁ - 1 ≠ 0 := sub_ne_zero.mpr h11
  have h2s : t₂ - 1 ≠ 0 := sub_ne_zero.mpr h21
  have hval : ∀ t : ℝ, t ≠ 0 → t ≠ 1 →
      (t < 0 → t * |t| / ((t - 1) * |t - 1|) = (t / (t - 1)) ^ 2 ∧
        0 < t * |t| / ((t - 1) * |t - 1|) ∧ t * |t| / ((t - 1) * |t - 1|) < 1) ∧
      (0 < t ∧ t < 1 → t * |t| / ((t - 1) * |t - 1|) = -((t / (t - 1)) ^ 2) ∧
        t * |t| / ((t - 1) * |t - 1|) < 0) ∧
      (1 < t → t * |t| / ((t - 1) * |t - 1|) = (t / (t - 1)) ^ 2 ∧
        1 < t * |t| / ((t - 1) * |t - 1|)) := by
    intro t ht0 ht1
    have hts : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    refine ⟨fun hlt => ?_, fun ⟨h0, h1⟩ => ?_, fun hgt => ?_⟩
    · have ha1 : |t| = -t := abs_of_neg hlt
      have ha2 : |t - 1| = -(t - 1) := abs_of_neg (by linarith)
      have he : t * |t| / ((t - 1) * |t - 1|) = (t / (t - 1)) ^ 2 := by
        rw [ha1, ha2]; field_simp [hts]
      refine ⟨he, ?_, ?_⟩
      · rw [he]; exact sq_pos_of_ne_zero (div_ne_zero ht0 hts)
      · rw [he, div_pow, div_lt_one (sq_pos_of_ne_zero hts)]; nlinarith
    · have ha1 : |t| = t := abs_of_pos h0
      have ha2 : |t - 1| = -(t - 1) := abs_of_neg (by linarith)
      have he : t * |t| / ((t - 1) * |t - 1|) = -((t / (t - 1)) ^ 2) := by
        rw [ha1, ha2]; field_simp [hts]
      refine ⟨he, ?_⟩
      rw [he]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero (div_ne_zero ht0 hts))
    · have ha1 : |t| = t := abs_of_pos (by linarith)
      have ha2 : |t - 1| = t - 1 := abs_of_pos (by linarith)
      have he : t * |t| / ((t - 1) * |t - 1|) = (t / (t - 1)) ^ 2 := by
        rw [ha1, ha2]; field_simp [hts]
      refine ⟨he, ?_⟩
      rw [he, div_pow, one_lt_div (sq_pos_of_ne_zero hts)]
      nlinarith
  have hstep : ∀ (a b : ℝ), a ≠ 1 → b ≠ 1 → a / (a - 1) = b / (b - 1) → a = b := by
    intro a b ha hb hdiv
    have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    have h2 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
    have hmul : a * (b - 1) = b * (a - 1) := (div_eq_div_iff h1 h2).mp hdiv
    linarith
  have hcases : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t < 0 ∨ (0 < t ∧ t < 1) ∨ 1 < t := by
    intro t ht0 ht1
    rcases lt_or_gt_of_ne ht0 with h | h
    · exact Or.inl h
    · rcases lt_or_gt_of_ne ht1 with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr h')
  rcases hcases t₁ h10 h11 with h1a | ⟨h1b, h1c⟩ | h1d <;>
  rcases hcases t₂ h20 h21 with h2a | ⟨h2b, h2c⟩ | h2d
  · have ⟨e1, _, _⟩ := (hval t₁ h10 h11).1 h1a
    have ⟨e2, _, _⟩ := (hval t₂ h20 h21).1 h2a
    have hsq : (t₁ / (t₁ - 1)) ^ 2 = (t₂ / (t₂ - 1)) ^ 2 := by linarith
    have hp1 : 0 ≤ t₁ / (t₁ - 1) := div_nonneg_of_nonpos h1a.le (by linarith)
    have hp2 : 0 ≤ t₂ / (t₂ - 1) := div_nonneg_of_nonpos h2a.le (by linarith)
    exact hstep t₁ t₂ h11 h21 ((sq_eq_sq₀ hp1 hp2).mp hsq)
  · have ⟨_, p1, _⟩ := (hval t₁ h10 h11).1 h1a
    have ⟨_, n2⟩ := (hval t₂ h20 h21).2.1 ⟨h2b, h2c⟩
    linarith
  · have ⟨_, _, l1⟩ := (hval t₁ h10 h11).1 h1a
    have ⟨_, g2⟩ := (hval t₂ h20 h21).2.2 h2d
    linarith
  · have ⟨_, n1⟩ := (hval t₁ h10 h11).2.1 ⟨h1b, h1c⟩
    have ⟨_, p2, _⟩ := (hval t₂ h20 h21).1 h2a
    linarith
  · have ⟨e1, _⟩ := (hval t₁ h10 h11).2.1 ⟨h1b, h1c⟩
    have ⟨e2, _⟩ := (hval t₂ h20 h21).2.1 ⟨h2b, h2c⟩
    have hsq : (-(t₁ / (t₁ - 1))) ^ 2 = (-(t₂ / (t₂ - 1))) ^ 2 := by nlinarith
    have hp1 : 0 ≤ -(t₁ / (t₁ - 1)) := neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos h1b.le (by linarith))
    have hp2 : 0 ≤ -(t₂ / (t₂ - 1)) := neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos h2b.le (by linarith))
    have heq_neg := (sq_eq_sq₀ hp1 hp2).mp hsq
    exact hstep t₁ t₂ h11 h21 (by linarith)
  · have ⟨_, n1⟩ := (hval t₁ h10 h11).2.1 ⟨h1b, h1c⟩
    have ⟨_, g2⟩ := (hval t₂ h20 h21).2.2 h2d
    linarith
  · have ⟨_, g1⟩ := (hval t₁ h10 h11).2.2 h1d
    have ⟨_, _, l2⟩ := (hval t₂ h20 h21).1 h2a
    linarith
  · have ⟨_, g1⟩ := (hval t₁ h10 h11).2.2 h1d
    have ⟨_, n2⟩ := (hval t₂ h20 h21).2.1 ⟨h2b, h2c⟩
    linarith
  · have ⟨e1, _⟩ := (hval t₁ h10 h11).2.2 h1d
    have ⟨e2, _⟩ := (hval t₂ h20 h21).2.2 h2d
    have hsq : (t₁ / (t₁ - 1)) ^ 2 = (t₂ / (t₂ - 1)) ^ 2 := by linarith
    have hp1 : 0 ≤ t₁ / (t₁ - 1) := div_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ t₂ / (t₂ - 1) := div_nonneg (by linarith) (by linarith)
    exact hstep t₁ t₂ h11 h21 ((sq_eq_sq₀ hp1 hp2).mp hsq)

private lemma eq_line_param_of_mem_equilibria {q : Fin 2 → ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin 3)} (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ equilibria q a) :
    ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ x = a 0 + t • (a 1 - a 0) ∧
      t * |t| / ((t - 1) * |t - 1|) = -q 0 / q 1 := by
  obtain ⟨hnotmem, hgrad⟩ := hx
  have hx0 : x ≠ a 0 := fun h => hnotmem ⟨0, h.symm⟩
  have hx1 : x ≠ a 1 := fun h => hnotmem ⟨1, h.symm⟩
  have ha01 : a 1 - a 0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := ha h
    exact absurd this (by decide))
  have hgrad_eq := (hasGradientAt_potential_two q a hx0 hx1).gradient
  rw [hgrad] at hgrad_eq
  set α : ℝ := q 0 / ‖x - a 0‖ ^ 3
  set β : ℝ := q 1 / ‖x - a 1‖ ^ 3
  have hα_ne : α ≠ 0 := div_ne_zero (hq 0) (pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx0)))
  have hβ_ne : β ≠ 0 := div_ne_zero (hq 1) (pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1)))
  have hlin : α • (x - a 0) + β • (x - a 1) = 0 := by
    have : -(α • (x - a 0)) + -(β • (x - a 1)) = 0 := by
      simpa only [neg_smul] using hgrad_eq.symm
    calc α • (x - a 0) + β • (x - a 1)
      _ = -(-(α • (x - a 0)) + -(β • (x - a 1))) := by abel
      _ = -0 := by rw [this]
      _ = 0 := neg_zero
  have hαβ : α + β ≠ 0 := by
    intro h0
    have hβ_eq : β = -α := eq_neg_of_add_eq_zero_right h0
    rw [hβ_eq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hlin
    have hsub : (x - a 0) - (x - a 1) = a 1 - a 0 := by abel
    rw [hsub, smul_eq_zero] at hlin
    exact hlin.elim hα_ne ha01
  set t : ℝ := β / (α + β)
  have ht0 : t ≠ 0 := div_ne_zero hβ_ne hαβ
  have ht1 : t ≠ 1 := by
    intro h1
    have : β = α + β := (div_eq_one_iff_eq hαβ).mp h1
    exact hα_ne (by linarith)
  have hxa0 : x - a 0 = t • (a 1 - a 0) := by
    have h1 : (α + β) • (x - a 0) = β • (a 1 - a 0) := by
      have hdecomp : β • (x - a 1) = β • (x - a 0) - β • (a 1 - a 0) := by
        rw [show x - a 1 = (x - a 0) - (a 1 - a 0) by abel, smul_sub]
      rw [hdecomp, ← add_sub_assoc, ← add_smul] at hlin
      exact sub_eq_zero.mp hlin
    calc x - a 0 = (α + β)⁻¹ • ((α + β) • (x - a 0)) := by rw [inv_smul_smul₀ hαβ]
      _ = (α + β)⁻¹ • (β • (a 1 - a 0)) := by rw [h1]
      _ = t • (a 1 - a 0) := by rw [smul_smul]; congr 1; ring
  have hxa1 : x - a 1 = (t - 1) • (a 1 - a 0) := by
    calc x - a 1 = (x - a 0) - (a 1 - a 0) := by abel
      _ = t • (a 1 - a 0) - (1 : ℝ) • (a 1 - a 0) := by rw [hxa0, one_smul]
      _ = (t - 1) • (a 1 - a 0) := (sub_smul t 1 _).symm
  have hx_eq : x = a 0 + t • (a 1 - a 0) := eq_add_of_sub_eq' hxa0
  have hd0 : ‖x - a 0‖ = |t| * ‖a 1 - a 0‖ := by
    rw [hxa0, norm_smul, Real.norm_eq_abs]
  have hd1 : ‖x - a 1‖ = |t - 1| * ‖a 1 - a 0‖ := by
    rw [hxa1, norm_smul, Real.norm_eq_abs]
  have hcoeff : α * t + β * (t - 1) = 0 := by
    have hvec : (α * t + β * (t - 1)) • (a 1 - a 0) = 0 := by
      rw [add_smul, mul_smul, mul_smul, ← hxa0, ← hxa1]
      exact hlin
    exact (smul_eq_zero.mp hvec).resolve_right ha01
  have hdu : ‖a 1 - a 0‖ ≠ 0 := norm_ne_zero_iff.mpr ha01
  have hat : |t| ≠ 0 := abs_ne_zero.mpr ht0
  have hat1 : |t - 1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr ht1)
  have hratio : t * |t| / ((t - 1) * |t - 1|) = -q 0 / q 1 := by
    have hrew : q 0 / (|t| ^ 3 * ‖a 1 - a 0‖ ^ 3) * t +
        q 1 / (|t - 1| ^ 3 * ‖a 1 - a 0‖ ^ 3) * (t - 1) = 0 := by
      simpa only [α, β, hd0, hd1, mul_pow] using hcoeff
    have hmul_d : q 0 * t / |t| ^ 3 + q 1 * (t - 1) / |t - 1| ^ 3 = 0 := by
      have hpos : ‖a 1 - a 0‖ ^ 3 ≠ 0 := pow_ne_zero 3 hdu
      have hscaled := congrArg (· * ‖a 1 - a 0‖ ^ 3) hrew
      simp only [zero_mul] at hscaled
      convert hscaled using 1
      field_simp [hpos, hat, hat1]
    have hsq_t : |t| ^ 2 = t ^ 2 := sq_abs t
    have hsq_t1 : |t - 1| ^ 2 = (t - 1) ^ 2 := sq_abs (t - 1)
    have hden1 : (t - 1) * |t - 1| ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ht1) hat1
    rw [div_eq_div_iff hden1 (hq 1)]
    have hclear : q 0 * t * |t - 1| ^ 3 + q 1 * (t - 1) * |t| ^ 3 = 0 := by
      have h := congrArg (· * (|t| ^ 3 * |t - 1| ^ 3)) hmul_d
      simp only [zero_mul] at h
      have h' : q 0 * t * |t - 1| ^ 3 + q 1 * (t - 1) * |t| ^ 3 =
          (q 0 * t / |t| ^ 3 + q 1 * (t - 1) / |t - 1| ^ 3) * (|t| ^ 3 * |t - 1| ^ 3) := by
        field_simp [hat, hat1]
      linarith
    have hfac : t * (t - 1) * (t * |t| * q 1 + q 0 * ((t - 1) * |t - 1|)) = 0 := by
      calc t * (t - 1) * (t * |t| * q 1 + q 0 * ((t - 1) * |t - 1|))
        _ = q 1 * (t - 1) * (t ^ 2 * |t|) + q 0 * t * ((t - 1) ^ 2 * |t - 1|) := by ring
        _ = q 1 * (t - 1) * (|t| ^ 2 * |t|) + q 0 * t * (|t - 1| ^ 2 * |t - 1|) := by
            rw [hsq_t, hsq_t1]
        _ = q 0 * t * |t - 1| ^ 3 + q 1 * (t - 1) * |t| ^ 3 := by ring
        _ = 0 := hclear
    have hprod_ne : t * (t - 1) ≠ 0 := mul_ne_zero ht0 (sub_ne_zero.mpr ht1)
    have hzero := (mul_eq_zero.mp hfac).resolve_left hprod_ne
    linarith
  exact ⟨t, ht0, ht1, hx_eq, hratio⟩

/--
Maxwell's bound is trivially achieved for $n = 2$: the potential of two point charges at
distinct locations has at most $(2-1)^2 = 1$ critical point.
-/
@[category textbook, AMS 31 78]
theorem maxwell_conjecture.variants.two_charges (q : Fin 2 → ℝ)
    (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) :
    (equilibria q a).encard ≤ 1 := by
  refine Set.encard_le_one_iff.mpr fun x y hx hy => ?_
  obtain ⟨t₁, h10, h11, hx_eq, hr1⟩ := eq_line_param_of_mem_equilibria ha hq hx
  obtain ⟨t₂, h20, h21, hy_eq, hr2⟩ := eq_line_param_of_mem_equilibria ha hq hy
  have ht : t₁ = t₂ := signedSq_ratio_inj h10 h11 h20 h21 (hr1.trans hr2.symm)
  rw [hx_eq, hy_eq, ht]

end Arxiv.«2607.27197»
