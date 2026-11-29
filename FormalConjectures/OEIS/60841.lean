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
# Numerator of $1/\det(M)$ for $M[i,j] = 1/\operatorname{lcm}(i,j)$ (A060841) — Solved: `conjecture2`


*References:*
- [A060841](https://oeis.org/A060841)
-/


@[expose] public section


namespace OeisA60841


/-- The $n \times n$ matrix with entry $(i,j)$ equal to
$1/\operatorname{lcm}(i+1, j+1)$ over $\mathbb{Q}$. -/
def lcmMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n ↦ 1 / ((Nat.lcm (i.val + 1) (j.val + 1) : ℚ))


/-! ### Smith's determinant identity for `lcmMatrix` -/


/-- Smith's determinant formula: $\det(1/\operatorname{lcm}(i,j))_{1 \le i,j \le n}
= \prod_{k=1}^n \frac{\varphi(k)}{k^2}$. -/
private theorem det_lcmMatrix (n : ℕ) :
    (lcmMatrix n).det =
      ∏ k : Fin n, (Nat.totient (k.val + 1) : ℚ) / ((k.val + 1 : ℚ) ^ 2) := by
  let D : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.diagonal fun i : Fin n => (1 : ℚ) / (i.val + 1 : ℚ)
  let L : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j : Fin n => if (j.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0
  let Φ : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.diagonal fun d : Fin n => (Nat.totient (d.val + 1) : ℚ)
  have hfac : lcmMatrix n = D * (L * Φ * L.transpose) * D := by
    ext i j
    simp only [lcmMatrix, Matrix.of_apply, D, L, Φ, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    -- Simplify the middle sum ∑ d : Fin n, [d+1 | i+1] * φ(d+1) * [d+1 | j+1]
    have hsum : (∑ d : Fin n,
        (if (d.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0) *
        (Nat.totient (d.val + 1) : ℚ) *
        (if (d.val + 1) ∣ (j.val + 1) then (1 : ℚ) else 0)) =
        (Nat.gcd (i.val + 1) (j.val + 1) : ℚ) := by
      have h1 : ∀ d : Fin n,
          (if (d.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0) *
          (Nat.totient (d.val + 1) : ℚ) *
          (if (d.val + 1) ∣ (j.val + 1) then (1 : ℚ) else 0) =
          if (d.val + 1) ∣ Nat.gcd (i.val + 1) (j.val + 1) then (Nat.totient (d.val + 1) : ℚ)
          else 0 := by
        intro d
        by_cases hi : (d.val + 1) ∣ (i.val + 1) <;> by_cases hj : (d.val + 1) ∣ (j.val + 1) <;>
          simp [hi, hj, Nat.dvd_gcd_iff]
      simp_rw [h1]
      rw [← Finset.sum_filter]
      have hbij : ∑ d ∈ Finset.univ.filter (fun d : Fin n => (d.val + 1) ∣ Nat.gcd (i.val + 1) (j.val + 1)),
            (Nat.totient (d.val + 1) : ℚ) =
          ∑ x ∈ (Nat.gcd (i.val + 1) (j.val + 1)).divisors, (Nat.totient x : ℚ) := by
        refine Finset.sum_bij (fun d _ => d.val + 1) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          exact Nat.mem_divisors.mpr ⟨hd, (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)).ne'⟩
        · intro d₁ _ d₂ _ h; exact Fin.ext (by omega)
        · intro x hx
          obtain ⟨hxdvd, _⟩ := Nat.mem_divisors.mp hx
          have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hxdvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
          have hx_le : x ≤ i.val + 1 :=
            le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)) hxdvd)
              (Nat.gcd_le_left _ (Nat.succ_pos _))
          refine ⟨⟨x - 1, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [Nat.sub_add_cancel hx_pos]
        · intro _ _; rfl
      rw [hbij, ← Nat.cast_sum, Nat.sum_totient]
    -- Combine with D on left and right: gcd(a,b) / (a * b) = 1 / lcm(a,b)
    have hmul_eq : (1 / (i.val + 1 : ℚ)) *
        (∑ d : Fin n,
          (if (d.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0) *
          (Nat.totient (d.val + 1) : ℚ) *
          (if (d.val + 1) ∣ (j.val + 1) then (1 : ℚ) else 0)) *
        (1 / (j.val + 1 : ℚ)) =
        1 / (Nat.lcm (i.val + 1) (j.val + 1) : ℚ) := by
      rw [hsum]
      have hgl : (Nat.gcd (i.val + 1) (j.val + 1) : ℚ) * (Nat.lcm (i.val + 1) (j.val + 1) : ℚ) =
          (i.val + 1 : ℚ) * (j.val + 1 : ℚ) := by
        exact_mod_cast Nat.gcd_mul_lcm (i.val + 1) (j.val + 1)
      have ha : (i.val + 1 : ℚ) ≠ 0 := by positivity
      have hb : (j.val + 1 : ℚ) ≠ 0 := by positivity
      have hl : (Nat.lcm (i.val + 1) (j.val + 1) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.lcm_pos (Nat.succ_pos i.val) (Nat.succ_pos j.val)).ne'
      field_simp
      linarith
    simpa [mul_assoc] using hmul_eq.symm
  -- Compute det(D * (L * Φ * L.transpose) * D)
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    simp only [L, Matrix.of_apply, ite_eq_right_iff]
    intro hdvd
    have hle : j.val + 1 ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have hij' : i.val < j.val := hij
    omega
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hL_det, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [one_mul, mul_one]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk0 : (k.val + 1 : ℚ) ≠ 0 := by positivity
  field_simp


/-! ### Computable 3-adic valuation and lower bound at `n = 1807` -/


private def v3 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 3 = 0 then 1 + v3 ((n + 1) / 3) else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by decide)


private lemma v3_eq_factorization {n : ℕ} (hn : 0 < n) : v3 n = n.factorization 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ m =>
      unfold v3
      by_cases h3 : (m + 1) % 3 = 0
      · simp only [h3, ↓reduceIte]
        have hdvd : 3 ∣ m + 1 := Nat.dvd_of_mod_eq_zero h3
        have hq_pos : 0 < (m + 1) / 3 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (by decide)
        have hq_lt : (m + 1) / 3 < m + 1 := Nat.div_lt_self (Nat.succ_pos _) (by decide)
        rw [ih _ hq_lt hq_pos]
        conv_rhs => rw [← Nat.mul_div_cancel' hdvd]
        rw [Nat.factorization_mul (by decide) hq_pos.ne', Finsupp.add_apply,
            (by decide : Nat.Prime 3).factorization_self]
      · simp only [h3, ↓reduceIte]
        symm
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        exact h3 (Nat.mod_eq_zero_of_dvd hdvd)


/-- For any positive `k`, `v_3(φ(k)) ≥ (if 9 ∣ k then v_3(k) - 1 else 0) + ∑_{p prime, p ∣ k} v_3(p - 1)`. -/
private lemma v3_totient_ge (k : ℕ) (hk : 0 < k) :
    (k.factorization 3 - 1) +
      ∑ p ∈ k.primeFactors, (p - 1).factorization 3 ≤ (Nat.totient k).factorization 3 := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    by_cases he : e = 0
    · subst he; simp
    · have he1 : 1 ≤ e := by omega
      rw [Nat.totient_prime_pow hp he1, Nat.factorization_mul (pow_pos hp.pos _).ne' (by have := hp.two_le; omega),
          Finsupp.add_apply, Nat.primeFactors_pow _ he, hp.primeFactors, Finset.sum_singleton]
      by_cases hp3 : p = 3
      · subst hp3
        have h3f : (3 : ℕ).factorization 3 = 1 := hp.factorization_self
        have h2f : (3 - 1 : ℕ).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by decide)
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h3f, mul_one, h2f]
        omega
      · have hf1 : (p ^ e).factorization 3 = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd (fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm),
              mul_zero]
        rw [hf1]; simp
  | coprime a b ha hb hcop iha ihb =>
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    rw [Nat.totient_mul hcop,
        Nat.factorization_mul (Nat.totient_pos.mpr ha_pos).ne' (Nat.totient_pos.mpr hb_pos).ne',
        Finsupp.add_apply,
        Nat.factorization_mul ha_pos.ne' hb_pos.ne', Finsupp.add_apply,
        Nat.primeFactors_mul ha_pos.ne' hb_pos.ne',
        Finset.sum_union hcop.disjoint_primeFactors]
    have h1 := iha ha_pos
    have h2 := ihb hb_pos
    -- Since a and b are coprime, at least one of a.factorization 3, b.factorization 3 is 0
    have hzero : a.factorization 3 = 0 ∨ b.factorization 3 = 0 := by
      by_contra h; push Not at h
      have h3a : 3 ∣ a := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h.1)
      have h3b : 3 ∣ b := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h.2)
      have := Nat.dvd_gcd h3a h3b
      rw [hcop.gcd_eq_one] at this
      exact (by decide : ¬ 3 ∣ 1) this
    rcases hzero with hz | hz <;> omega


private lemma card_multiples_Icc (n p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 n).filter (p ∣ ·)).card = n / p := by
  have hbij : ((Finset.Icc 1 n).filter (p ∣ ·)).card = (Finset.Icc 1 (n / p)).card := by
    refine Finset.card_bij (fun k _ => k / p) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hk.2) hp, Nat.div_le_div_right hk.1.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      calc k₁ = p * (k₁ / p) := (Nat.mul_div_cancel' hk₁.2).symm
        _ = p * (k₂ / p) := by rw [heq]
        _ = k₂ := Nat.mul_div_cancel' hk₂.2
    · intro q hq
      simp only [Finset.mem_Icc] at hq
      refine ⟨p * q, ?_, Nat.mul_div_cancel_left q hp⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hq.2⟩,
        dvd_mul_right p q⟩
  simp [hbij]

private lemma v3_le_six {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 1807) : v3 k ≤ 6 := by
  rw [v3_eq_factorization hk1]
  by_contra h
  have h7 : 7 ≤ k.factorization 3 := by omega
  have hdvd : 3 ^ 7 ∣ k := dvd_trans (Nat.pow_dvd_pow 3 h7) (Nat.ordProj_dvd k 3)
  have hle : 3 ^ 7 ≤ k := Nat.le_of_dvd hk1 hdvd
  norm_num at hle
  omega

private lemma dvd_three_pow_iff_le_v3 {k j : ℕ} (hk : 0 < k) :
    3 ^ j ∣ k ↔ j ≤ v3 k := by
  rw [v3_eq_factorization hk, (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hk.ne']

private lemma v3_eq_sum_indicators {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 1807) :
    v3 k = ∑ j ∈ Finset.Icc 1 6, if 3 ^ j ∣ k then 1 else 0 := by
  have hv := v3_le_six hk1 hk2
  have hset : (Finset.Icc 1 6).filter (fun j => 3 ^ j ∣ k) = Finset.Icc 1 (v3 k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, dvd_three_pow_iff_le_v3 hk1]
    omega
  rw [← Finset.sum_filter, hset, Finset.sum_const, smul_eq_mul, mul_one]
  simp

private lemma v3_sub_one_eq_sum_indicators {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 1807) :
    v3 k - 1 = ∑ j ∈ Finset.Icc 2 6, if 3 ^ j ∣ k then 1 else 0 := by
  have hv := v3_le_six hk1 hk2
  have hset : (Finset.Icc 2 6).filter (fun j => 3 ^ j ∣ k) = Finset.Icc 2 (v3 k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, dvd_three_pow_iff_le_v3 hk1]
    omega
  rw [← Finset.sum_filter, hset, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

private lemma sum_v3_Icc_1807 :
    ∑ k ∈ Finset.Icc 1 1807, v3 k = 899 := by
  have h1 : ∑ k ∈ Finset.Icc 1 1807, v3 k =
      ∑ k ∈ Finset.Icc 1 1807, ∑ j ∈ Finset.Icc 1 6, if 3 ^ j ∣ k then 1 else 0 :=
    Finset.sum_congr rfl fun k hk => v3_eq_sum_indicators (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rw [h1, Finset.sum_comm]
  have h2 : ∑ j ∈ Finset.Icc 1 6, ∑ k ∈ Finset.Icc 1 1807, (if 3 ^ j ∣ k then 1 else 0) =
      ∑ j ∈ Finset.Icc 1 6, 1807 / 3 ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_multiples_Icc 1807 (3 ^ j) (pow_pos (by decide) j)
  rw [h2]
  decide

private lemma sum_v3_sub_one_Icc_1807 :
    ∑ k ∈ Finset.Icc 1 1807, (v3 k - 1) = 297 := by
  have h1 : ∑ k ∈ Finset.Icc 1 1807, (v3 k - 1) =
      ∑ k ∈ Finset.Icc 1 1807, ∑ j ∈ Finset.Icc 2 6, if 3 ^ j ∣ k then 1 else 0 :=
    Finset.sum_congr rfl fun k hk => v3_sub_one_eq_sum_indicators (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rw [h1, Finset.sum_comm]
  have h2 : ∑ j ∈ Finset.Icc 2 6, ∑ k ∈ Finset.Icc 1 1807, (if 3 ^ j ∣ k then 1 else 0) =
      ∑ j ∈ Finset.Icc 2 6, 1807 / 3 ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_multiples_Icc 1807 (3 ^ j) (pow_pos (by decide) j)
  rw [h2]
  decide

private def v3Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 3 = 0 then 1 + v3Fuel fuel (n / 3) else 0

private lemma v3Fuel_eq_v3 : ∀ (fuel n : ℕ), 0 < n → n < 3 ^ fuel → v3Fuel fuel n = v3 n
  | 0, n, hn, hlt => by simp at hlt; omega
  | fuel + 1, n, hn, hlt => by
    cases n with
    | zero => omega
    | succ m =>
      unfold v3Fuel v3
      by_cases h3 : (m + 1) % 3 = 0
      · simp only [h3, ↓reduceIte]
        have hdvd : 3 ∣ m + 1 := Nat.dvd_of_mod_eq_zero h3
        have hq_pos : 0 < (m + 1) / 3 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (by decide)
        have hq_lt : (m + 1) / 3 < 3 ^ fuel := by
          rw [pow_succ'] at hlt
          omega
        rw [v3Fuel_eq_v3 fuel ((m + 1) / 3) hq_pos hq_lt]
      · simp only [h3, ↓reduceIte]

private def pChunk0 : List ℕ := [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313]
private lemma pChunk0_sum : (pChunk0.map fun p => v3Fuel 7 (p - 1) * (1807 / p)).sum = 1218 := by decide
private lemma pChunk0_ok : pChunk0.all (fun p => (Nat.ble 2 p && Nat.ble p 1807) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ).all (fun q => Nat.ble p q || bne (p % q) 0)) = true := by decide
private def pChunk1 : List ℕ := [331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709]
private lemma pChunk1_sum : (pChunk1.map fun p => v3Fuel 7 (p - 1) * (1807 / p)).sum = 143 := by decide
private lemma pChunk1_ok : pChunk1.all (fun p => (Nat.ble 2 p && Nat.ble p 1807) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ).all (fun q => Nat.ble p q || bne (p % q) 0)) = true := by decide
private def pChunk2 : List ℕ := [727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117]
private lemma pChunk2_sum : (pChunk2.map fun p => v3Fuel 7 (p - 1) * (1807 / p)).sum = 67 := by decide
private lemma pChunk2_ok : pChunk2.all (fun p => (Nat.ble 2 p && Nat.ble p 1807) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ).all (fun q => Nat.ble p q || bne (p % q) 0)) = true := by decide
private def pChunk3 : List ℕ := [1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579]
private lemma pChunk3_sum : (pChunk3.map fun p => v3Fuel 7 (p - 1) * (1807 / p)).sum = 46 := by decide
private lemma pChunk3_ok : pChunk3.all (fun p => (Nat.ble 2 p && Nat.ble p 1807) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ).all (fun q => Nat.ble p q || bne (p % q) 0)) = true := by decide
private def pChunk4 : List ℕ := [1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801]
private lemma pChunk4_sum : (pChunk4.map fun p => v3Fuel 7 (p - 1) * (1807 / p)).sum = 28 := by decide
private lemma pChunk4_ok : pChunk4.all (fun p => (Nat.ble 2 p && Nat.ble p 1807) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ).all (fun q => Nat.ble p q || bne (p % q) 0)) = true := by decide

private def pList : List ℕ := pChunk0 ++ pChunk1 ++ pChunk2 ++ pChunk3 ++ pChunk4

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => Nat.blt a b && isStrictSorted (b :: t)

private lemma pairwise_lt_of_isStrictSorted : ∀ l : List ℕ, isStrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictSorted, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_lt_of_isStrictSorted (b :: t) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hxt)

private lemma pList_sorted : isStrictSorted pList = true := by decide

private lemma pList_nodup : pList.Nodup :=
  (pairwise_lt_of_isStrictSorted pList pList_sorted).imp ne_of_lt

private lemma prime_mem_smallPrimes {q : ℕ} (hq : q.Prime) (hqle : q ≤ 42) :
    q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ) := by
  have h2 := hq.two_le
  interval_cases q <;> first | (exfalso; exact (by decide : ¬ Nat.Prime _) hq) | decide

private lemma prime_of_check {p : ℕ} (hp2 : 2 ≤ p) (hple : p ≤ 1807)
    (hdiv : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ),
      p ≤ q ∨ p % q ≠ 0) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmlt hdvd => ?_⟩
  have hcheck : ∀ d : ℕ, 2 ≤ d → d ≤ 42 → d < p → ¬ d ∣ p := by
    intro d hd2 hd42 hdlt hdd
    have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
    have hqle : d.minFac ≤ 42 := le_trans (Nat.minFac_le (by omega)) hd42
    have hqlt : d.minFac < p := lt_of_le_of_lt (Nat.minFac_le (by omega)) hdlt
    have hqdvd : d.minFac ∣ p := dvd_trans (Nat.minFac_dvd d) hdd
    rcases hdiv d.minFac (prime_mem_smallPrimes hq hqle) with hge | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hqdvd)
  rcases le_or_gt m 42 with hle | hgt
  · exact hcheck m hm2 hle hmlt hdvd
  · obtain ⟨k, hk⟩ := hdvd
    exact hcheck k (by nlinarith) (by nlinarith) (by nlinarith) ⟨m, by linarith⟩

private lemma pList_mem_P : ∀ p ∈ pList, p ∈ (Finset.Icc 1 1807).filter Nat.Prime := by
  have hall : pList.all (fun p => (Nat.ble 2 p && Nat.ble p 1807) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ).all (fun q => Nat.ble p q || bne (p % q) 0)) = true := by
    simp only [pList, List.all_append, pChunk0_ok, pChunk1_ok, pChunk2_ok, pChunk3_ok, pChunk4_ok, Bool.and_self]
  intro p hp
  have hok := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, bne_iff_ne, List.all_eq_true] at hok
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, hok.1.2⟩, prime_of_check hok.1.1 hok.1.2 hok.2⟩

private lemma sum_primes_v3_1807_ge :
    1502 ≤ ∑ p ∈ (Finset.Icc 1 1807).filter Nat.Prime, v3 (p - 1) * (1807 / p) := by
  have hsub : pList.toFinset ⊆ (Finset.Icc 1 1807).filter Nat.Prime := by
    intro p hp
    exact pList_mem_P p (List.mem_toFinset.mp hp)
  have hsum_eq : ∑ p ∈ pList.toFinset, v3 (p - 1) * (1807 / p) = 1502 := by
    have hcongr : ∑ p ∈ pList.toFinset, v3 (p - 1) * (1807 / p) =
        ∑ p ∈ pList.toFinset, v3Fuel 7 (p - 1) * (1807 / p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmem := hsub hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hmem
      have hp2 : 2 ≤ p := hmem.2.two_le
      rw [v3Fuel_eq_v3 7 (p - 1) (by omega) (by omega)]
    rw [hcongr, List.sum_toFinset _ pList_nodup]
    simp only [pList, List.map_append, List.sum_append,
      pChunk0_sum, pChunk1_sum, pChunk2_sum, pChunk3_sum, pChunk4_sum]
  calc 1502 = ∑ p ∈ pList.toFinset, v3 (p - 1) * (1807 / p) := hsum_eq.symm
    _ ≤ ∑ p ∈ (Finset.Icc 1 1807).filter Nat.Prime, v3 (p - 1) * (1807 / p) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)


private lemma v3_le_of_rat_eq {q : ℚ} {N M r : ℕ}
    (hN_pos : 0 < N) (hM_pos : 0 < M)
    (hdet_inv : q = (N : ℚ) / (M : ℚ)) (hr : q.den = 2 ^ r) :
    M.factorization 3 ≤ N.factorization 3 := by
  have hq_pos : 0 < q := by rw [hdet_inv]; positivity
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hcross : q.num.natAbs * M = N * 2 ^ r := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (M : ℚ) := by
      rw [Rat.num_div_den, hdet_inv]
    rw [hr] at h1
    have h2 : (q.num : ℚ) * (M : ℚ) = (N : ℚ) * ((2 ^ r : ℕ) : ℚ) := by
      have hden_ne : ((2 ^ r : ℕ) : ℚ) ≠ 0 := by positivity
      have hM_ne : (M : ℚ) ≠ 0 := by positivity
      field_simp at h1
      linarith
    have h3 : (q.num : ℤ) * (M : ℤ) = (N : ℤ) * (2 ^ r : ℕ) := by exact_mod_cast h2
    zify
    rw [abs_of_pos hnum_pos]
    exact h3
  have hfac := congr_arg (fun x => x.factorization 3) hcross
  rw [Nat.factorization_mul (Int.natAbs_pos.mpr hnum_pos.ne').ne' hM_pos.ne',
      Nat.factorization_mul hN_pos.ne' (pow_pos (by decide : 0 < 2) r).ne',
      Finsupp.add_apply, Finsupp.add_apply] at hfac
  have hpow2 : (2 ^ r).factorization 3 = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), mul_zero]
  rw [hpow2, add_zero] at hfac
  omega

private lemma prod_sq_pos (n : ℕ) : 0 < ∏ k ∈ Finset.Icc 1 n, k ^ 2 :=
  Finset.prod_pos fun _ hk => pow_pos (Finset.mem_Icc.mp hk).1 2

private lemma prod_totient_pos (n : ℕ) : 0 < ∏ k ∈ Finset.Icc 1 n, Nat.totient k :=
  Finset.prod_pos fun _ hk => Nat.totient_pos.mpr (Finset.mem_Icc.mp hk).1

private lemma det_inv_eq (n : ℕ) :
    ((lcmMatrix n).det)⁻¹ =
      ((∏ k ∈ Finset.Icc 1 n, k ^ 2 : ℕ) : ℚ) /
      ((∏ k ∈ Finset.Icc 1 n, Nat.totient k : ℕ) : ℚ) := by
  rw [det_lcmMatrix n, ← Finset.prod_inv_distrib]
  have hfin : (∏ k : Fin n, ((Nat.totient (k.val + 1) : ℚ) / (k.val + 1 : ℚ) ^ 2)⁻¹) =
      ∏ k ∈ Finset.Icc (1 : ℕ) n, ((k : ℚ) ^ 2 / (Nat.totient k : ℚ)) := by
    refine Finset.prod_bij (fun (k : Fin n) _ => k.val + 1) ?_ ?_ ?_ ?_
    · intro k _; simp [Finset.mem_Icc]
    · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      exact ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro k _; simp [inv_div]
  rw [hfin, Finset.prod_div_distrib]
  simp only [Nat.cast_prod, Nat.cast_pow]

private lemma v3_prod_sq (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, k ^ 2).factorization 3 = 2 * ∑ k ∈ Finset.Icc 1 n, v3 k := by
  rw [Nat.factorization_prod (fun _ hk => (pow_pos (Finset.mem_Icc.mp hk).1 2).ne'),
      Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      v3_eq_factorization (Finset.mem_Icc.mp hk).1]

private lemma v3_prod_totient_ge (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (v3 k - 1)) +
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, v3 (p - 1) * (n / p)) ≤
      (∏ k ∈ Finset.Icc 1 n, Nat.totient k).factorization 3 := by
  rw [Nat.factorization_prod (fun _ hk => (Nat.totient_pos.mpr (Finset.mem_Icc.mp hk).1).ne'),
      Finsupp.finsetSum_apply]
  have hstep1 : ∑ k ∈ Finset.Icc 1 n,
      ((k.factorization 3 - 1) + ∑ p ∈ k.primeFactors, (p - 1).factorization 3) ≤
      ∑ k ∈ Finset.Icc 1 n, (Nat.totient k).factorization 3 :=
    Finset.sum_le_sum fun k hk => v3_totient_ge k (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_add_distrib] at hstep1
  have hpart1 : ∑ k ∈ Finset.Icc 1 n, (k.factorization 3 - 1) =
      ∑ k ∈ Finset.Icc 1 n, (v3 k - 1) :=
    Finset.sum_congr rfl fun k hk => by rw [v3_eq_factorization (Finset.mem_Icc.mp hk).1]
  have hpart2 : ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ k.primeFactors, (p - 1).factorization 3 =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, v3 (p - 1) * (n / p) := by
    let P := (Finset.Icc 1 n).filter Nat.Prime
    have hswap : ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ k.primeFactors, (p - 1).factorization 3 =
        ∑ p ∈ P, ∑ k ∈ (Finset.Icc 1 n).filter (p ∣ ·), (p - 1).factorization 3 := by
      have hlhs : ∀ k ∈ Finset.Icc 1 n,
          ∑ p ∈ k.primeFactors, (p - 1).factorization 3 =
          ∑ p ∈ P, if p ∣ k then (p - 1).factorization 3 else 0 := by
        intro k hk
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hpk, _⟩
          exact ⟨⟨⟨hp.pos, le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp hk).1 hpk)
            (Finset.mem_Icc.mp hk).2⟩, hp⟩, hpk⟩
        · rintro ⟨⟨_, hp⟩, hpk⟩
          exact ⟨hp, hpk, by have := (Finset.mem_Icc.mp hk).1; omega⟩
      rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [Finset.sum_const, smul_eq_mul, card_multiples_Icc n p hp_prime.pos,
        mul_comm, v3_eq_factorization (by have := hp_prime.two_le; omega)]
  rw [hpart1, hpart2] at hstep1
  exact hstep1

set_option linter.style.formal_proof_palomar false in
/--
"All denominators are powers of two (A000079)." - _Robert G. Wilson v_, Aug 02 2015

This is false: at $n = 1807$, $3 \mid ((\text{lcmMatrix } 1807).\det)^{-1}.\text{den}$.
-/
@[category research solved, AMS 11 15]
theorem conjecture2 :
    ¬ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, ((lcmMatrix n).det)⁻¹.den = 2 ^ k := by
  intro hall
  obtain ⟨r, hr⟩ := hall 1807 (by decide)
  have hv3_le := v3_le_of_rat_eq (prod_sq_pos 1807) (prod_totient_pos 1807) (det_inv_eq 1807) hr
  have hN_v3 : (∏ k ∈ Finset.Icc 1 1807, k ^ 2).factorization 3 = 1798 := by
    rw [v3_prod_sq 1807, sum_v3_Icc_1807]
  have hM_v3 : 1799 ≤ (∏ k ∈ Finset.Icc 1 1807, Nat.totient k).factorization 3 := by
    have h1 := v3_prod_totient_ge 1807
    rw [sum_v3_sub_one_Icc_1807] at h1
    have h2 := sum_primes_v3_1807_ge
    omega
  omega

end OeisA60841
