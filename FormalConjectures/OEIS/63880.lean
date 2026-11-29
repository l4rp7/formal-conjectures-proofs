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
# Conjectures associated with A063880 — Solved: `exists_primitive_of_a`


*References:*
- [A063880](https://oeis.org/A063880)
-/


@[expose] public section


namespace OeisA63880


open scoped ArithmeticFunction.sigma


/-- The set of unitary divisors of $n$: divisors $d$ such that $\gcd(d, n/d) = 1$. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ n.divisors | d.Coprime (n / d)}


/-- The sum of unitary divisors of $n$, denoted $\text{usigma}(n)$. -/
def usigma (n : ℕ) : ℕ :=
  ∑ d ∈ unitaryDivisors n, d


/-- A number $n$ is in the sequence A063880 if $\sigma(n) = 2 \cdot \text{usigma}(n)$. -/
def A (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * usigma n


/-- A term $n$ is primitive if no proper divisor of $n$ is in the sequence. -/
abbrev IsPrimitiveTerm (n : ℕ) : Prop := {n | A n}.IsPrimitive n


/-! ### Multiplicativity and prime-power formulas for `usigma` and `σ 1` -/


private lemma usigma_pos {n : ℕ} (hn : 0 < n) : 0 < usigma n := by
  unfold usigma
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨1, ?_, one_pos⟩
  simp [unitaryDivisors, hn.ne']


private lemma sigma_pos {n : ℕ} (hn : 0 < n) : 0 < σ 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨1, Nat.one_mem_divisors.mpr hn.ne', by simp⟩


private lemma usigma_one : usigma 1 = 1 := by decide


private lemma unitaryDivisors_prime_pow {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) :
    unitaryDivisors (p ^ e) = {1, p ^ e} := by
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
    Finset.mem_singleton]
  have hpe_ne : p ^ e ≠ 0 := (pow_pos hp.pos e).ne'
  constructor
  · rintro ⟨⟨hd, -⟩, hcop⟩
    obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    rw [Nat.pow_div hk_le hp.pos] at hcop
    by_cases hk0 : k = 0
    · left; simp [hk0]
    · right
      by_cases hke : k = e
      · rw [hke]
      · exfalso
        have hp1 : p ∣ p ^ k := dvd_pow_self p hk0
        have hp2 : p ∣ p ^ (e - k) := dvd_pow_self p (by omega)
        have hpdvd : p ∣ Nat.gcd (p ^ k) (p ^ (e - k)) := Nat.dvd_gcd hp1 hp2
        rw [hcop.gcd_eq_one] at hpdvd
        exact hp.not_dvd_one hpdvd
  · rintro (rfl | rfl)
    · exact ⟨⟨one_dvd _, hpe_ne⟩, Nat.coprime_one_left _⟩
    · refine ⟨⟨dvd_rfl, hpe_ne⟩, ?_⟩
      rw [Nat.div_self (pow_pos hp.pos e)]
      exact Nat.coprime_one_right _


private lemma usigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    usigma (p ^ e) = 1 + p ^ e := by
  unfold usigma
  rw [unitaryDivisors_prime_pow hp he]
  have hne : (1 : ℕ) ≠ p ^ e := by
    have : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  rw [Finset.sum_pair hne]


private lemma unitaryDivisors_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) :
    unitaryDivisors (a * b) =
      (unitaryDivisors a ×ˢ unitaryDivisors b).image (fun p => p.1 * p.2) := by
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image,
    Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul.mp hd
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ ha
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hb
    have hdiv : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
      obtain ⟨q₁, hq₁⟩ := hd₁
      obtain ⟨q₂, hq₂⟩ := hd₂
      rw [hq₁, hq₂]
      have h1 : d₁ * q₁ * (d₂ * q₂) = (d₁ * d₂) * (q₁ * q₂) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (Nat.mul_pos hd₁_pos hd₂_pos),
          Nat.mul_div_cancel_left _ hd₁_pos, Nat.mul_div_cancel_left _ hd₂_pos]
    rw [hdiv] at hcd
    refine ⟨d₁, d₂, ⟨⟨⟨hd₁, ha.ne'⟩, ?_⟩, ⟨⟨hd₂, hb.ne'⟩, ?_⟩⟩, rfl⟩
    · exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hcd).1).1
    · exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hcd).2).2
  · rintro ⟨d₁, d₂, ⟨⟨⟨hd₁, -⟩, hc₁⟩, ⟨⟨hd₂, -⟩, hc₂⟩⟩, rfl⟩
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ ha
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hb
    have hdiv : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
      obtain ⟨q₁, hq₁⟩ := hd₁
      obtain ⟨q₂, hq₂⟩ := hd₂
      rw [hq₁, hq₂]
      have h1 : d₁ * q₁ * (d₂ * q₂) = (d₁ * d₂) * (q₁ * q₂) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (Nat.mul_pos hd₁_pos hd₂_pos),
          Nat.mul_div_cancel_left _ hd₁_pos, Nat.mul_div_cancel_left _ hd₂_pos]
    refine ⟨⟨mul_dvd_mul hd₁ hd₂, (Nat.mul_pos ha hb).ne'⟩, ?_⟩
    rw [hdiv]
    have hc1b : d₁.Coprime (b / d₂) := hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd₂)
    have hc2a : d₂.Coprime (a / d₁) := hcop.symm.coprime_dvd_left hd₂ |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd₁)
    exact (hc₁.mul_right hc1b).mul_left (hc2a.mul_right hc₂)


private lemma usigma_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    usigma (a * b) = usigma a * usigma b := by
  unfold usigma
  rw [unitaryDivisors_mul_of_coprime ha hb hcop]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      ↑(unitaryDivisors a ×ˢ unitaryDivisors b) := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, unitaryDivisors,
      Finset.mem_filter, Nat.mem_divisors] at h₁ h₂
    have hcx₁y₂ : x₁.Coprime y₂ := hcop.coprime_dvd_left h₁.1.1.1 |>.coprime_dvd_right h₂.2.1.1
    have hcx₂y₁ : x₂.Coprime y₁ := hcop.coprime_dvd_left h₂.1.1.1 |>.coprime_dvd_right h₁.2.1.1
    have hx₁₂ : x₁ ∣ x₂ := hcx₁y₂.dvd_of_dvd_mul_right ⟨y₁, by linarith⟩
    have hx₂₁ : x₂ ∣ x₁ := hcx₂y₁.dvd_of_dvd_mul_right ⟨y₂, by linarith⟩
    have hx : x₁ = x₂ := Nat.dvd_antisymm hx₁₂ hx₂₁
    subst hx
    have hxpos : 0 < x₁ := Nat.pos_of_dvd_of_pos h₁.1.1.1 ha
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hxpos heq)
  rw [Finset.sum_image hinj, Finset.sum_product, ← Finset.sum_mul_sum]


/-! ### Prime-power monotonicity of `σ(p^k) / usigma(p^k)` -/


private lemma geom_sum_mul_sub (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i = p ^ (e + 1) - 1 := by
  zify [show 1 ≤ p by omega, Nat.one_le_pow (e + 1) p (by omega)]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring


private lemma sigma_usigma_prime_pow_le {p k e : ℕ} (hp : p.Prime) (hke : k ≤ e) :
    σ 1 (p ^ k) * usigma (p ^ e) ≤ σ 1 (p ^ e) * usigma (p ^ k) := by
  by_cases h0 : k = 0
  · subst h0
    simp only [pow_zero, ArithmeticFunction.isMultiplicative_sigma.map_one,
      usigma_one, one_mul, mul_one]
    by_cases he0 : e = 0
    · subst he0; simp [usigma_one]
    · rw [usigma_prime_pow hp (by omega), ArithmeticFunction.sigma_one_apply_prime_pow hp]
      have h0mem : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
      have hemem : e ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
      have hsub : ({0, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 1 + p ^ e = p ^ 0 + p ^ e := by simp
        _ = ∑ i ∈ ({0, e} : Finset ℕ), p ^ i := (Finset.sum_pair (by omega)).symm
        _ ≤ ∑ i ∈ Finset.range (e + 1), p ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  · have hk1 : 1 ≤ k := by omega
    have he1 : 1 ≤ e := by omega
    rw [usigma_prime_pow hp hk1, usigma_prime_pow hp he1,
        ArithmeticFunction.sigma_one_apply_prime_pow hp,
        ArithmeticFunction.sigma_one_apply_prime_pow hp]
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    rw [← mul_le_mul_iff_right₀ hp1]
    calc (p - 1) * ((∑ i ∈ Finset.range (k + 1), p ^ i) * (1 + p ^ e))
        = ((p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i) * (1 + p ^ e) := by ring
      _ = (p ^ (k + 1) - 1) * (1 + p ^ e) := by rw [geom_sum_mul_sub p k hp.two_le]
      _ ≤ (p ^ (e + 1) - 1) * (1 + p ^ k) := by
          zify [Nat.one_le_pow (k + 1) p hp.pos, Nat.one_le_pow (e + 1) p hp.pos]
          have hpow : (p : ℤ) ^ k ≤ (p : ℤ) ^ e := pow_le_pow_right₀ (by have := hp.two_le; omega) hke
          have hdiff : ((p : ℤ) ^ (e + 1) - 1) * (1 + (p : ℤ) ^ k) -
              ((p : ℤ) ^ (k + 1) - 1) * (1 + (p : ℤ) ^ e) =
              ((p : ℤ) + 1) * ((p : ℤ) ^ e - (p : ℤ) ^ k) := by ring
          nlinarith
      _ = ((p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i) * (1 + p ^ k) := by
          rw [geom_sum_mul_sub p e hp.two_le]
      _ = (p - 1) * ((∑ i ∈ Finset.range (e + 1), p ^ i) * (1 + p ^ k)) := by ring


private lemma sigma_usigma_prime_pow_lt {p k e : ℕ} (hp : p.Prime) (he2 : 2 ≤ e) (hke : k < e) :
    σ 1 (p ^ k) * usigma (p ^ e) < σ 1 (p ^ e) * usigma (p ^ k) := by
  by_cases h0 : k = 0
  · subst h0
    simp only [pow_zero, ArithmeticFunction.isMultiplicative_sigma.map_one,
      usigma_one, one_mul, mul_one]
    rw [usigma_prime_pow hp (by omega), ArithmeticFunction.sigma_one_apply_prime_pow hp]
    have hsub : ({0, 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum3 : ∑ i ∈ ({0, 1, e} : Finset ℕ), p ^ i = 1 + p + p ^ e := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
      ring
    have hle : ∑ i ∈ ({0, 1, e} : Finset ℕ), p ^ i ≤ ∑ i ∈ Finset.range (e + 1), p ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [hsum3] at hle
    have := hp.pos
    omega
  · have hk1 : 1 ≤ k := by omega
    have he1 : 1 ≤ e := by omega
    rw [usigma_prime_pow hp hk1, usigma_prime_pow hp he1,
        ArithmeticFunction.sigma_one_apply_prime_pow hp,
        ArithmeticFunction.sigma_one_apply_prime_pow hp]
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    rw [← Nat.mul_lt_mul_left hp1]
    calc (p - 1) * ((∑ i ∈ Finset.range (k + 1), p ^ i) * (1 + p ^ e))
        = (p ^ (k + 1) - 1) * (1 + p ^ e) := by rw [← mul_assoc, geom_sum_mul_sub p k hp.two_le]
      _ < (p ^ (e + 1) - 1) * (1 + p ^ k) := by
          zify [Nat.one_le_pow (k + 1) p hp.pos, Nat.one_le_pow (e + 1) p hp.pos]
          have hpow : (p : ℤ) ^ k < (p : ℤ) ^ e :=
            pow_lt_pow_right₀ (by have := hp.two_le; omega) hke
          have hdiff : ((p : ℤ) ^ (e + 1) - 1) * (1 + (p : ℤ) ^ k) -
              ((p : ℤ) ^ (k + 1) - 1) * (1 + (p : ℤ) ^ e) =
              ((p : ℤ) + 1) * ((p : ℤ) ^ e - (p : ℤ) ^ k) := by ring
          nlinarith
      _ = (p - 1) * ((∑ i ∈ Finset.range (e + 1), p ^ i) * (1 + p ^ k)) := by
          rw [← mul_assoc, geom_sum_mul_sub p e hp.two_le]


/-! ### Proper divisors of powerful numbers have strictly smaller `σ / usigma` -/


private lemma sigma_usigma_le_of_dvd {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    σ 1 d * usigma m ≤ σ 1 m * usigma d := by
  induction m using Nat.recOnPrimeCoprime generalizing d with
  | zero => omega
  | prime_pow p e hp =>
    obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact sigma_usigma_prime_pow_le hp hke
  | coprime a b ha hb hcop iha ihb =>
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul.mp hd
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ ha_pos
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hb_pos
    have hd_cop : d₁.Coprime d₂ := hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right hd₂
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hd_cop,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        usigma_mul_of_coprime ha_pos hb_pos hcop,
        usigma_mul_of_coprime hd₁_pos hd₂_pos hd_cop]
    have h1 := iha ha_pos hd₁
    have h2 := ihb hb_pos hd₂
    calc σ 1 d₁ * σ 1 d₂ * (usigma a * usigma b)
        = (σ 1 d₁ * usigma a) * (σ 1 d₂ * usigma b) := by ring
      _ ≤ (σ 1 a * usigma d₁) * (σ 1 b * usigma d₂) := Nat.mul_le_mul h1 h2
      _ = σ 1 a * σ 1 b * (usigma d₁ * usigma d₂) := by ring


private lemma sigma_usigma_lt_of_powerful_proper_dvd {m d : ℕ} (hm : 0 < m)
    (hpow : m.Powerful) (hd : d ∣ m) (hlt : d < m) :
    σ 1 d * usigma m < σ 1 m * usigma d := by
  induction m using Nat.recOnPrimeCoprime generalizing d with
  | zero => omega
  | prime_pow p e hp =>
    obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    have he_pos : 0 < e := by
      by_contra h; push Not at h
      have he0 : e = 0 := by omega
      subst he0; simp at hke; subst hke; omega
    have he2 : 2 ≤ e := by
      have hp_mem : p ∈ (p ^ e).primeFactors := by
        rw [Nat.primeFactors_pow _ he_pos.ne', hp.primeFactors]
        exact Finset.mem_singleton_self p
      have hsq : p ^ 2 ∣ p ^ e := hpow p hp_mem
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hsq
    have hk_lt : k < e := by
      by_contra h; push Not at h
      have : k = e := le_antisymm hke h
      subst this; omega
    exact sigma_usigma_prime_pow_lt hp he2 hk_lt
  | coprime a b ha hb hcop iha ihb =>
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have hpow_a : a.Powerful := by
      intro p hp
      have hp_mem : p ∈ (a * b).primeFactors := by
        rw [Nat.primeFactors_mul ha_pos.ne' hb_pos.ne']
        exact Finset.mem_union_left _ hp
      have hp2 : p ^ 2 ∣ a * b := hpow p hp_mem
      have hpb : (p ^ 2).Coprime b :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left 2
      exact hpb.dvd_of_dvd_mul_right hp2
    have hpow_b : b.Powerful := by
      intro p hp
      have hp_mem : p ∈ (a * b).primeFactors := by
        rw [Nat.primeFactors_mul ha_pos.ne' hb_pos.ne']
        exact Finset.mem_union_right _ hp
      have hp2 : p ^ 2 ∣ a * b := hpow p hp_mem
      have hpa : (p ^ 2).Coprime a :=
        (hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left 2
      exact hpa.dvd_of_dvd_mul_left hp2
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul.mp hd
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ ha_pos
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hb_pos
    have hd_cop : d₁.Coprime d₂ := hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right hd₂
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hd_cop,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        usigma_mul_of_coprime ha_pos hb_pos hcop,
        usigma_mul_of_coprime hd₁_pos hd₂_pos hd_cop]
    have hle₁ : d₁ ≤ a := Nat.le_of_dvd ha_pos hd₁
    have hle₂ : d₂ ≤ b := Nat.le_of_dvd hb_pos hd₂
    have hcase : d₁ < a ∨ d₂ < b := by
      by_contra h; push Not at h
      have h1 : d₁ = a := le_antisymm hle₁ h.1
      have h2 : d₂ = b := le_antisymm hle₂ h.2
      rw [h1, h2] at hlt; omega
    rcases hcase with hlt₁ | hlt₂
    · have h1 := iha ha_pos hpow_a hd₁ hlt₁
      have h2 := sigma_usigma_le_of_dvd hb_pos hd₂
      have hpos2 : 0 < σ 1 b * usigma d₂ := Nat.mul_pos (sigma_pos hb_pos) (usigma_pos hd₂_pos)
      calc σ 1 d₁ * σ 1 d₂ * (usigma a * usigma b)
          = (σ 1 d₁ * usigma a) * (σ 1 d₂ * usigma b) := by ring
        _ ≤ (σ 1 d₁ * usigma a) * (σ 1 b * usigma d₂) := Nat.mul_le_mul_left _ h2
        _ < (σ 1 a * usigma d₁) * (σ 1 b * usigma d₂) := Nat.mul_lt_mul_of_pos_right h1 hpos2
        _ = σ 1 a * σ 1 b * (usigma d₁ * usigma d₂) := by ring
    · have h1 := sigma_usigma_le_of_dvd ha_pos hd₁
      have h2 := ihb hb_pos hpow_b hd₂ hlt₂
      have hpos1 : 0 < σ 1 a * usigma d₁ := Nat.mul_pos (sigma_pos ha_pos) (usigma_pos hd₁_pos)
      calc σ 1 d₁ * σ 1 d₂ * (usigma a * usigma b)
          = (σ 1 d₁ * usigma a) * (σ 1 d₂ * usigma b) := by ring
        _ ≤ (σ 1 a * usigma d₁) * (σ 1 d₂ * usigma b) := Nat.mul_le_mul_right _ h1
        _ < (σ 1 a * usigma d₁) * (σ 1 b * usigma d₂) := Nat.mul_lt_mul_of_pos_left h2 hpos1
        _ = σ 1 a * σ 1 b * (usigma d₁ * usigma d₂) := by ring


private lemma isPrimitiveTerm_of_a_powerful {m : ℕ} (hA : A m) (hpow : m.Powerful) :
    IsPrimitiveTerm m := by
  rw [IsPrimitiveTerm, Set.isPrimitive_iff]
  refine ⟨hA, fun d hd hAd => ?_⟩
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  have hstrict := sigma_usigma_lt_of_powerful_proper_dvd hA.1 hpow hdvd hlt
  rw [hA.2, hAd.2] at hstrict
  linarith


set_option linter.style.formal_proof_palomar false in
/-- Non-primitive terms have the form $m \cdot s$ where $m$ is primitive and $s$ is
squarefree with $\gcd(m, s) = 1$. -/
@[category research solved, AMS 11]
theorem exists_primitive_of_a {n : ℕ} (h : A n) :
    ∃ m s, IsPrimitiveTerm m ∧ Squarefree s ∧ m.Coprime s ∧ n = m * s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hpow : n.Powerful
    · exact ⟨n, 1, isPrimitiveTerm_of_a_powerful h hpow, squarefree_one,
        Nat.coprime_one_right n, (mul_one n).symm⟩
    · simp only [Nat.Powerful, Nat.Full, not_forall] at hpow
      obtain ⟨p, hp_mem, hp2⟩ := hpow
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      obtain ⟨k, rfl⟩ := hpn
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left h.1
      have hpk : ¬ p ∣ k := fun hd => hp2 (by rw [sq]; exact Nat.mul_dvd_mul_left p hd)
      have hAk : A k := by
        refine ⟨hk_pos, ?_⟩
        have hcop : k.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk).symm
        have h2 := h.2
        rw [mul_comm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
            usigma_mul_of_coprime hk_pos hp.pos hcop] at h2
        have hsp : σ 1 p = p + 1 := by
          have := ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
          simp [Finset.sum_range_succ] at this; omega
        have hup : usigma p = 1 + p := by
          have := usigma_prime_pow hp (e := 1) le_rfl
          simpa using this
        rw [hsp, hup, add_comm 1 p, ← mul_assoc] at h2
        exact Nat.eq_of_mul_eq_mul_right (by omega) h2
      have hk_lt : k < p * k := by have := hp.two_le; nlinarith
      obtain ⟨m, s, hm, hs, hcop_ms, rfl⟩ := ih k hk_lt hAk
      have hpm : ¬ p ∣ m := fun hd => hpk (dvd_mul_of_dvd_left hd s)
      have hps : ¬ p ∣ s := fun hd => hpk (dvd_mul_of_dvd_right hd m)
      have hcop_sp : s.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hps).symm
      have hcop_mp : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
      refine ⟨m, s * p, hm, ?_, hcop_ms.mul_right hcop_mp, by ring⟩
      exact (Nat.squarefree_mul hcop_sp).mpr ⟨hs, hp.squarefree⟩


end OeisA63880