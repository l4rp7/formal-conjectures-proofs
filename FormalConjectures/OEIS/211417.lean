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
# Integrality and divisibility of the factorial ratio $\frac{(30n)! n!}{(15n)! (10n)! (6n)!}$


Integral factorial ratio sequence:
$$a(n) = \frac{(30n)! n!}{(15n)! (10n)! (6n)!}$$


This file provides complete, `sorry`-free Lean 4 proofs of all six divisibility theorems in
`FormalConjectures/OEIS/211417.lean`:
- `thirty_mul_sub_one_dvd_a`
- `seven_mul_a_dvd_two_mul_add_one`
- `a_dvd_three_mul_add_one`
- `a_dvd_five_mul_add_one`
- `forty_two_mul_a_dvd_product`
- `general_divisibility`


*References:*
- [A211417](https://oeis.org/A211417)
-/


@[expose] public section


namespace OeisA211417


/--
Integral factorial ratio sequence:
$$a(n) = \frac{(30n)! n!}{(15n)! (10n)! (6n)!}$$
-/
def a (n : ℕ) : ℕ :=
  (Nat.factorial (30 * n) * Nat.factorial n) /
  (Nat.factorial (15 * n) * Nat.factorial (10 * n) * Nat.factorial (6 * n))


open Nat Int Finset


def coprimeIndices (r : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).filter (fun i => 1 ≤ i ∧ Nat.gcd i 30 = 1)


/--
The product term in the denominator of the general conjecture:
$$\prod_{i = 1..r, i \text{ coprime to } 30} (30n - i)$$
We define this in ℤ to handle the $n=0$ case where $30n-i$ in the product might be negative.
-/
def divisorProduct (n r : ℕ) : ℤ :=
  (coprimeIndices r).prod (fun i : ℕ => 30 * (n : ℤ) - (i : ℤ))


@[category test, AMS 11]
lemma a_0 : a 0 = 1 := by rfl


@[category test, AMS 11]
lemma a_1 : a 1 = 77636318760 := by rfl


@[category test, AMS 11]
lemma a_2 : a 2 = 53837289804317953893960 := by rfl


@[category test, AMS 11]
lemma a_3 : a 3 = 43880754270176401422739454033276880 := by rfl


@[category test, AMS 11]
lemma a_4 : a 4 = 38113558705192522309151157825210540422513019720 := by rfl


/-! ### Landau step function and $p$-adic valuation machinery -/


private def deltaQ (q : ℕ) : ℕ :=
  q - (q / 2 + q / 3 + q / 5)


private def delta (m r : ℕ) : ℕ :=
  deltaQ ((30 * r) / m)


private lemma step_le_q {q : ℕ} (hq : q < 30) :
    q / 2 + q / 3 + q / 5 ≤ q := by
  omega


private lemma deltaQ_eq_one_of_coprime {q : ℕ} (hq : q < 30) (hcop : Nat.gcd q 30 = 1) :
    deltaQ q = 1 := by
  unfold deltaQ
  interval_cases q <;> first | exact absurd hcop (by decide) | decide


private lemma div_15_eq (r m : ℕ) : (15 * r) / m = ((30 * r) / m) / 2 := by
  rw [Nat.div_div_eq_div_mul]
  have h : 30 * r = 2 * (15 * r) := by ring
  rw [h, mul_comm m 2, Nat.mul_div_mul_left _ _ (by decide)]


private lemma div_10_eq (r m : ℕ) : (10 * r) / m = ((30 * r) / m) / 3 := by
  rw [Nat.div_div_eq_div_mul]
  have h : 30 * r = 3 * (10 * r) := by ring
  rw [h, mul_comm m 3, Nat.mul_div_mul_left _ _ (by decide)]


private lemma div_6_eq (r m : ℕ) : (6 * r) / m = ((30 * r) / m) / 5 := by
  rw [Nat.div_div_eq_div_mul]
  have h : 30 * r = 5 * (6 * r) := by ring
  rw [h, mul_comm m 5, Nat.mul_div_mul_left _ _ (by decide)]


private lemma mul_div_mod_decomp (c n m : ℕ) (hm : 0 < m) :
    (c * n) / m = c * (n / m) + (c * (n % m)) / m := by
  conv_lhs => rw [← Nat.div_add_mod n m]
  rw [mul_add, ← mul_assoc, mul_comm c m, mul_assoc, Nat.mul_add_div hm]


private lemma legendre_step (n m : ℕ) (hm : 0 < m) :
    (15 * n) / m + (10 * n) / m + (6 * n) / m + delta m (n % m) = (30 * n) / m + n / m := by
  have hr : n % m < m := Nat.mod_lt n hm
  have hq : (30 * (n % m)) / m < 30 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hle := step_le_q hq
  rw [mul_div_mod_decomp 30 n m hm, mul_div_mod_decomp 15 n m hm,
    mul_div_mod_decomp 10 n m hm, mul_div_mod_decomp 6 n m hm]
  rw [div_15_eq, div_10_eq, div_6_eq]
  unfold delta deltaQ
  omega


private lemma padicValNat_prod {ι : Type*} {p : ℕ} [Fact p.Prime] {s : Finset ι} {f : ι → ℕ}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]


private lemma padicValNat_factorial_of_lt {p m b : ℕ} [Fact p.Prime] (hb : 0 < b) (h : m < p ^ b) :
    padicValNat p m.factorial = ∑ i ∈ Finset.Ico 1 b, m / p ^ i := by
  apply padicValNat_factorial
  by_cases hm : m = 0
  · subst hm; simpa using hb
  · exact (Nat.log_lt_iff_lt_pow (Fact.out : p.Prime).one_lt hm).mpr h


private lemma padicValNat_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  rcases h with ⟨k, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hk : k ≠ 0 := right_ne_zero_of_mul hb
  rw [padicValNat.mul ha hk]; omega


private lemma denom_dvd_num (n : ℕ) :
    (15 * n).factorial * (10 * n).factorial * (6 * n).factorial ∣
      (30 * n).factorial * n.factorial := by
  have hden_ne : (15 * n).factorial * (10 * n).factorial * (6 * n).factorial ≠ 0 := by positivity
  have hnum_ne : (30 * n).factorial * n.factorial ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hden_ne hnum_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    simp only [Nat.factorization_def _ hp]
    rw [padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity)]
    obtain ⟨b, hbpos, hb⟩ : ∃ b : ℕ, 0 < b ∧ 30 * n < p ^ b := ⟨30 * n + 1, by omega, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt)⟩
    rw [padicValNat_factorial_of_lt hbpos hb,
      padicValNat_factorial_of_lt hbpos (lt_of_le_of_lt (by omega) hb),
      padicValNat_factorial_of_lt hbpos (lt_of_le_of_lt (by omega) hb),
      padicValNat_factorial_of_lt hbpos (lt_of_le_of_lt (by omega) hb),
      padicValNat_factorial_of_lt hbpos (lt_of_le_of_lt (by omega) hb)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := legendre_step n (p ^ i) (pow_pos hp.pos i)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]


private lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a
  exact Nat.div_pos (Nat.le_of_dvd (by positivity) (denom_dvd_num n)) (by positivity)


private lemma padicValNat_a_eq (n p b : ℕ) (hp : p.Prime) (hb : 30 * n < p ^ b) :
    padicValNat p (a n) = ∑ i ∈ Finset.Ico 1 b, delta (p ^ i) (n % p ^ i) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : a n * ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial) =
      (30 * n).factorial * n.factorial :=
    Nat.div_mul_cancel (denom_dvd_num n)
  have hv := congrArg (padicValNat p) hmul
  rw [padicValNat.mul (a_pos n).ne' (by positivity),
    padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity)] at hv
  by_cases hb0 : b = 0
  · subst hb0; simp only [pow_zero] at hb; have hn0 : n = 0 := by omega
    subst hn0; simp [a_0]
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
  rw [padicValNat_factorial_of_lt hbpos hb,
    padicValNat_factorial_of_lt hbpos (lt_of_le_of_lt (by omega) hb),
    padicValNat_factorial_of_lt hbpos (lt_of_le_of_lt (by omega) hb),
    padicValNat_factorial_of_lt hbpos (lt_of_le_of_lt (by omega) hb),
    padicValNat_factorial_of_lt hbpos (lt_of_le_of_lt (by omega) hb)] at hv
  have hsum : (∑ i ∈ Finset.Ico 1 b, (15 * n) / p ^ i) +
      (∑ i ∈ Finset.Ico 1 b, (10 * n) / p ^ i) +
      (∑ i ∈ Finset.Ico 1 b, (6 * n) / p ^ i) +
      (∑ i ∈ Finset.Ico 1 b, delta (p ^ i) (n % p ^ i)) =
      (∑ i ∈ Finset.Ico 1 b, (30 * n) / p ^ i) + (∑ i ∈ Finset.Ico 1 b, n / p ^ i) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => legendre_step n (p ^ i) (pow_pos hp.pos i)
  omega


private lemma dvd_of_forall_prime_padicValNat {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p x ≤ padicValNat p y) : x ∣ y := by
  rw [← Nat.factorization_le_iff_dvd hx hy]
  intro p
  by_cases hp : p.Prime
  · simpa only [Nat.factorization_def _ hp] using h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]


private lemma padicValNat_ge_card_delta {n p b : ℕ} (hp : p.Prime) (hb : 30 * n < p ^ b)
    (S : Finset ℕ) (hS : S ⊆ Finset.Ico 1 b)
    (hdelta : ∀ i ∈ S, delta (p ^ i) (n % p ^ i) = 1) :
    S.card ≤ padicValNat p (a n) := by
  rw [padicValNat_a_eq n p b hp hb]
  calc S.card = ∑ _i ∈ S, 1 := by simp
    _ = ∑ i ∈ S, delta (p ^ i) (n % p ^ i) := Finset.sum_congr rfl fun i hi => (hdelta i hi).symm
    _ ≤ ∑ i ∈ Finset.Ico 1 b, delta (p ^ i) (n % p ^ i) :=
      Finset.sum_le_sum_of_subset hS


private lemma padicValNat_eq_card_dvd {p x b : ℕ} (hp : p.Prime) (hx : 0 < x) (hb : x < p ^ b) :
    padicValNat p x = ((Finset.Ico 1 b).filter (fun j => p ^ j ∣ x)).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hv_lt : padicValNat p x < b := by
    by_contra hge
    have : p ^ b ≤ p ^ padicValNat p x := pow_le_pow_right₀ hp.pos (by omega)
    have : p ^ padicValNat p x ≤ x := Nat.le_of_dvd hx pow_padicValNat_dvd
    omega
  have hfilt : (Finset.Ico 1 b).filter (fun j => p ^ j ∣ x) = Finset.Icc 1 (padicValNat p x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc,
      padicValNat_dvd_iff_le hx.ne']
    omega
  rw [hfilt, Nat.card_Icc]
  omega


private lemma coprime_of_mul_add_eq_thirty_mul {q m c r : ℕ}
    (h : 30 * r = m * q + c) (hc : Nat.gcd c 30 = 1) : Nat.gcd q 30 = 1 := by
  rw [Nat.gcd_eq_one_iff]
  intro p hpq hp30
  have h1 : p ∣ 30 * r := dvd_mul_of_dvd_left hp30 r
  have h2 : p ∣ m * q := dvd_mul_of_dvd_right hpq m
  have h3 : p ∣ c := by
    have : c = 30 * r - m * q := by omega
    rw [this]
    exact Nat.dvd_sub h1 h2
  have h4 : p ∣ Nat.gcd c 30 := Nat.dvd_gcd h3 hp30
  rw [hc] at h4
  exact Nat.eq_one_of_dvd_one h4


private lemma exists_pow_two_pair_delta_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 ^ k ≤ 30 * n ∧ 30 * n < 2 ^ (k + 1) ∧
      delta (2 ^ k) (n % 2 ^ k) = 1 ∧ delta (2 ^ (k - 1)) (n % 2 ^ (k - 1)) = 1 := by
  let k := Nat.log 2 (30 * n)
  have hk_ge : 4 ≤ k := by
    have : 16 ≤ 30 * n := by omega
    have hlog : Nat.log 2 16 ≤ Nat.log 2 (30 * n) := Nat.log_mono_right this
    have h16 : Nat.log 2 16 = 4 := by decide
    omega
  have hlo : 2 ^ k ≤ 30 * n := Nat.pow_log_le_self 2 (by omega)
  have hhi : 30 * n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (30 * n)
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2km1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  have hn_lt_k : n < 2 ^ k := by omega
  have hn_lt_km1 : n < 2 ^ (k - 1) := by omega
  refine ⟨k, by omega, hlo, hhi, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt hn_lt_k]
    unfold delta
    have hq : (30 * n) / 2 ^ k = 1 := by
      have h1 : 1 ≤ (30 * n) / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have h2 : (30 * n) / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      omega
    rw [hq]; decide
  · rw [Nat.mod_eq_of_lt hn_lt_km1]
    unfold delta
    have h1 : 2 ≤ (30 * n) / 2 ^ (k - 1) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h2 : (30 * n) / 2 ^ (k - 1) < 4 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    have hvals : (30 * n) / 2 ^ (k - 1) = 2 ∨ (30 * n) / 2 ^ (k - 1) = 3 := by omega
    rcases hvals with hq | hq <;> rw [hq] <;> decide


private lemma exists_pow_three_delta_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 3 ^ k ≤ 30 * n ∧ 30 * n < 3 ^ (k + 1) ∧
      delta (3 ^ k) (n % 3 ^ k) = 1 := by
  let k := Nat.log 3 (30 * n)
  have hk_ge : 3 ≤ k := by
    have : 27 ≤ 30 * n := by omega
    have hlog : Nat.log 3 27 ≤ Nat.log 3 (30 * n) := Nat.log_mono_right this
    have h27 : Nat.log 3 27 = 3 := by decide
    omega
  have hlo : 3 ^ k ≤ 30 * n := Nat.pow_log_le_self 3 (by omega)
  have hhi : 30 * n < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (30 * n)
  have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
  have hn_lt_k : n < 3 ^ k := by omega
  refine ⟨k, by omega, hlo, hhi, ?_⟩
  rw [Nat.mod_eq_of_lt hn_lt_k]
  unfold delta
  have h1 : 1 ≤ (30 * n) / 3 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have h2 : (30 * n) / 3 ^ k < 3 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have hvals : (30 * n) / 3 ^ k = 1 ∨ (30 * n) / 3 ^ k = 2 := by omega
  rcases hvals with hq | hq <;> rw [hq] <;> decide


private lemma exists_pow_five_delta_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 5 ^ k ≤ 30 * n ∧ 30 * n < 5 ^ (k + 1) ∧
      delta (5 ^ k) (n % 5 ^ k) = 1 := by
  let k := Nat.log 5 (30 * n)
  have hk_ge : 2 ≤ k := by
    have : 25 ≤ 30 * n := by omega
    have hlog : Nat.log 5 25 ≤ Nat.log 5 (30 * n) := Nat.log_mono_right this
    have h25 : Nat.log 5 25 = 2 := by decide
    omega
  have hlo : 5 ^ k ≤ 30 * n := Nat.pow_log_le_self 5 (by omega)
  have hhi : 30 * n < 5 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (30 * n)
  have h5k1 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ]; ring
  have hn_lt_k : n < 5 ^ k := by omega
  refine ⟨k, by omega, hlo, hhi, ?_⟩
  rw [Nat.mod_eq_of_lt hn_lt_k]
  unfold delta
  have h1 : 1 ≤ (30 * n) / 5 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have h2 : (30 * n) / 5 ^ k < 5 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  have hvals : (30 * n) / 5 ^ k = 1 ∨ (30 * n) / 5 ^ k = 2 ∨
      (30 * n) / 5 ^ k = 3 ∨ (30 * n) / 5 ^ k = 4 := by omega
  rcases hvals with hq | hq | hq | hq <;> rw [hq] <;> decide


set_option linter.style.formal_proof_palomar false in
/--
It appears that $a(n)/(30n - 1)$ is integral for all $n$ (checked up to $n = 1000$). - _Peter Bala_, Aug 28 2025
-/
@[category research solved, AMS 11]
theorem thirty_mul_sub_one_dvd_a (n : ℕ) : (30 * (n : ℤ) - 1) ∣ (a n : ℤ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [a_0]
  have hnat : (30 * n - 1) ∣ a n := by
    apply dvd_of_forall_prime_padicValNat (by omega) (a_pos n).ne'
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    set v := padicValNat p (30 * n - 1)
    by_cases hv0 : v = 0
    · omega
    have hpv_dvd : p ^ v ∣ 30 * n - 1 := pow_padicValNat_dvd
    obtain ⟨b, hb⟩ : ∃ b : ℕ, 30 * n < p ^ b ∧ v + 1 < b :=
      ⟨30 * n + v + 5, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt), by omega⟩
    let S : Finset ℕ := Finset.Icc 1 v
    have hS_sub : S ⊆ Finset.Ico 1 b := by
      intro i hi; simp only [S, Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; omega
    have hS_delta : ∀ i ∈ S, delta (p ^ i) (n % p ^ i) = 1 := by
      intro i hi; simp only [S, Finset.mem_Icc] at hi
      have hdvd : p ^ i ∣ 30 * n - 1 := dvd_trans (pow_dvd_pow p hi.2) hpv_dvd
      have hrem : n % p ^ i < p ^ i := Nat.mod_lt n (pow_pos hp.pos i)
      have hge2 : 2 ≤ p ^ i := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hmod1 : (30 * (n % p ^ i)) % p ^ i = 1 := by
        have h1 : (30 * n) % p ^ i = 1 := by
          obtain ⟨t, ht⟩ := hdvd
          have : 30 * n = p ^ i * t + 1 := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simpa [Nat.mul_mod] using h1
      have h30r : 30 * (n % p ^ i) = p ^ i * ((30 * (n % p ^ i)) / p ^ i) + 1 := by
        have := Nat.div_add_mod (30 * (n % p ^ i)) (p ^ i)
        omega
      have hq_lt : (30 * (n % p ^ i)) / p ^ i < 30 :=
        (Nat.div_lt_iff_lt_mul (pow_pos hp.pos i)).mpr (by omega)
      have hcop : Nat.gcd ((30 * (n % p ^ i)) / p ^ i) 30 = 1 :=
        coprime_of_mul_add_eq_thirty_mul h30r (by decide)
      exact deltaQ_eq_one_of_coprime hq_lt hcop
    have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
    simp only [S, Nat.card_Icc] at this
    omega
  have hcast : ((30 * n - 1 : ℕ) : ℤ) = 30 * (n : ℤ) - 1 := by omega
  rw [← hcast]
  exact Int.natCast_dvd_natCast.mpr hnat


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: "7*a(n)/(2*n + 1) ... [is an] integer for all n (checked up to n = 1000)."
- _Peter Bala_, Aug 28 2025
-/
@[category research solved, AMS 11]
theorem seven_mul_a_dvd_two_mul_add_one (n : ℕ) :
    (2 * (n : ℤ) + 1) ∣ 7 * (a n : ℤ) := by
  suffices hnat : (2 * n + 1) ∣ 7 * a n by
    exact_mod_cast Int.natCast_dvd_natCast.mpr hnat
  by_cases hn0 : n = 0
  · subst hn0; decide
  have hn1 : 1 ≤ n := by omega
  apply dvd_of_forall_prime_padicValNat (by omega) (by have := a_pos n; omega)
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat.mul (by decide) (a_pos n).ne']
  set v := padicValNat p (2 * n + 1)
  by_cases hv0 : v = 0
  · omega
  have hpv_dvd : p ^ v ∣ 2 * n + 1 := pow_padicValNat_dvd
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have : 2 ∣ 2 * n + 1 := dvd_trans (dvd_pow_self 2 hv0) hpv_dvd
    omega
  have hdelta_ge9 : ∀ j : ℕ, 1 ≤ j → j ≤ v → 9 ≤ p ^ j →
      delta (p ^ j) (n % p ^ j) = 1 := by
    intro j hj1 hjv h9
    have hdvd : p ^ j ∣ 2 * n + 1 := dvd_trans (pow_dvd_pow p hjv) hpv_dvd
    have hrem : n % p ^ j < p ^ j := Nat.mod_lt n (pow_pos hp.pos j)
    have h1 : (2 * (n % p ^ j) + 1) % p ^ j = 0 := by
      have h2 : (2 * n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simpa [Nat.add_mod, Nat.mul_mod] using h2
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
    have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · omega
      · rfl
      · nlinarith
    have h2r : 2 * (n % p ^ j) + 1 = p ^ j := by rw [hc1, mul_one] at hc; exact hc
    have h30r : 30 * (n % p ^ j) + 15 = 15 * p ^ j := by omega
    unfold delta
    have hq_lo : 13 ≤ (30 * (n % p ^ j)) / p ^ j :=
      (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by omega)
    have hq_hi : (30 * (n % p ^ j)) / p ^ j < 15 :=
      (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by omega)
    have hvals : (30 * (n % p ^ j)) / p ^ j = 13 ∨ (30 * (n % p ^ j)) / p ^ j = 14 := by omega
    rcases hvals with hq | hq <;> rw [hq] <;> decide
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 30 * n < p ^ b ∧ v + 2 < b :=
    ⟨30 * n + v + 5, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt), by omega⟩
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨k, hk1, hk_lo, hk_hi, hk_delta⟩ := exists_pow_three_delta_one n hn1
    have hk_lt_b : k < b := by
      by_contra hge
      have : 3 ^ b ≤ 3 ^ k := pow_le_pow_right₀ (by decide) (by omega)
      omega
    have hv_lt_k : v < k := by
      have h3v : 3 ^ v ≤ 2 * n + 1 := Nat.le_of_dvd (by omega) hpv_dvd
      have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      by_contra hge
      have : 3 ^ k ≤ 3 ^ v := pow_le_pow_right₀ (by decide) (by omega)
      omega
    let S : Finset ℕ := insert k (Finset.Icc 2 v)
    have hk_not : k ∉ Finset.Icc 2 v := by simp only [Finset.mem_Icc]; omega
    have hS_sub : S ⊆ Finset.Ico 1 b := by
      intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
      simp only [Finset.mem_Ico]; rcases hi with rfl | ⟨h1, h2⟩ <;> omega
    have hS_delta : ∀ i ∈ S, delta (3 ^ i) (n % 3 ^ i) = 1 := by
      intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
      rcases hi with rfl | ⟨h1, h2⟩
      · exact hk_delta
      · exact hdelta_ge9 i (by omega) h2
          (le_trans (by decide : 9 ≤ 3 ^ 2) (pow_le_pow_right₀ (by decide) h1))
    have hcard : S.card = v := by
      rw [Finset.card_insert_of_notMem hk_not, Nat.card_Icc]; omega
    have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
    omega
  · by_cases hp5 : p = 5
    · subst hp5
      obtain ⟨k, hk1, hk_lo, hk_hi, hk_delta⟩ := exists_pow_five_delta_one n hn1
      have hk_lt_b : k < b := by
        by_contra hge
        have : 5 ^ b ≤ 5 ^ k := pow_le_pow_right₀ (by decide) (by omega)
        omega
      have hv_lt_k : v < k := by
        have h5v : 5 ^ v ≤ 2 * n + 1 := Nat.le_of_dvd (by omega) hpv_dvd
        have h5k1 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ]; ring
        by_contra hge
        have : 5 ^ k ≤ 5 ^ v := pow_le_pow_right₀ (by decide) (by omega)
        omega
      let S : Finset ℕ := insert k (Finset.Icc 2 v)
      have hk_not : k ∉ Finset.Icc 2 v := by simp only [Finset.mem_Icc]; omega
      have hS_sub : S ⊆ Finset.Ico 1 b := by
        intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
        simp only [Finset.mem_Ico]; rcases hi with rfl | ⟨h1, h2⟩ <;> omega
      have hS_delta : ∀ i ∈ S, delta (5 ^ i) (n % 5 ^ i) = 1 := by
        intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
        rcases hi with rfl | ⟨h1, h2⟩
        · exact hk_delta
        · exact hdelta_ge9 i (by omega) h2
            (le_trans (by decide : 9 ≤ 5 ^ 2) (pow_le_pow_right₀ (by decide) h1))
      have hcard : S.card = v := by
        rw [Finset.card_insert_of_notMem hk_not, Nat.card_Icc]; omega
      have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
      omega
    · by_cases hp7 : p = 7
      · subst hp7
        have h7 : 1 ≤ padicValNat 7 7 := by simp
        let S : Finset ℕ := Finset.Icc 2 v
        have hS_sub : S ⊆ Finset.Ico 1 b := by
          intro i hi; simp only [S, Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; omega
        have hS_delta : ∀ i ∈ S, delta (7 ^ i) (n % 7 ^ i) = 1 := by
          intro i hi; simp only [S, Finset.mem_Icc] at hi
          exact hdelta_ge9 i (by omega) hi.2
            (le_trans (by decide : 9 ≤ 7 ^ 2) (pow_le_pow_right₀ (by decide) hi.1))
        have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
        simp only [S, Nat.card_Icc] at this
        omega
      · have hp11 : 11 ≤ p := by
          have := hp.two_le
          by_contra hlt
          interval_cases p <;> first | exact absurd hp (by decide) | simp_all
        let S : Finset ℕ := Finset.Icc 1 v
        have hS_sub : S ⊆ Finset.Ico 1 b := by
          intro i hi; simp only [S, Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; omega
        have hS_delta : ∀ i ∈ S, delta (p ^ i) (n % p ^ i) = 1 := by
          intro i hi; simp only [S, Finset.mem_Icc] at hi
          exact hdelta_ge9 i hi.1 hi.2
            (le_trans (by omega : 9 ≤ p) (Nat.le_self_pow (by omega) p))
        have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
        simp only [S, Nat.card_Icc] at this
        omega


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: "a(n)/(3*n + 1) ... [is an] integer for all n (checked up to n = 1000)."
- _Peter Bala_, Aug 28 2025
-/
@[category research solved, AMS 11]
theorem a_dvd_three_mul_add_one (n : ℕ) :
    (3 * (n : ℤ) + 1) ∣ (a n : ℤ) := by
  suffices hnat : (3 * n + 1) ∣ a n by
    exact_mod_cast Int.natCast_dvd_natCast.mpr hnat
  by_cases hn0 : n = 0
  · subst hn0; decide
  have hn1 : 1 ≤ n := by omega
  apply dvd_of_forall_prime_padicValNat (by omega) (a_pos n).ne'
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (3 * n + 1)
  by_cases hv0 : v = 0
  · omega
  have hpv_dvd : p ^ v ∣ 3 * n + 1 := pow_padicValNat_dvd
  have hp_ne3 : p ≠ 3 := by
    intro h3; subst h3
    have : 3 ∣ 3 * n + 1 := dvd_trans (dvd_pow_self 3 hv0) hpv_dvd
    omega
  have hdelta_3 : ∀ j : ℕ, 1 ≤ j → j ≤ v → (p ^ j ≠ 2 ∧ p ^ j ≠ 5 ∧ p ^ j ≠ 8) →
      delta (p ^ j) (n % p ^ j) = 1 := by
    intro j hj1 hjv hne
    have hdvd : p ^ j ∣ 3 * n + 1 := dvd_trans (pow_dvd_pow p hjv) hpv_dvd
    have hrem : n % p ^ j < p ^ j := Nat.mod_lt n (pow_pos hp.pos j)
    have hm2 : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have h1 : (3 * (n % p ^ j) + 1) % p ^ j = 0 := by
      have h2 : (3 * n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simpa [Nat.add_mod, Nat.mul_mod] using h2
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
    have hc12 : c = 1 ∨ c = 2 := by
      rcases c with _ | _ | _ | c
      · omega
      · left; rfl
      · right; rfl
      · nlinarith
    unfold delta
    rcases hc12 with rfl | rfl
    · have h30r : 30 * (n % p ^ j) + 10 = 10 * p ^ j := by omega
      have hm4 : 4 ≤ p ^ j := by
        by_contra hlt
        have h3nd : ¬ (3 ∣ p ^ j) := by
          intro h3; exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)).symm
        omega
      have hq_lo : 7 ≤ (30 * (n % p ^ j)) / p ^ j :=
        (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by omega)
      have hq_hi : (30 * (n % p ^ j)) / p ^ j < 10 :=
        (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by omega)
      have hvals : (30 * (n % p ^ j)) / p ^ j = 7 ∨ (30 * (n % p ^ j)) / p ^ j = 8 ∨
          (30 * (n % p ^ j)) / p ^ j = 9 := by omega
      rcases hvals with hq | hq | hq <;> rw [hq] <;> decide
    · have h30r : 30 * (n % p ^ j) + 10 = 20 * p ^ j := by omega
      have hm11 : 11 ≤ p ^ j := by
        by_contra hlt
        have h3nd : ¬ (3 ∣ p ^ j) := by
          intro h3; exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)).symm
        have hmod3 : p ^ j % 3 = 2 := by omega
        omega
      have hq : (30 * (n % p ^ j)) / p ^ j = 19 := by
        have h1 : 19 ≤ (30 * (n % p ^ j)) / p ^ j :=
          (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by omega)
        have h2 : (30 * (n % p ^ j)) / p ^ j < 20 :=
          (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by omega)
        omega
      rw [hq]; decide
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 30 * n < p ^ b ∧ v + 3 < b :=
    ⟨30 * n + v + 6, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt), by omega⟩
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨k, hk2, hk_lo, hk_hi, hk_delta, hkm1_delta⟩ := exists_pow_two_pair_delta_one n hn1
    have hk_lt_b : k < b := by
      by_contra hge
      have : 2 ^ b ≤ 2 ^ k := pow_le_pow_right₀ (by decide) (by omega)
      omega
    have hv_lt_km1 : v < k - 1 := by
      have h2v : 2 ^ v ≤ 3 * n + 1 := Nat.le_of_dvd (by omega) hpv_dvd
      have h2k1 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ]; ring
      by_contra hge
      have : 2 ^ (k - 1) ≤ 2 ^ v := pow_le_pow_right₀ (by decide) (by omega)
      omega
    let base : Finset ℕ := (Finset.Icc 1 v).filter (fun i => i ≠ 1 ∧ i ≠ 3)
    let S : Finset ℕ := base ∪ {k - 1, k}
    have hdisj : Disjoint base ({k - 1, k} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx
      simp only [base, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      omega
    have hS_sub : S ⊆ Finset.Ico 1 b := by
      intro i hi
      simp only [S, base, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_Ico]
      rcases hi with ⟨⟨h1, h2⟩, _⟩ | rfl | rfl <;> omega
    have hS_delta : ∀ i ∈ S, delta (2 ^ i) (n % 2 ^ i) = 1 := by
      intro i hi
      simp only [S, base, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with ⟨⟨h1, h2⟩, hne1, hne3⟩ | rfl | rfl
      · refine hdelta_3 i h1 h2 ⟨?_, ?_, ?_⟩
        · by_contra h; have : i = 1 := by
            by_contra hne; have : 4 ≤ 2 ^ i := le_trans (by decide : 4 ≤ 2 ^ 2) (pow_le_pow_right₀ (by decide) (by omega)); omega
          omega
        · have : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega); omega
        · by_contra h
          have : i = 3 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · interval_cases i <;> omega
            · have : 16 ≤ 2 ^ i := le_trans (by decide : 16 ≤ 2 ^ 4) (pow_le_pow_right₀ (by decide) (by omega)); omega
          omega
      · exact hkm1_delta
      · exact hk_delta
    have hbase_ge : v - 2 ≤ base.card := by
      have hsub : (Finset.Icc 1 v) \ {1, 3} ⊆ base := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
          base, Finset.mem_filter] at hx ⊢
        omega
      have hcard_sdiff : (Finset.Icc 1 v).card - ({1, 3} : Finset ℕ).card ≤
          ((Finset.Icc 1 v) \ {1, 3}).card := Finset.le_card_sdiff _ _
      have hcard_le := Finset.card_le_card hsub
      simp only [Nat.card_Icc, Finset.card_pair (by decide : (1 : ℕ) ≠ 3)] at hcard_sdiff
      omega
    have hcard : v ≤ S.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (by omega : k - 1 ≠ k)]
      omega
    have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
    omega
  · by_cases hp5 : p = 5
    · subst hp5
      obtain ⟨k, hk1, hk_lo, hk_hi, hk_delta⟩ := exists_pow_five_delta_one n hn1
      have hk_lt_b : k < b := by
        by_contra hge
        have : 5 ^ b ≤ 5 ^ k := pow_le_pow_right₀ (by decide) (by omega)
        omega
      have hv_lt_k : v < k := by
        have h5v : 5 ^ v ≤ 3 * n + 1 := Nat.le_of_dvd (by omega) hpv_dvd
        have h5k1 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ]; ring
        by_contra hge
        have : 5 ^ k ≤ 5 ^ v := pow_le_pow_right₀ (by decide) (by omega)
        omega
      let S : Finset ℕ := insert k (Finset.Icc 2 v)
      have hk_not : k ∉ Finset.Icc 2 v := by simp only [Finset.mem_Icc]; omega
      have hS_sub : S ⊆ Finset.Ico 1 b := by
        intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
        simp only [Finset.mem_Ico]; rcases hi with rfl | ⟨h1, h2⟩ <;> omega
      have hS_delta : ∀ i ∈ S, delta (5 ^ i) (n % 5 ^ i) = 1 := by
        intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
        rcases hi with rfl | ⟨h1, h2⟩
        · exact hk_delta
        · have h25 : 25 ≤ 5 ^ i := le_trans (by decide : 25 ≤ 5 ^ 2) (pow_le_pow_right₀ (by decide) h1)
          exact hdelta_3 i (by omega) h2 ⟨by omega, by omega, by omega⟩
      have hcard : S.card = v := by
        rw [Finset.card_insert_of_notMem hk_not, Nat.card_Icc]; omega
      have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
      omega
    · have hp7 : 7 ≤ p := by
        have := hp.two_le
        by_contra hlt
        interval_cases p <;> first | exact absurd hp (by decide) | simp_all
      let S : Finset ℕ := Finset.Icc 1 v
      have hS_sub : S ⊆ Finset.Ico 1 b := by
        intro i hi; simp only [S, Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; omega
      have hS_delta : ∀ i ∈ S, delta (p ^ i) (n % p ^ i) = 1 := by
        intro i hi; simp only [S, Finset.mem_Icc] at hi
        have hge7 : 7 ≤ p ^ i := le_trans hp7 (Nat.le_self_pow (by omega) p)
        have hne8 : p ^ i ≠ 8 := by
          intro h8
          have h2 : 2 ∣ p ^ i := by omega
          have := (by decide : Nat.Prime 2).dvd_of_dvd_pow h2
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp this
          omega
        exact hdelta_3 i hi.1 hi.2 ⟨by omega, by omega, hne8⟩
      have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
      simp only [S, Nat.card_Icc] at this
      omega


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: "a(n)/(5*n + 1) ... [is an] integer for all n (checked up to n = 1000)."
- _Peter Bala_, Aug 28 2025
-/
@[category research solved, AMS 11]
theorem a_dvd_five_mul_add_one (n : ℕ) :
    (5 * (n : ℤ) + 1) ∣ (a n : ℤ) := by
  suffices hnat : (5 * n + 1) ∣ a n by
    exact_mod_cast Int.natCast_dvd_natCast.mpr hnat
  by_cases hn0 : n = 0
  · subst hn0; decide
  have hn1 : 1 ≤ n := by omega
  apply dvd_of_forall_prime_padicValNat (by omega) (a_pos n).ne'
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (5 * n + 1)
  by_cases hv0 : v = 0
  · omega
  have hpv_dvd : p ^ v ∣ 5 * n + 1 := pow_padicValNat_dvd
  have hp_ne5 : p ≠ 5 := by
    intro h5; subst h5
    have : 5 ∣ 5 * n + 1 := dvd_trans (dvd_pow_self 5 hv0) hpv_dvd
    omega
  have hdelta_ge7 : ∀ j : ℕ, 1 ≤ j → j ≤ v → 7 ≤ p ^ j →
      delta (p ^ j) (n % p ^ j) = 1 := by
    intro j hj1 hjv h7
    have hdvd : p ^ j ∣ 5 * n + 1 := dvd_trans (pow_dvd_pow p hjv) hpv_dvd
    have hrem : n % p ^ j < p ^ j := Nat.mod_lt n (pow_pos hp.pos j)
    have h1 : (5 * (n % p ^ j) + 1) % p ^ j = 0 := by
      have h2 : (5 * n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simpa [Nat.add_mod, Nat.mul_mod] using h2
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
    have hc_vals : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
      rcases c with _ | _ | _ | _ | _ | c
      · omega
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
      · nlinarith
    unfold delta
    rcases hc_vals with rfl | rfl | rfl | rfl
    · have hq : (30 * (n % p ^ j)) / p ^ j = 5 := by
        have h1 : 5 ≤ (30 * (n % p ^ j)) / p ^ j := (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by omega)
        have h2 : (30 * (n % p ^ j)) / p ^ j < 6 := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by omega)
        omega
      rw [hq]; decide
    · have hq : (30 * (n % p ^ j)) / p ^ j = 11 := by
        have h1 : 11 ≤ (30 * (n % p ^ j)) / p ^ j := (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by omega)
        have h2 : (30 * (n % p ^ j)) / p ^ j < 12 := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by omega)
        omega
      rw [hq]; decide
    · have hq : (30 * (n % p ^ j)) / p ^ j = 17 := by
        have h1 : 17 ≤ (30 * (n % p ^ j)) / p ^ j := (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by omega)
        have h2 : (30 * (n % p ^ j)) / p ^ j < 18 := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by omega)
        omega
      rw [hq]; decide
    · have hq : (30 * (n % p ^ j)) / p ^ j = 23 := by
        have h1 : 23 ≤ (30 * (n % p ^ j)) / p ^ j := (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by omega)
        have h2 : (30 * (n % p ^ j)) / p ^ j < 24 := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by omega)
        omega
      rw [hq]; decide
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 30 * n < p ^ b ∧ v + 3 < b :=
    ⟨30 * n + v + 6, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt), by omega⟩
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨k, hk2, hk_lo, hk_hi, hk_delta, hkm1_delta⟩ := exists_pow_two_pair_delta_one n hn1
    have hk_lt_b : k < b := by
      by_contra hge
      have : 2 ^ b ≤ 2 ^ k := pow_le_pow_right₀ (by decide) (by omega)
      omega
    have hv_lt_km1 : v < k - 1 := by
      have h2v : 2 ^ v ≤ 5 * n + 1 := Nat.le_of_dvd (by omega) hpv_dvd
      have h2k1 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ]; ring
      by_contra hge
      have : 2 ^ (k - 1) ≤ 2 ^ v := pow_le_pow_right₀ (by decide) (by omega)
      omega
    let S : Finset ℕ := (Finset.Icc 3 v) ∪ {k - 1, k}
    have hdisj : Disjoint (Finset.Icc 3 v) ({k - 1, k} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      omega
    have hS_sub : S ⊆ Finset.Ico 1 b := by
      intro i hi
      simp only [S, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_Ico]
      rcases hi with ⟨h1, h2⟩ | rfl | rfl <;> omega
    have hS_delta : ∀ i ∈ S, delta (2 ^ i) (n % 2 ^ i) = 1 := by
      intro i hi
      simp only [S, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with ⟨h1, h2⟩ | rfl | rfl
      · exact hdelta_ge7 i (by omega) h2
          (le_trans (by decide : 7 ≤ 2 ^ 3) (pow_le_pow_right₀ (by decide) h1))
      · exact hkm1_delta
      · exact hk_delta
    have hcard : v ≤ S.card := by
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc,
        Finset.card_pair (by omega : k - 1 ≠ k)]
      omega
    have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      obtain ⟨k, hk1, hk_lo, hk_hi, hk_delta⟩ := exists_pow_three_delta_one n hn1
      have hk_lt_b : k < b := by
        by_contra hge
        have : 3 ^ b ≤ 3 ^ k := pow_le_pow_right₀ (by decide) (by omega)
        omega
      have hv_lt_k : v < k := by
        have h3v : 3 ^ v ≤ 5 * n + 1 := Nat.le_of_dvd (by omega) hpv_dvd
        have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
        by_contra hge
        have : 3 ^ k ≤ 3 ^ v := pow_le_pow_right₀ (by decide) (by omega)
        omega
      let S : Finset ℕ := insert k (Finset.Icc 2 v)
      have hk_not : k ∉ Finset.Icc 2 v := by simp only [Finset.mem_Icc]; omega
      have hS_sub : S ⊆ Finset.Ico 1 b := by
        intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
        simp only [Finset.mem_Ico]; rcases hi with rfl | ⟨h1, h2⟩ <;> omega
      have hS_delta : ∀ i ∈ S, delta (3 ^ i) (n % 3 ^ i) = 1 := by
        intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
        rcases hi with rfl | ⟨h1, h2⟩
        · exact hk_delta
        · exact hdelta_ge7 i (by omega) h2
            (le_trans (by decide : 7 ≤ 3 ^ 2) (pow_le_pow_right₀ (by decide) h1))
      have hcard : S.card = v := by
        rw [Finset.card_insert_of_notMem hk_not, Nat.card_Icc]; omega
      have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
      omega
    · have hp7 : 7 ≤ p := by
        have := hp.two_le
        by_contra hlt
        interval_cases p <;> first | exact absurd hp (by decide) | simp_all
      let S : Finset ℕ := Finset.Icc 1 v
      have hS_sub : S ⊆ Finset.Ico 1 b := by
        intro i hi; simp only [S, Finset.mem_Icc] at hi; simp only [Finset.mem_Ico]; omega
      have hS_delta : ∀ i ∈ S, delta (p ^ i) (n % p ^ i) = 1 := by
        intro i hi; simp only [S, Finset.mem_Icc] at hi
        exact hdelta_ge7 i hi.1 hi.2
          (le_trans hp7 (Nat.le_self_pow (by omega) p))
      have := padicValNat_ge_card_delta hp hb.1 S hS_sub hS_delta
      simp only [S, Nat.card_Icc] at this
      omega


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: "42*a(n)/((2*n + 1)*(3*n + 1)*(5*n + 1)) [is an] integer for all n
(checked up to n = 1000)." - _Peter Bala_, Aug 28 2025
-/
@[category research solved, AMS 11]
theorem forty_two_mul_a_dvd_product (n : ℕ) :
    ((2 * (n : ℤ) + 1) * (3 * (n : ℤ) + 1) * (5 * (n : ℤ) + 1)) ∣
      42 * (a n : ℤ) := by
  suffices hnat : ((2 * n + 1) * (3 * n + 1) * (5 * n + 1)) ∣ 42 * a n by
    exact_mod_cast Int.natCast_dvd_natCast.mpr hnat
  have h2 : (2 * n + 1) ∣ 7 * a n := by
    have := seven_mul_a_dvd_two_mul_add_one n
    exact_mod_cast this
  have h3 : (3 * n + 1) ∣ a n := by
    have := a_dvd_three_mul_add_one n
    exact_mod_cast this
  have h5 : (5 * n + 1) ∣ a n := by
    have := a_dvd_five_mul_add_one n
    exact_mod_cast this
  apply dvd_of_forall_prime_padicValNat (by positivity) (by have := a_pos n; omega)
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by decide) (a_pos n).ne']
  have hv2 : padicValNat p (2 * n + 1) ≤ padicValNat p 7 + padicValNat p (a n) := by
    have := padicValNat_le_of_dvd (p := p) (by have := a_pos n; omega) h2
    rwa [padicValNat.mul (by decide) (a_pos n).ne'] at this
  have hv3 : padicValNat p (3 * n + 1) ≤ padicValNat p (a n) :=
    padicValNat_le_of_dvd (a_pos n).ne' h3
  have hv5 : padicValNat p (5 * n + 1) ≤ padicValNat p (a n) :=
    padicValNat_le_of_dvd (a_pos n).ne' h5
  by_cases hp2 : p = 2
  · subst hp2
    have h42 : 1 ≤ padicValNat 2 42 :=
      (padicValNat_dvd_iff_le (by decide)).mp (by decide : 2 ^ 1 ∣ 42)
    have ha0 : padicValNat 2 (2 * n + 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (by omega)
    have hmin : min (padicValNat 2 (3 * n + 1)) (padicValNat 2 (5 * n + 1)) ≤ 1 := by
      by_contra hgt
      have h4_3 : 4 ∣ 3 * n + 1 :=
        dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ padicValNat 2 (3 * n + 1))) pow_padicValNat_dvd
      have h4_5 : 4 ∣ 5 * n + 1 :=
        dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ padicValNat 2 (5 * n + 1))) pow_padicValNat_dvd
      omega
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      have h42 : 1 ≤ padicValNat 3 42 :=
        (padicValNat_dvd_iff_le (by decide)).mp (by decide : 3 ^ 1 ∣ 42)
      have hb0 : padicValNat 3 (3 * n + 1) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by omega)
      have h7_0 : padicValNat 3 7 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      have hmin : min (padicValNat 3 (2 * n + 1)) (padicValNat 3 (5 * n + 1)) ≤ 1 := by
        by_contra hgt
        have h9_2 : 9 ∣ 2 * n + 1 :=
          dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ padicValNat 3 (2 * n + 1))) pow_padicValNat_dvd
        have h9_5 : 9 ∣ 5 * n + 1 :=
          dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ padicValNat 3 (5 * n + 1))) pow_padicValNat_dvd
        omega
      omega
    · have h42_ge : padicValNat p 7 ≤ padicValNat p 42 :=
        padicValNat_le_of_dvd (by decide) (by decide : 7 ∣ 42)
      -- For p ∉ {2, 3}, p divides at most one of 2n+1, 3n+1, 5n+1
      have h_ab : padicValNat p (2 * n + 1) = 0 ∨ padicValNat p (3 * n + 1) = 0 := by
        by_contra h
        push Not at h
        have hd1 : p ∣ 2 * n + 1 := dvd_trans (dvd_pow_self p h.1) pow_padicValNat_dvd
        have hd2 : p ∣ 3 * n + 1 := dvd_trans (dvd_pow_self p h.2) pow_padicValNat_dvd
        have h1 : p ∣ 3 * (2 * n + 1) - 2 * (3 * n + 1) :=
          Nat.dvd_sub (dvd_mul_of_dvd_right hd1 3) (dvd_mul_of_dvd_right hd2 2)
        have heq : 3 * (2 * n + 1) - 2 * (3 * n + 1) = 1 := by omega
        rw [heq] at h1
        exact hp.not_dvd_one h1
      have h_ac : padicValNat p (2 * n + 1) = 0 ∨ padicValNat p (5 * n + 1) = 0 := by
        by_contra h
        push Not at h
        have hd1 : p ∣ 2 * n + 1 := dvd_trans (dvd_pow_self p h.1) pow_padicValNat_dvd
        have hd2 : p ∣ 5 * n + 1 := dvd_trans (dvd_pow_self p h.2) pow_padicValNat_dvd
        have h1 : p ∣ 5 * (2 * n + 1) - 2 * (5 * n + 1) :=
          Nat.dvd_sub (dvd_mul_of_dvd_right hd1 5) (dvd_mul_of_dvd_right hd2 2)
        have heq : 5 * (2 * n + 1) - 2 * (5 * n + 1) = 3 := by omega
        rw [heq] at h1
        have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h1
        exact hp3 this
      have h_bc : padicValNat p (3 * n + 1) = 0 ∨ padicValNat p (5 * n + 1) = 0 := by
        by_contra h
        push Not at h
        have hd1 : p ∣ 3 * n + 1 := dvd_trans (dvd_pow_self p h.1) pow_padicValNat_dvd
        have hd2 : p ∣ 5 * n + 1 := dvd_trans (dvd_pow_self p h.2) pow_padicValNat_dvd
        have h1 : p ∣ 5 * (3 * n + 1) - 3 * (5 * n + 1) :=
          Nat.dvd_sub (dvd_mul_of_dvd_right hd1 5) (dvd_mul_of_dvd_right hd2 3)
        have heq : 5 * (3 * n + 1) - 3 * (5 * n + 1) = 2 := by omega
        rw [heq] at h1
        have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h1
        exact hp2 this
      omega


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: "More generally, for r >= 1, we conjecture that there exists a constant D(r) such that
D(r)*a(n)/Product_{i = 1..r, i coprime to 30} (30*n - i) is integral for all n."
- _Peter Bala_, Aug 28 2025
-/
@[category research solved, AMS 11]
theorem general_divisibility (r : ℕ) (hr : 1 ≤ r) :
    ∃ D : ℤ, 0 < D ∧ ∀ n : ℕ, (divisorProduct n r) ∣ (D * (a n : ℤ)) := by
  let D_nat : ℕ := (r.factorial) ^ r
  refine ⟨(D_nat : ℤ), by positivity, fun n => ?_⟩
  rw [← Int.natAbs_dvd_natAbs]
  have hprod_natAbs : (divisorProduct n r).natAbs =
      ∏ i ∈ coprimeIndices r, (30 * (n : ℤ) - (i : ℤ)).natAbs := by
    unfold divisorProduct
    exact map_prod Int.natAbsHom _ _
  rw [hprod_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have hfac_pos : ∀ i ∈ coprimeIndices r, 0 < (30 * (n : ℤ) - (i : ℤ)).natAbs := by
    intro i hi
    simp only [coprimeIndices, Finset.mem_filter, Finset.mem_range] at hi
    rw [Int.natAbs_pos]
    intro heq
    have h30 : (30 : ℤ) ∣ (i : ℤ) := ⟨(n : ℤ), by omega⟩
    have h30n : 30 ∣ i := Int.natCast_dvd_natCast.mp h30
    have hg : 30 ∣ Nat.gcd i 30 := Nat.dvd_gcd h30n dvd_rfl
    rw [hi.2.2] at hg
    omega
  have hprod_ne : (∏ i ∈ coprimeIndices r, (30 * (n : ℤ) - (i : ℤ)).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => (hfac_pos i hi).ne'
  apply dvd_of_forall_prime_padicValNat hprod_ne (by have := a_pos n; positivity)
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  dsimp only [D_nat]
  rw [padicValNat.mul (by positivity) (a_pos n).ne',
    padicValNat.pow,
    padicValNat_prod (fun i hi => (hfac_pos i hi).ne')]
  obtain ⟨b, hb1, hb2, hb3⟩ :
      ∃ b : ℕ, 30 * n < p ^ b ∧ r < p ^ b ∧
        ∀ i ∈ coprimeIndices r, (30 * (n : ℤ) - (i : ℤ)).natAbs < p ^ b := by
    refine ⟨30 * n + r + 10, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt),
      lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt), fun i hi => ?_⟩
    simp only [coprimeIndices, Finset.mem_filter, Finset.mem_range] at hi
    exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.one_lt)
  have h_lhs : (∑ i ∈ coprimeIndices r, padicValNat p (30 * (n : ℤ) - (i : ℤ)).natAbs) =
      ∑ j ∈ Finset.Ico 1 b,
        ((coprimeIndices r).filter (fun i : ℕ => p ^ j ∣ (30 * (n : ℤ) - (i : ℤ)).natAbs)).card := by
    trans ∑ i ∈ coprimeIndices r,
      ((Finset.Ico 1 b).filter (fun j => p ^ j ∣ (30 * (n : ℤ) - (i : ℤ)).natAbs)).card
    · refine Finset.sum_congr rfl fun i hi =>
        padicValNat_eq_card_dvd hp (hfac_pos i hi) (hb3 i hi)
    · simp only [Finset.card_filter]
      exact Finset.sum_comm
  rw [h_lhs]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 b) (fun j => p ^ j ≤ r)
    (fun j => ((coprimeIndices r).filter
      (fun i : ℕ => p ^ j ∣ (30 * (n : ℤ) - (i : ℤ)).natAbs)).card)
  rw [← hsplit]
  have hcop_card : (coprimeIndices r).card ≤ r := by
    have hsub : coprimeIndices r ⊆ Finset.Icc 1 r := by
      intro i hi
      simp only [coprimeIndices, Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    calc (coprimeIndices r).card ≤ (Finset.Icc 1 r).card := Finset.card_le_card hsub
      _ = r := by simp
  -- Low prime powers (p^j ≤ r) absorbed by D_nat = (r!)^r
  have hlow : (∑ j ∈ (Finset.Ico 1 b).filter (fun j => p ^ j ≤ r),
      ((coprimeIndices r).filter
        (fun i : ℕ => p ^ j ∣ (30 * (n : ℤ) - (i : ℤ)).natAbs)).card) ≤
      r * padicValNat p r.factorial := by
    have hbpos : 0 < b := by cases b with | zero => simp at hb2; omega | succ _ => omega
    rw [padicValNat_factorial_of_lt hbpos hb2, Finset.mul_sum]
    calc _ ≤ ∑ j ∈ (Finset.Ico 1 b).filter (fun j => p ^ j ≤ r), r * (r / p ^ j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_filter] at hj
          have hcard_le : ((coprimeIndices r).filter
              (fun i : ℕ => p ^ j ∣ (30 * (n : ℤ) - (i : ℤ)).natAbs)).card ≤ r :=
            le_trans (Finset.card_filter_le _ _) hcop_card
          have hdiv_ge : 1 ≤ r / p ^ j :=
            (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by omega)
          nlinarith
      _ ≤ ∑ j ∈ Finset.Ico 1 b, r * (r / p ^ j) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- High prime powers (p^j > r) divide at most one factor and yield delta = 1
  have hhigh : (∑ j ∈ (Finset.Ico 1 b).filter (fun j => ¬ p ^ j ≤ r),
      ((coprimeIndices r).filter
        (fun i : ℕ => p ^ j ∣ (30 * (n : ℤ) - (i : ℤ)).natAbs)).card) ≤
      padicValNat p (a n) := by
    rw [padicValNat_a_eq n p b hp hb1]
    calc _ ≤ ∑ j ∈ (Finset.Ico 1 b).filter (fun j => ¬ p ^ j ≤ r),
            delta (p ^ j) (n % p ^ j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_filter] at hj
          have hgt : r < p ^ j := by omega
          by_cases hemp : ((coprimeIndices r).filter
              (fun i : ℕ => p ^ j ∣ (30 * (n : ℤ) - (i : ℤ)).natAbs)).card = 0
          · rw [hemp]; exact Nat.zero_le _
          · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
            simp only [Finset.mem_filter, coprimeIndices, Finset.mem_range] at hi₀
            have huniq : ((coprimeIndices r).filter
                (fun i : ℕ => p ^ j ∣ (30 * (n : ℤ) - (i : ℤ)).natAbs)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun i₁ h1 i₂ h2 => ?_
              simp only [Finset.mem_filter, coprimeIndices, Finset.mem_range] at h1 h2
              have hd1 : (p ^ j : ℤ) ∣ 30 * (n : ℤ) - (i₁ : ℤ) := Int.ofNat_dvd_left.mpr h1.2
              have hd2 : (p ^ j : ℤ) ∣ 30 * (n : ℤ) - (i₂ : ℤ) := Int.ofNat_dvd_left.mpr h2.2
              have hsub : (p ^ j : ℤ) ∣ (i₂ : ℤ) - (i₁ : ℤ) := by
                have := dvd_sub hd1 hd2
                rwa [show (30 * (n : ℤ) - (i₁ : ℤ)) - (30 * (n : ℤ) - (i₂ : ℤ)) = (i₂ : ℤ) - (i₁ : ℤ) by ring] at this
              have habs : p ^ j ∣ ((i₂ : ℤ) - (i₁ : ℤ)).natAbs :=
                Int.ofNat_dvd_left.mp hsub
              by_contra hne
              have hpos_abs : 0 < ((i₂ : ℤ) - (i₁ : ℤ)).natAbs := by
                rw [Int.natAbs_pos]; omega
              have hle := Nat.le_of_dvd hpos_abs habs
              omega
            have hdelta1 : delta (p ^ j) (n % p ^ j) = 1 := by
              set m := p ^ j
              have hrem : n % m < m := Nat.mod_lt n (pow_pos hp.pos j)
              have hd_int : (m : ℤ) ∣ 30 * (n : ℤ) - (i₀ : ℤ) :=
                Int.ofNat_dvd_left.mpr hi₀.2
              have hd_rem : (m : ℤ) ∣ 30 * ((n % m : ℕ) : ℤ) - (i₀ : ℤ) := by
                have hdecomp : (n : ℤ) = (m : ℤ) * (n / m : ℕ) + (n % m : ℕ) := by
                  exact_mod_cast (Nat.div_add_mod n m).symm
                have hdiff : 30 * ((n % m : ℕ) : ℤ) - (i₀ : ℤ) =
                    (30 * (n : ℤ) - (i₀ : ℤ)) - (m : ℤ) * (30 * (n / m : ℕ)) := by
                  linarith
                rw [hdiff]
                exact dvd_sub hd_int (dvd_mul_right _ _)
              obtain ⟨q, hq⟩ := hd_rem
              have hq_nonneg : 0 ≤ q := by
                by_contra hlt
                have : q ≤ -1 := by omega
                nlinarith
              lift q to ℕ using hq_nonneg
              have h30r_z : ((30 * (n % m) : ℕ) : ℤ) = ((m * q + i₀ : ℕ) : ℤ) := by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; linarith
              have h30r : 30 * (n % m) = m * q + i₀ := Int.ofNat.inj h30r_z
              have hq_eq : (30 * (n % m)) / m = q := by
                rw [h30r, Nat.mul_add_div (pow_pos hp.pos j), Nat.div_eq_of_lt (by omega)]
                omega
              have hq_lt : q < 30 := by
                rw [← hq_eq]
                exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos j)).mpr (by omega)
              have hcop : Nat.gcd q 30 = 1 :=
                coprime_of_mul_add_eq_thirty_mul h30r hi₀.1.2.2
              unfold delta
              rw [hq_eq]
              exact deltaQ_eq_one_of_coprime hq_lt hcop
            omega
      _ ≤ ∑ j ∈ Finset.Ico 1 b, delta (p ^ j) (n % p ^ j) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega


end OeisA211417