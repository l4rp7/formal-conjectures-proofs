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
# Verified Solution: `ThabitNumber.thabit_amicable_rule`

Source shard: `FormalConjectures/Wikipedia/ThabitNumber.lean`
Theorem solved: `ThabitNumber.thabit_amicable_rule` (Thābit ibn Qurra's amicable number theorem).
Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

namespace ThabitNumber

open scoped ArithmeticFunction.sigma

/-- The $n$-th **Thabit number** of the first kind, $K_n = 3 \cdot 2^n - 1$. -/
def thabitNumber (n : ℕ) : ℕ := 3 * 2 ^ n - 1

private lemma sigma_one_two_pow (n : ℕ) : σ 1 (2 ^ n) = 2 ^ (n + 1) - 1 := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow Nat.prime_two]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, pow_one]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp [add_comm]

private lemma coprime_two_pow_of_odd (n m : ℕ) (hm : Odd m) : (2 ^ n).Coprime m := by
  refine Nat.Coprime.pow_left n ?_
  rw [Nat.prime_two.coprime_iff_not_dvd]
  exact Nat.not_even_iff_odd.mpr hm |>.imp fun h => even_iff_two_dvd.mpr h

/--
**Thābit ibn Qurra's amicable number theorem** [Bo72]: for $n \ge 2$, if $K_{n-1}$, $K_n$, and
$9 \cdot 2^{2n - 1} - 1$ are all prime, then $2^n K_{n-1} K_n$ and $2^n (9 \cdot 2^{2n - 1} - 1)$
form an amicable pair.
-/
@[category textbook, AMS 11]
theorem thabit_amicable_rule {n : ℕ} (hn : 2 ≤ n) (hp : (thabitNumber (n - 1)).Prime)
    (hq : (thabitNumber n).Prime) (hr : (9 * 2 ^ (2 * n - 1) - 1).Prime) :
    IsAmicable (2 ^ n * thabitNumber (n - 1) * thabitNumber n)
      (2 ^ n * (9 * 2 ^ (2 * n - 1) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  set t : ℕ := 2 ^ m
  have ht : 2 ≤ t := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa [t] using this
  have h2n : 2 ^ (m + 1) = 2 * t := by simp [t, pow_succ, mul_comm]
  have h2n1 : 2 ^ (m + 1 + 1) = 4 * t := by
    calc 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
      _ = 4 * t := by rw [h2n]; ring
  have h22n1 : 2 ^ (2 * (m + 1) - 1) = 2 * t ^ 2 := by
    have hexp : 2 * (m + 1) - 1 = m * 2 + 1 := by omega
    rw [hexp, pow_succ, pow_mul, mul_comm]
  have hp_eq : thabitNumber (m + 1 - 1) = 3 * t - 1 := by
    simp [thabitNumber, t]
  have hq_eq : thabitNumber (m + 1) = 6 * t - 1 := by
    simp only [thabitNumber, h2n]; ring_nf
  have hr_eq : 9 * 2 ^ (2 * (m + 1) - 1) - 1 = 18 * t ^ 2 - 1 := by
    rw [h22n1]; ring_nf
  have hp_odd : Odd (thabitNumber (m + 1 - 1)) := by
    rw [hp_eq]
    refine ⟨(3 * t - 2) / 2, ?_⟩
    have ht_even : 2 ∣ t := dvd_pow_self 2 (by omega : m ≠ 0)
    rcases ht_even with ⟨u, hu⟩
    omega
  have hq_odd : Odd (thabitNumber (m + 1)) := by
    rw [hq_eq]
    exact ⟨3 * t - 1, by omega⟩
  have hr_odd : Odd (9 * 2 ^ (2 * (m + 1) - 1) - 1) := by
    rw [hr_eq]
    have h9 : 1 ≤ 9 * t ^ 2 := by nlinarith
    exact ⟨9 * t ^ 2 - 1, by omega⟩
  have hcop_2p : (2 ^ (m + 1)).Coprime (thabitNumber (m + 1 - 1)) :=
    coprime_two_pow_of_odd _ _ hp_odd
  have hcop_2q : (2 ^ (m + 1)).Coprime (thabitNumber (m + 1)) :=
    coprime_two_pow_of_odd _ _ hq_odd
  have hcop_2r : (2 ^ (m + 1)).Coprime (9 * 2 ^ (2 * (m + 1) - 1) - 1) :=
    coprime_two_pow_of_odd _ _ hr_odd
  have hp_lt_q : thabitNumber (m + 1 - 1) < thabitNumber (m + 1) := by
    rw [hp_eq, hq_eq]; omega
  have hcop_pq : (thabitNumber (m + 1 - 1)).Coprime (thabitNumber (m + 1)) :=
    (Nat.coprime_primes hp hq).mpr (ne_of_lt hp_lt_q)
  have hcop_2pq : (2 ^ (m + 1) * thabitNumber (m + 1 - 1)).Coprime (thabitNumber (m + 1)) :=
    hcop_2q.mul_left hcop_pq
  have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hsig_a :
      σ 1 (2 ^ (m + 1) * thabitNumber (m + 1 - 1) * thabitNumber (m + 1)) =
        (4 * t - 1) * (3 * t) * (6 * t) := by
    rw [hmul.map_mul_of_coprime hcop_2pq, hmul.map_mul_of_coprime hcop_2p,
      sigma_one_two_pow, sigma_one_prime hp, sigma_one_prime hq, h2n1, hp_eq, hq_eq]
    have h3t : 1 ≤ 3 * t := by omega
    have h6t : 1 ≤ 6 * t := by omega
    rw [Nat.sub_add_cancel h3t, Nat.sub_add_cancel h6t]
  have hsig_b :
      σ 1 (2 ^ (m + 1) * (9 * 2 ^ (2 * (m + 1) - 1) - 1)) =
        (4 * t - 1) * (18 * t ^ 2) := by
    rw [hmul.map_mul_of_coprime hcop_2r, sigma_one_two_pow, sigma_one_prime hr, h2n1, hr_eq]
    have h18 : 1 ≤ 18 * t ^ 2 := by nlinarith
    rw [Nat.sub_add_cancel h18]
  rw [isAmicable_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsig_a, h2n, hp_eq, hq_eq, hr_eq]
    zify [show 1 ≤ 4 * t by omega, show 1 ≤ 3 * t by omega,
          show 1 ≤ 6 * t by omega, show 1 ≤ 18 * t ^ 2 by nlinarith]
    ring
  · rw [hsig_b, h2n, hp_eq, hq_eq, hr_eq]
    zify [show 1 ≤ 4 * t by omega, show 1 ≤ 3 * t by omega,
          show 1 ≤ 6 * t by omega, show 1 ≤ 18 * t ^ 2 by nlinarith]
    ring
  · rw [h2n, hp_eq, hq_eq, hr_eq]
    intro heq
    have h1 : (3 * t - 1) * (6 * t - 1) < 18 * t ^ 2 - 1 := by
      zify [show 1 ≤ 3 * t by omega, show 1 ≤ 6 * t by omega, show 1 ≤ 18 * t ^ 2 by nlinarith]
      nlinarith
    have hlt : 2 * t * (3 * t - 1) * (6 * t - 1) < 2 * t * (18 * t ^ 2 - 1) := by
      calc 2 * t * (3 * t - 1) * (6 * t - 1)
          = 2 * t * ((3 * t - 1) * (6 * t - 1)) := by ring
        _ < 2 * t * (18 * t ^ 2 - 1) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    omega

end ThabitNumber
