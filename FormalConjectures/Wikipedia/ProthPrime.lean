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
# Verified Solution: `ProthPrime.proth_primality_criterion`

Source shard: `FormalConjectures/Wikipedia/ProthPrime.lean`
Theorem solved: `ProthPrime.proth_primality_criterion` (Proth's primality theorem, 1878).
Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

namespace ProthPrime

/-- An integer $N$ is a **Proth number** if $N = k \cdot 2^n + 1$ for some odd $k$ and $n \ge 1$
with $k < 2^n$. -/
def IsProthNumber (N : ℕ) : Prop :=
  ∃ k n : ℕ, Odd k ∧ 1 ≤ n ∧ k < 2 ^ n ∧ N = k * 2 ^ n + 1

private lemma two_pow_dvd_of_dvd_mul_not_dvd_pred {d k n : ℕ} (hn : 1 ≤ n) (hk : Odd k)
    (hdvd : d ∣ k * 2 ^ n) (hndvd : ¬ d ∣ k * 2 ^ (n - 1)) : 2 ^ n ∣ d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hndvd (by
      have : k * 2 ^ n = 0 := zero_dvd_iff.mp hdvd
      have hk0 : k ≠ 0 := Nat.ne_of_gt hk.pos
      have h20 : 2 ^ n ≠ 0 := pow_ne_zero n (by omega)
      exact absurd this (mul_ne_zero hk0 h20))
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk.pos
  have hk_fact2 : k.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2
    exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr h2)
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0]
  by_contra hlt
  push Not at hlt
  apply hndvd
  rw [← Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hk0 (pow_ne_zero _ (by omega)))]
  have hle_full := (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hk0 (pow_ne_zero _ (by omega)))).mpr hdvd
  intro q
  by_cases hq : q = 2
  · subst hq
    rw [Nat.factorization_mul hk0 (pow_ne_zero _ (by omega)), Finsupp.add_apply,
      hk_fact2, zero_add, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    omega
  · have h1 := hle_full q
    rw [Nat.factorization_mul hk0 (pow_ne_zero _ (by omega)), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq, add_zero] at h1
    rw [Nat.factorization_mul hk0 (pow_ne_zero _ (by omega)), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hq, add_zero]
    exact h1

/--
**Proth's primality theorem** [Pr1878, CP05]: a Proth number $N = k \cdot 2^n + 1$ ($k$ odd,
$k < 2^n$) is prime precisely when some residue $a \in \mathbb{Z}/N\mathbb{Z}$ satisfies
$a^{(N - 1) / 2} = -1$.
-/
@[category textbook, AMS 11]
theorem proth_primality_criterion (N : ℕ) (hN : IsProthNumber N) :
    N.Prime ↔ ∃ a : ZMod N, a ^ ((N - 1) / 2) = -1 := by
  rcases hN with ⟨k, n, hk_odd, hn_pos, hk_lt, rfl⟩
  have hk_pos : 1 ≤ k := hk_odd.pos
  have h2n_ge : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn_pos
  have hN_ge : 3 ≤ k * 2 ^ n + 1 := by nlinarith
  have hpow_split : 2 ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
  have hhalf : (k * 2 ^ n + 1 - 1) / 2 = k * 2 ^ (n - 1) := by
    rw [Nat.add_sub_cancel, hpow_split, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
  rw [hhalf]
  constructor
  · intro hp
    have : Fact (k * 2 ^ n + 1).Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (k * 2 ^ n + 1))ˣ)
    have hcard : Fintype.card (ZMod (k * 2 ^ n + 1))ˣ = k * 2 ^ n := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, Nat.add_sub_cancel]
    have hord : orderOf g = k * 2 ^ n := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    refine ⟨(g : ZMod (k * 2 ^ n + 1)), ?_⟩
    have hsq : ((g : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ (n - 1))) ^ 2 = 1 := by
      have hexp : k * 2 ^ (n - 1) * 2 = orderOf g := by
        rw [mul_assoc, ← hpow_split, hord]
      rw [← pow_mul, hexp]
      norm_cast
      rw [pow_orderOf_eq_one]
      rfl
    have hne1 : (g : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ (n - 1)) ≠ 1 := by
      intro h1
      have hg1 : g ^ (k * 2 ^ (n - 1)) = 1 := by
        apply Units.ext
        simpa using h1
      have hdvd : orderOf g ∣ k * 2 ^ (n - 1) := orderOf_dvd_of_pow_eq_one hg1
      rw [hord] at hdvd
      have hle : k * 2 ^ n ≤ k * 2 ^ (n - 1) :=
        Nat.le_of_dvd (mul_pos hk_pos (pow_pos (by omega) _)) hdvd
      have hpos : 0 < k * 2 ^ (n - 1) := mul_pos hk_pos (pow_pos (by omega) _)
      rw [hpow_split, ← mul_assoc] at hle
      omega
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 hne1
    · exact hm1
  · rintro ⟨a, ha⟩
    by_contra hnotprime
    set p := (k * 2 ^ n + 1).minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ k * 2 ^ n + 1 := Nat.minFac_dvd _
    have hp_sq : p ^ 2 ≤ k * 2 ^ n + 1 := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnotprime
    have hp_ne_two : p ≠ 2 := by
      intro hp2
      rw [hp2] at hp_dvd
      have hev : Even (k * 2 ^ n + 1) := even_iff_two_dvd.mpr hp_dvd
      have hoddN : Odd (k * 2 ^ n + 1) := by
        refine ⟨k * 2 ^ (n - 1), ?_⟩
        rw [hpow_split]; ring
      exact (Nat.not_even_iff_odd.mpr hoddN) hev
    have : Fact p.Prime := ⟨hp_prime⟩
    set b : ZMod p := ZMod.castHom hp_dvd (ZMod p) a
    have hb : b ^ (k * 2 ^ (n - 1)) = -1 := by
      simp only [b, ← map_pow, ha, map_neg, map_one]
    have hm1_ne_1 : (-1 : ZMod p) ≠ 1 := by
      intro h
      have h2 : (2 : ZMod p) = 0 := by
        have : (1 : ZMod p) + 1 = 0 := by
          calc (1 : ZMod p) + 1 = (-1) + 1 := by rw [h]
            _ = 0 := neg_add_cancel 1
        simpa [one_add_one_eq_two] using this
      have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by omega) hpdvd2
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      omega
    have hb_ne1 : b ^ (k * 2 ^ (n - 1)) ≠ 1 := by
      rw [hb]; exact hm1_ne_1
    have hb_full : b ^ (k * 2 ^ n) = 1 := by
      rw [hpow_split, ← mul_assoc, pow_mul, hb]
      norm_num
    have hb_ne0 : b ≠ 0 := by
      intro hb0
      have hpos : k * 2 ^ n ≠ 0 := mul_ne_zero (Nat.ne_of_gt hk_pos) (pow_ne_zero _ (by omega))
      rw [hb0, zero_pow hpos] at hb_full
      exact zero_ne_one hb_full
    set u : (ZMod p)ˣ := Units.mk0 b hb_ne0
    have hu_full : u ^ (k * 2 ^ n) = 1 := by
      apply Units.ext
      simpa [u] using hb_full
    have hu_ne1 : u ^ (k * 2 ^ (n - 1)) ≠ 1 := by
      intro h1
      apply hb_ne1
      have := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h1
      simpa [u] using this
    have hdvd_full : orderOf u ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one hu_full
    have hndvd_half : ¬ orderOf u ∣ k * 2 ^ (n - 1) := by
      intro hd
      exact hu_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    have h2n_dvd_ord : 2 ^ n ∣ orderOf u :=
      two_pow_dvd_of_dvd_mul_not_dvd_pred hn_pos hk_odd hdvd_full hndvd_half
    have hord_dvd_p1 : orderOf u ∣ p - 1 := by
      have h := orderOf_dvd_card (x := u)
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime] at h
    have h2n_dvd_p1 : 2 ^ n ∣ p - 1 := dvd_trans h2n_dvd_ord hord_dvd_p1
    have hp1_pos : 0 < p - 1 := by have := hp_prime.two_le; omega
    have h2n_le_p1 : 2 ^ n ≤ p - 1 := Nat.le_of_dvd hp1_pos h2n_dvd_p1
    have hp_ge : 2 ^ n + 1 ≤ p := by omega
    have hsq_ge : (2 ^ n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
    nlinarith

end ProthPrime
