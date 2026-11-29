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
# Prime numbers at the beginning of the 20th century

The sequence consists of $1$ and the prime numbers. Today $1$ is no longer regarded as a prime.

*References:*
- [A008578](https://oeis.org/A008578)
-/

@[expose] public section

namespace OeisA8578

open Nat ArithmeticFunction Finset

/-- The predicate for the sequence: $n = 1$ or $n$ is prime. -/
def A (n : ℕ) : Prop := n = 1 ∨ n.Prime

@[category test, AMS 11]
theorem a_1 : A 1 := by simp [A]

@[category test, AMS 11]
theorem a_2 : A 2 := by norm_num [A]

@[category test, AMS 11]
theorem a_3 : A 3 := by norm_num [A]

@[category test, AMS 11]
theorem a_5 : A 5 := by norm_num [A]

@[category test, AMS 11]
theorem a_7 : A 7 := by norm_num [A]

/-- For any prime `p` and exponent `a ≥ 1`, `σ(p^a) / p^a < p / (p - 1)`. -/
private lemma sigma_prime_pow_lt (p a : ℕ) (hp : p.Prime) :
    ((sigma 1 (p ^ a) : ℚ) / (p ^ a : ℚ)) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hsub : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpa : (0 : ℚ) < (p : ℚ) ^ a := pow_pos (by linarith) a
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hgeom : (∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) = (p : ℚ) ^ (a + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul (p : ℚ) (a + 1)
  rw [div_lt_div_iff₀ hpa hsub]
  have hsum : ((∑ i ∈ Finset.range (a + 1), p ^ i : ℕ) : ℚ) =
      ∑ i ∈ Finset.range (a + 1), (p : ℚ) ^ i := by push_cast; rfl
  rw [hsum, hgeom, pow_succ]
  linarith


/-- For any nonempty finite set `S` of integers `≥ 2`, `∏ p ∈ S, p / (p - 1) ≤ max S`. -/
private lemma prod_div_sub_one_le_max (S : Finset ℕ) (hS : S.Nonempty)
    (hge : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (S.max' hS : ℚ) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    set Q := S.max' hS with hQdef
    have hQmem : Q ∈ S := Finset.max'_mem S hS
    have hQ2 : 2 ≤ Q := hge Q hQmem
    have hQsub : (0 : ℚ) < (Q : ℚ) - 1 := by
      have hQ2q : (2 : ℚ) ≤ Q := by exact_mod_cast hQ2
      linarith
    set S' := S.erase Q with hS'def
    rw [← Finset.mul_prod_erase S _ hQmem]
    by_cases hS' : S'.Nonempty
    · have hss : S' ⊂ S := Finset.erase_ssubset hQmem
      have hge' : ∀ p ∈ S', 2 ≤ p := fun p hp => hge p (Finset.mem_of_mem_erase hp)
      have hIH := ih S' hss hS' hge'
      have hlt : S'.max' hS' < Q := by
        have hmem := Finset.max'_mem S' hS'
        exact lt_of_le_of_ne (Finset.le_max' S _ (Finset.mem_of_mem_erase hmem))
          (Finset.ne_of_mem_erase hmem)
      have hle : (S'.max' hS' : ℚ) ≤ (Q : ℚ) - 1 := by
        have : S'.max' hS' + 1 ≤ Q := hlt
        have : (S'.max' hS' : ℚ) + 1 ≤ Q := by exact_mod_cast this
        linarith
      calc
        ((Q : ℚ) / ((Q : ℚ) - 1)) * ∏ p ∈ S', ((p : ℚ) / ((p : ℚ) - 1))
            ≤ ((Q : ℚ) / ((Q : ℚ) - 1)) * (S'.max' hS' : ℚ) := by
              exact mul_le_mul_of_nonneg_left hIH (div_nonneg (by positivity) hQsub.le)
        _ ≤ ((Q : ℚ) / ((Q : ℚ) - 1)) * ((Q : ℚ) - 1) := by
              exact mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) hQsub.le)
        _ = (Q : ℚ) := div_mul_cancel₀ _ hQsub.ne'
    · rw [← hS'def, Finset.not_nonempty_iff_eq_empty.mp hS', Finset.prod_empty, mul_one]
      rw [div_le_iff₀ hQsub]
      have hQ2q : (2 : ℚ) ≤ Q := by exact_mod_cast hQ2
      nlinarith


/-- For every `k ≥ 2` with largest prime factor `P`, `σ(k) < k * P`. -/
private lemma sigma_lt_mul_max_primeFactor {k : ℕ} (hk : 2 ≤ k) :
    sigma 1 k < k * k.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) := by
  set S := k.primeFactors
  have hS : S.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set P := S.max' hS
  have hk0 : k ≠ 0 := by omega
  have hprod_k : k = ∏ p ∈ S, p ^ (k.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hk0).symm
  have hprod_sig : sigma 1 k = ∏ p ∈ S, sigma 1 (p ^ (k.factorization p)) := by
    conv_lhs => rw [hprod_k]
    exact isMultiplicative_sigma.map_prod (fun p => p ^ k.factorization p) S (fun p hp q hq hpq =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)
  suffices hq : (sigma 1 k : ℚ) / (k : ℚ) < (P : ℚ) by
    have hkpos : (0 : ℚ) < k := by positivity
    rw [div_lt_iff₀ hkpos] at hq
    exact_mod_cast (by linarith : (sigma 1 k : ℚ) < (k : ℚ) * (P : ℚ))
  have hdiv : (sigma 1 k : ℚ) / (k : ℚ) =
      ∏ p ∈ S, ((sigma 1 (p ^ (k.factorization p)) : ℚ) / ((p ^ (k.factorization p) : ℕ) : ℚ)) := by
    conv_lhs => rw [hprod_sig]; arg 2; rw [hprod_k]
    push_cast
    rw [Finset.prod_div_distrib]
  rw [hdiv]
  have hlt : ∏ p ∈ S, ((sigma 1 (p ^ (k.factorization p)) : ℚ) / ((p ^ (k.factorization p) : ℕ) : ℚ)) <
      ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      apply _root_.div_pos
      · have hpos : 0 < sigma 1 (p ^ k.factorization p) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
            ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hpp.ne_zero)⟩
        exact_mod_cast hpos
      · exact_mod_cast pow_pos hpp.pos _
    · intro p hp
      simpa using sigma_prime_pow_lt p (k.factorization p) (Nat.prime_of_mem_primeFactors hp)
    · exact hS
  exact lt_of_lt_of_le hlt (prod_div_sub_one_le_max S hS fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le)


/-- Submultiplicativity: `σ(p * m) ≤ (p + 1) * σ(m)` for every prime `p` and `m ≥ 1`. -/
private lemma sigma_mul_prime_le (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    sigma 1 (p * m) ≤ (p + 1) * sigma 1 m := by
  simp only [sigma_one_apply]
  have hsub : (p * m).divisors ⊆ m.divisors ∪ m.divisors.image (p * ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_union, Finset.mem_image]
    by_cases hpd : p ∣ d
    · right
      obtain ⟨d', rfl⟩ := hpd
      refine ⟨d', ?_, rfl⟩
      rw [Nat.mem_divisors]
      exact ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd.1, hm.ne'⟩
    · left
      rw [Nat.mem_divisors]
      exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd.1, hm.ne'⟩
  calc
    ∑ d ∈ (p * m).divisors, d
        ≤ ∑ d ∈ m.divisors ∪ m.divisors.image (p * ·), d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ m.divisors, d) + ∑ d ∈ m.divisors.image (p * ·), d := by
          have := Finset.sum_union_inter (s₁ := m.divisors) (s₂ := m.divisors.image (p * ·)) (f := id)
          simp only [id] at this
          omega
    _ ≤ (∑ d ∈ m.divisors, d) + ∑ d ∈ m.divisors, (p * d) := by
          gcongr; exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (p + 1) * ∑ d ∈ m.divisors, d := by
          rw [← Finset.mul_sum]; ring


private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
  simp [Finset.sum_range_succ] at this
  omega

/-- Core bound: for every composite `k` (`Ω(k) ≥ 2`), `σ(k) ≤ k * Ω(k)`. -/
private lemma sigma_le_mul_cardFactors_of_two_le :
    ∀ t : ℕ, 2 ≤ t → ∀ k : ℕ, 0 < k → cardFactors k = t → sigma 1 k ≤ k * t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro k hk hΩ
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hΩ
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    obtain ⟨q, rfl⟩ := hpk
    have hq0 : q ≠ 0 := by rintro rfl; omega
    have hΩq : cardFactors q = 1 := by
      rw [cardFactors_mul hp.ne_zero hq0, cardFactors_apply_prime hp] at hΩ
      omega
    have hq : q.Prime := cardFactors_eq_one_iff_prime.mp hΩq
    by_cases hpq : p = q
    · subst hpq
      rw [show p * p = p ^ 2 by ring, sigma_one_apply, Nat.divisors_prime_pow hp]
      simp [Finset.sum_range_succ]
      have := hp.two_le
      nlinarith
    · have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime hp, sigma_one_prime hq]
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have h3 : 3 ≤ p ∨ 3 ≤ q := by omega
      rcases h3 with hp3 | hq3 <;> nlinarith
  | succ t ht ih =>
    intro k hk hΩ
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hΩ
    set S := k.primeFactors
    have hS : S.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    set P := S.max' hS
    have hPmem : P ∈ S := Finset.max'_mem S hS
    have hP : P.Prime := Nat.prime_of_mem_primeFactors hPmem
    have hPdvd : P ∣ k := Nat.dvd_of_mem_primeFactors hPmem
    obtain ⟨m, hm_eq⟩ := hPdvd
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < P * m)
    have hΩm : cardFactors m = t := by
      rw [hm_eq, cardFactors_mul hP.ne_zero hm0.ne', cardFactors_apply_prime hP] at hΩ
      omega
    by_cases hP_le : P ≤ t + 1
    · have hlt : sigma 1 k < k * P := sigma_lt_mul_max_primeFactor hk2
      have hle : k * P ≤ k * (t + 1) := Nat.mul_le_mul_left _ hP_le
      omega
    · have hIH := ih m hm0 hΩm
      have hsub := sigma_mul_prime_le P m hP hm0
      have hle : (P + 1) * (m * t) ≤ P * m * (t + 1) := by nlinarith
      rw [hm_eq]
      exact le_trans (le_trans hsub (Nat.mul_le_mul_left _ hIH)) hle

set_option linter.style.formal_proof_palomar false in
/--
"Conjecture: the sequence contains exactly those k such that sigma(k) > k*BigOmega(k)."
- Irina Gerasimova, Jun 08 2013

Here $\sigma(k)$ is the sum of the divisors of $k$ and $\Omega(k)$ is the number of prime factors
of $k$ counted with multiplicity. Both sides are false for $k = 0$.

Solved by Claude (Anthropic) prompted by otoinobuo. The proof shows $\sigma(k) < k P$ for the
largest prime factor $P$ of $k$ and uses induction on $k / P$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/otoi-lab/oeis-lean-proofs/blob/14f275b8b370bcf76213de10bb3f8fda84a6461e/OeisProofs/FC/A8578.lean#L18-L21"]
theorem conjecture (k : ℕ) : A k ↔ k * cardFactors k < sigma 1 k := by
  constructor
  · rintro (rfl | hp)
    · simp
    · rw [cardFactors_apply_prime hp, sigma_one_prime hp]
      omega
  · intro hlt
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hlt
    rcases eq_or_ne k 1 with rfl | hk1
    · exact Or.inl rfl
    by_contra hnotA
    have hnotp : ¬ k.Prime := fun hp => hnotA (Or.inr hp)
    have hΩ2 : 2 ≤ cardFactors k := by
      by_contra hlt2
      have hle1 : cardFactors k ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hk1
        have hq0 : q ≠ 0 := by rintro rfl; exact hk0 (mul_zero p)
        rw [cardFactors_mul hp.ne_zero hq0, cardFactors_apply_prime hp] at h0
        omega
      · exact hnotp (cardFactors_eq_one_iff_prime.mp h1)
    have hle := sigma_le_mul_cardFactors_of_two_le (cardFactors k) hΩ2 k (Nat.pos_of_ne_zero hk0) rfl
    omega

end OeisA8578
