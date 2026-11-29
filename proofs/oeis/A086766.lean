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
# Smallest $r$ such that (concatenation of $n$, $r$ times) $\cdot 10 + 1$ is prime

$a(n)$ is the smallest $r$ where (concatenation of $n$, $r$ times with itself) $\cdot 10 + 1$
is a prime, or $0$ if no such number exists.
The number resulting from concatenating $n$, $r$ times, is
$n \cdot \sum_{i=0}^{r-1} (10^d)^i$, where $d$ is the number of digits of $n$.

*References:*
- [A086766](https://oeis.org/A086766)-/

@[expose] public section

namespace OeisA86766

/-- Sequence $a(n)$ is the smallest $r > 0$ such that the concatenation of $n$, $r$ times
with itself, multiplied by $10$ plus $1$, is prime, or $0$ if no such prime exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let ℓ : ℕ := (Nat.digits 10 n).length
    let M : ℕ := 10 ^ ℓ
    let repCatVal (r : ℕ) : ℕ := n * ∑ i ∈ Finset.range r, M ^ i
    let primeCandidate (r : ℕ) : ℕ := repCatVal r * 10 + 1
    sInf {r : ℕ | 0 < r ∧ (primeCandidate r).Prime}

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  have h_least : IsLeast {r : ℕ | 0 < r ∧ ((1 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10
  1).length) ^ i) * 10 + 1).Prime} 1 := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      have : (Nat.digits 10 1).length = 1 := by decide
      rw [this]
      norm_num
    · intro r hr
      simp only [Set.mem_ofPred_eq] at hr
      exact hr.1
  have ha1 : a 1 = sInf {r : ℕ | 0 < r ∧ ((1 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10
  1).length) ^ i) * 10 + 1).Prime} := by
    unfold a
    split <;> [omega; rfl]
  rw [ha1, h_least.csInf_eq]

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  have h_digits : (Nat.digits 10 2).length = 1 := by decide
  have h_least : IsLeast {r : ℕ | 0 < r ∧ ((2 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10
  2).length) ^ i) * 10 + 1).Prime} 3 := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      rw [h_digits]
      norm_num
    · intro r hr
      simp only [Set.mem_ofPred_eq] at hr
      by_contra! h
      have hr_pos := hr.1
      interval_cases r
      · have hr2 := hr.2
        rw [h_digits] at hr2
        revert hr2
        norm_num
      · have hr2 := hr.2
        rw [h_digits] at hr2
        revert hr2
        norm_num
  have ha2 : a 2 = sInf {r : ℕ | 0 < r ∧ ((2 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10
  2).length) ^ i) * 10 + 1).Prime} := by
    unfold a
    split <;> [omega; rfl]
  rw [ha2, h_least.csInf_eq]

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by
  have h_least : IsLeast {r : ℕ | 0 < r ∧ ((3 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10
  3).length) ^ i) * 10 + 1).Prime} 1 := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      have : (Nat.digits 10 3).length = 1 := by decide
      rw [this]
      norm_num
    · intro r hr
      simp only [Set.mem_ofPred_eq] at hr
      exact hr.1
  have ha3 : a 3 = sInf {r : ℕ | 0 < r ∧ ((3 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10
  3).length) ^ i) * 10 + 1).Prime} := by
    unfold a
    split <;> [omega; rfl]
  rw [ha3, h_least.csInf_eq]

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by
  have h_least : IsLeast {r : ℕ | 0 < r ∧ ((4 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10
  4).length) ^ i) * 10 + 1).Prime} 1 := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      have : (Nat.digits 10 4).length = 1 := by decide
      rw [this]
      norm_num
    · intro r hr
      simp only [Set.mem_ofPred_eq] at hr
      exact hr.1
  have ha4 : a 4 = sInf {r : ℕ | 0 < r ∧ ((4 * ∑ i ∈ Finset.range r, (10 ^ (Nat.digits 10
  4).length) ^ i) * 10 + 1).Prime} := by
    unfold a
    split <;> [omega; rfl]
  rw [ha4, h_least.csInf_eq]

def conjecture1.answer : Option ℕ := sorry

open scoped Classical in
/--
What is the smallest integer $m > 1$ such that $a(10^m)$ is nonzero?
- _Farideh Firoozbakht_, Jan 07 2015
-/
@[category research open, question value, AMS 11]
theorem conjecture1 :
    conjecture1.answer =
      if h : ∃ m, 1 < m ∧ a (10 ^ m) ≠ 0 then
        some (sInf {m | 1 < m ∧ a (10 ^ m) ≠ 0})
      else
        none := by
  sorry


@[category API, AMS 11]
private lemma geom_sum_pow_six (r : ℕ) :
    999999 * (∑ i ∈ Finset.range r, (10 ^ 6) ^ i) + 1 = (10 ^ (3 * r)) ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    have hpow : (10 ^ 6) ^ r = (10 ^ (3 * r)) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      congr 1; ring
    have hpow' : (10 ^ (3 * (r + 1))) ^ 2 = 1000000 * (10 ^ (3 * r)) ^ 2 := by
      rw [show 3 * (r + 1) = 3 * r + 3 by ring, pow_add, mul_pow]
      ring
    rw [hpow, hpow']
    ring

@[category API, AMS 11]
private lemma a_104040_eq_zero : a 104040 = 0 := by
  have hlen : (Nat.digits 10 104040).length = 6 := by decide
  have ha : a 104040 = sInf {r : ℕ | 0 < r ∧
      ((104040 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1).Prime} := by
    unfold a
    rw [if_neg (by decide), hlen]
  rw [ha]
  have hempty : {r : ℕ | 0 < r ∧
      ((104040 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1).Prime} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hr hprime
    set S := ∑ i ∈ Finset.range r, (10 ^ 6) ^ i
    set N := (104040 * S) * 10 + 1
    set t := 10 ^ (3 * r)
    have ht : 1000 ≤ t := by
      calc 1000 = 10 ^ 3 := by norm_num
        _ ≤ 10 ^ (3 * r) := Nat.pow_le_pow_right (by decide) (by omega)
    have hgeom : 999999 * S + 1 = t ^ 2 := geom_sum_pow_six r
    set X := 1020 * t - 201
    set Y := 1020 * t + 201
    have hfac : 999999 * N = X * Y := by
      have hX_add : X + 201 = 1020 * t := Nat.sub_add_cancel (by omega)
      have h1 : 999999 * N + 40401 = 1040400 * t ^ 2 := by
        dsimp only [N]
        calc 999999 * ((104040 * S) * 10 + 1) + 40401
            = 1040400 * (999999 * S + 1) := by ring
          _ = 1040400 * t ^ 2 := by rw [hgeom]
      have h2 : X * Y + 40401 = 1040400 * t ^ 2 := by
        have hsq : (X + 201) ^ 2 = 1040400 * t ^ 2 := by
          rw [hX_add]; ring
        have hY : Y = X + 402 := by omega
        rw [hY]
        linarith
      omega
    have hX_pos : 0 < X := by omega
    have hY_pos : 0 < Y := by omega
    have hY_lt_N : Y < N := by
      have h1 : 999999 * N + 40401 = 1040400 * t ^ 2 := by
        dsimp only [N]
        calc 999999 * ((104040 * S) * 10 + 1) + 40401
            = 1040400 * (999999 * S + 1) := by ring
          _ = 1040400 * t ^ 2 := by rw [hgeom]
      have hmul_lt : 999999 * Y < 999999 * N := by
        have hlt : 999999 * Y + 40401 < 1040400 * t ^ 2 := by
          dsimp only [Y]; nlinarith
        linarith
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hX_lt_N : X < N := by omega
    have hdvd : N ∣ X * Y := ⟨999999, by linarith⟩
    rcases hprime.dvd_mul.mp hdvd with hX | hY
    · exact absurd (Nat.le_of_dvd hX_pos hX) (by omega)
    · exact absurd (Nat.le_of_dvd hY_pos hY) (by omega)
  rw [hempty, Nat.sInf_empty]

/--
Conjecture: If $n$ is not of the form $10^m$ then $a(n)$ is nonzero.
- _Farideh Firoozbakht_, Jan 07 2015

Disproved: for $n = 104040$ (which is not a power of $10$), every candidate
$N_r = (104040 \sum_{i=0}^{r-1} 10^{6i}) \cdot 10 + 1$ satisfies
$999999 \cdot N_r = (1020 \cdot 10^{3r} - 201)(1020 \cdot 10^{3r} + 201)$ with both factors
strictly between $0$ and $N_r$, so $N_r$ is never prime and $a(104040) = 0$.
-/
@[category research solved, AMS 11]
theorem conjecture2 :
    ¬ ∀ (n : ℕ), 0 < n → (∀ m : ℕ, n ≠ 10 ^ m) → a n ≠ 0 := by
  intro h
  have hnotpow : ∀ m : ℕ, 104040 ≠ 10 ^ m := by
    intro m
    by_cases hm : m ≤ 5
    · interval_cases m <;> norm_num
    · have hge : 10 ^ 6 ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  exact h 104040 (by decide) hnotpow a_104040_eq_zero

def conjecture3.answer : Option ℕ := sorry

open scoped Classical in
/--
What is the smallest odd prime $p$ such that $(10^{p^2}-1)/(10^p-1)$ is a prime number
(and $a(10^{p-1})$ could be nonzero)?
- _Farideh Firoozbakht_, Jan 07 2015
-/
@[category research open, question value, AMS 11]
theorem conjecture3 :
    conjecture3.answer =
      if h : ∃ p, p.Prime ∧ 2 < p ∧ ((10 ^ (p ^ 2) - 1) / (10 ^ p - 1)).Prime then
        some (sInf {p | p.Prime ∧ 2 < p ∧ ((10 ^ (p ^ 2) - 1) / (10 ^ p - 1)).Prime})
      else
        none := by
  sorry

end OeisA86766

