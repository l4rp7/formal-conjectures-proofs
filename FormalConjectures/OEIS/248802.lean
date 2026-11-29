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
# Smallest prime factors of $2^{2^n+2} + 3$ (Conjecture 1: $a(10n+2) = 67$)


Smallest prime factor of $2^{2^n+2} + 3$.


*References:*
- [A248802](https://oeis.org/A248802)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/


@[expose] public section


namespace OeisA248802




/--
Smallest prime factor of $2^{2^n+2} + 3$.
-/
def a (n : ℕ) : ℕ := (2 ^ (2 ^ n + 2) + 3).minFac


/-- An index k is covered by Conjecture 1 if k = 10m + 2 for some m >= 0, predicting a(k)=67. -/
def CoveredByC1 (k : ℕ) : Prop := ∃ m : ℕ, k = 10 * m + 2


/-- An index k is covered by Conjecture 2 if k = 36m + 16 for some m >= 0,
and m is not 1 mod 5, predicting a(k)=271. -/
def CoveredByC2 (k : ℕ) : Prop := ∃ m : ℕ, k = 36 * m + 16 ∧ m % 5 ≠ 1


/-- An index k is covered by Conjecture 3 if k = 84m + 22 for some m >= 0,
and m is not 0 mod 5, predicting a(k)=523. -/
def CoveredByC3 (k : ℕ) : Prop := ∃ m : ℕ, k = 84 * m + 22 ∧ m % 5 ≠ 0




@[category test, AMS 11]
lemma a_0 : a 0 = 11 := by unfold a; norm_num


@[category test, AMS 11]
lemma a_1 : a 1 = 19 := by unfold a; norm_num


@[category test, AMS 11]
lemma a_2 : a 2 = 67 := by unfold a; norm_num


@[category test, AMS 11]
lemma a_3 : a 3 = 13 := by
  unfold a
  have hval : 2 ^ (2 ^ 3 + 2) + 3 = 1027 := by norm_num
  rw [hval]
  have hle : Nat.minFac 1027 ≤ 13 := Nat.minFac_le_of_dvd (by decide) (by decide)
  have hge : 13 ≤ Nat.minFac 1027 := by
    by_contra hlt
    have hp := Nat.minFac_prime (by decide : (1027 : ℕ) ≠ 1)
    have hd := Nat.minFac_dvd 1027
    have hlt' : Nat.minFac 1027 < 13 := by omega
    interval_cases h : Nat.minFac 1027 <;> simp_all
  omega


@[category test, AMS 11]
lemma a_4 : a 4 = 262147 := by
  unfold a
  have hval : 2 ^ (2 ^ 4 + 2) + 3 = 262147 := by norm_num
  rw [hval]
  exact Nat.Prime.minFac_eq (by norm_num)




private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (b * powMod b e m) % m


private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, pow_succ']
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]


private def iterStep (d : ℕ) : ℕ → ℕ
  | 0 => 4 % d
  | n + 1 => (iterStep d n * 1024) % d


private lemma pow_ten_add_two_mod (d n : ℕ) :
    2 ^ (10 * n + 2) % d = iterStep d n := by
  induction n with
  | zero => simp [iterStep]
  | succ n ih =>
    have hrew : 10 * (n + 1) + 2 = (10 * n + 2) + 10 := by omega
    rw [hrew, pow_add, Nat.mul_mod, ih]
    simp only [iterStep]
    norm_num


private lemma iterStep_add (d P : ℕ) (hcyc : iterStep d P = 4 % d) (k : ℕ) :
    iterStep d (P + k) = iterStep d k := by
  induction k with
  | zero => simpa [iterStep] using hcyc
  | succ k ih =>
    have hrew : P + (k + 1) = (P + k) + 1 := by omega
    rw [hrew]
    simp only [iterStep, ih]


private lemma iterStep_mod (d P : ℕ) (hP : 0 < P) (hcyc : iterStep d P = 4 % d) (n : ℕ) :
    iterStep d n = iterStep d (n % P) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < P
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : n - P < n := by omega
      have hadd : P + (n - P) = n := by omega
      have hmod : (n - P) % P = n % P := by
        conv_rhs => rw [← hadd]
        rw [Nat.add_mod_left]
      conv_lhs => rw [← hadd]
      rw [iterStep_add d P hcyc (n - P), ih (n - P) hsub, hmod]


private lemma pow_two_mod_reduce {p d : ℕ} (_hd : 0 < d) (h2d : 2 ^ d % p = 1) (e : ℕ) :
    2 ^ e % p = 2 ^ (e % d) % p := by
  have he : e = d * (e / d) + e % d := (Nat.div_add_mod e d).symm
  conv_lhs => rw [he]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h2d, one_pow, ← Nat.mul_mod, one_mul]


private lemma not_dvd_of_period {p d P : ℕ} (hd : 0 < d) (hP : 0 < P)
    (h2d : powMod 2 d p = 1)
    (hcyc : iterStep d P = 4 % d)
    (hcheck : ∀ r : Fin P, (powMod 2 (iterStep d r.val + 2) p + 3) % p ≠ 0)
    (n : ℕ) : ¬ p ∣ 2 ^ (2 ^ (10 * n + 2) + 2) + 3 := by
  intro hdvd
  have hmod0 : (2 ^ (2 ^ (10 * n + 2) + 2) + 3) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h2d' : 2 ^ d % p = 1 := by simpa [powMod_eq] using h2d
  have hpow : 2 ^ (2 ^ (10 * n + 2) + 2) % p =
      2 ^ (iterStep d (n % P) + 2) % p := by
    rw [pow_add, Nat.mul_mod, pow_two_mod_reduce hd h2d' (2 ^ (10 * n + 2)),
      pow_ten_add_two_mod d n, iterStep_mod d P hP hcyc n, ← Nat.mul_mod, ← pow_add]
  have hsum : (2 ^ (2 ^ (10 * n + 2) + 2) + 3) % p =
      (powMod 2 (iterStep d (n % P) + 2) p + 3) % p := by
    simp only [Nat.add_mod, hpow, powMod_eq, Nat.mod_mod]
  rw [hsum] at hmod0
  exact hcheck ⟨n % P, Nat.mod_lt n hP⟩ hmod0


private lemma dvd_67 (n : ℕ) : 67 ∣ 2 ^ (2 ^ (10 * n + 2) + 2) + 3 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h2d : 2 ^ 66 % 67 = 1 := by
    rw [← powMod_eq]
    decide
  have hcyc : iterStep 66 1 = 4 % 66 := by decide
  have he : 2 ^ (10 * n + 2) % 66 = 4 := by
    rw [pow_ten_add_two_mod 66 n, iterStep_mod 66 1 (by omega) hcyc n, Nat.mod_one]
    rfl
  rw [Nat.add_mod, pow_add, Nat.mul_mod, pow_two_mod_reduce (by omega) h2d, he]
  norm_num


private lemma not_dvd_17 (n : ℕ) : ¬ 17 ∣ 2 ^ (2 ^ (10 * n + 2) + 2) + 3 := by
  intro hdvd
  have hmod0 : (2 ^ (2 ^ (10 * n + 2) + 2) + 3) % 17 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h2d : 2 ^ 8 % 17 = 1 := by norm_num
  cases n with
  | zero =>
    norm_num at hmod0
  | succ m =>
    have he : 2 ^ (10 * (m + 1) + 2) % 8 = 0 := by
      have hrew : 10 * (m + 1) + 2 = 3 + (10 * m + 9) := by omega
      rw [hrew, pow_add]
      norm_num
    rw [Nat.add_mod, pow_add, Nat.mul_mod, pow_two_mod_reduce (by omega) h2d, he] at hmod0
    norm_num at hmod0


private lemma prime_lt_67_mem {p : ℕ} (hp : p.Prime) (hlt : p < 67) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) := by
  interval_cases p <;> first | exact absurd hp (by decide) | decide


set_option linter.style.formal_proof_palomar false in
/--
Conjecture 1: $a(10n+2) = 67$ for $n \ge 0$. - _Chai Wah Wu_, Oct 21 2019


A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/248802.wip.lean#L208"]
theorem a_ten_mul_add_two_eq (n : ℕ) : a (10 * n + 2) = 67 := by
  unfold a
  set N := 2 ^ (2 ^ (10 * n + 2) + 2) + 3
  have hN_gt : 1 < N := by
    have : 1 ≤ 2 ^ (2 ^ (10 * n + 2) + 2) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hle : N.minFac ≤ 67 := Nat.minFac_le_of_dvd (by omega) (dvd_67 n)
  by_contra hne
  have hlt : N.minFac < 67 := lt_of_le_of_ne hle hne
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hmem := prime_lt_67_mem hp hlt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at hdvd
  · -- p = 2
    have hmod : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have he : 2 ^ (2 ^ (10 * n + 2) + 2) % 2 = 0 := by
      rw [pow_add, Nat.mul_mod]
      norm_num
    simp only [N] at hmod
    rw [Nat.add_mod, he] at hmod
    norm_num at hmod
  · exact not_dvd_of_period (p := 3) (d := 2) (P := 1) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 5) (d := 4) (P := 1) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 7) (d := 3) (P := 1) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 11) (d := 10) (P := 2) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 13) (d := 12) (P := 1) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_17 n hdvd
  · exact not_dvd_of_period (p := 19) (d := 18) (P := 3) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 23) (d := 11) (P := 1) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 29) (d := 28) (P := 3) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 31) (d := 5) (P := 2) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 37) (d := 36) (P := 3) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 41) (d := 20) (P := 2) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 43) (d := 14) (P := 3) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 47) (d := 23) (P := 11) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 53) (d := 52) (P := 6) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 59) (d := 58) (P := 14) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd
  · exact not_dvd_of_period (p := 61) (d := 60) (P := 2) (by omega) (by omega)
      (by decide) (by decide) (by decide) n hdvd


end OeisA248802