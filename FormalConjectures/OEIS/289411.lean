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
# Symmetry of digit sum differences $\operatorname{sign}(S_5(k) - S_1(k))$


a: $\mathrm{a}(n) = \sum_{k=0}^n \mathrm{sign}(\mathrm{A007953}(5k) - \mathrm{A007953}(k))$.
$\mathrm{A007953}(n)$ is the digital sum of $n$ in base 10.
The sequence is non-negative, so the sum over $\mathbb{Z}$ is converted to $\mathbb{N}$.


*References:*
- [A289411](https://oeis.org/A289411)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
- [A007953](https://oeis.org/A007953)
-/


@[expose] public section


namespace OeisA289411




open Nat


/--
a: $\mathrm{a}(n) = \sum_{k=0}^n \mathrm{sign}(\mathrm{A007953}(5k) - \mathrm{A007953}(k))$.
$\mathrm{A007953}(n)$ is the digital sum of $n$ in base 10.
The sequence is non-negative, so the sum over $\mathbb{Z}$ is converted to $\mathbb{N}$.
-/
def a (n : ℕ) : ℕ :=
  let digital_sum_ten (m : ℕ) : ℕ := (Nat.digits 10 m).sum
  (Finset.range (n + 1)).sum (fun k =>
    Int.sign ((digital_sum_ten (5 * k) : ℤ) - (digital_sum_ten k : ℤ)))
  |>.toNat






@[category test, AMS 11]
lemma a_0 : a 0 = 0 := by decide


@[category test, AMS 11]
lemma a_1 : a 1 = 1 := by decide


@[category test, AMS 11]
lemma a_2 : a 2 = 0 := by decide


@[category test, AMS 11]
lemma a_3 : a 3 = 1 := by decide


@[category test, AMS 11]
lemma a_4 : a 4 = 0 := by decide




private def digitSum (m : ℕ) : ℕ := (Nat.digits 10 m).sum


private lemma digitSum_zero : digitSum 0 = 0 := by
  simp [digitSum]


private lemma digitSum_ten_mul_add (q r : ℕ) (hr : r < 10) :
    digitSum (10 * q + r) = digitSum q + r := by
  by_cases h : 10 * q + r = 0
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    simp [hq, hr0, digitSum]
  · unfold digitSum
    rw [Nat.digits_def' (by omega : 1 < 10) (Nat.pos_of_ne_zero h)]
    have hmod : (10 * q + r) % 10 = r := by omega
    have hdiv : (10 * q + r) / 10 = q := by omega
    rw [hmod, hdiv, List.sum_cons]
    omega


private lemma digitSum_mul_pow_add (j c w : ℕ) (hc : c < 10) (hw : w < 10 ^ j) :
    digitSum (c * 10 ^ j + w) = c + digitSum w := by
  induction j generalizing w with
  | zero =>
    have hw0 : w = 0 := by simp at hw; omega
    subst hw0
    simpa [digitSum_zero] using digitSum_ten_mul_add 0 c hc
  | succ j ih =>
    have hq : w / 10 < 10 ^ j := by
      rw [Nat.pow_succ] at hw
      omega
    have hr : w % 10 < 10 := Nat.mod_lt w (by omega)
    have hrew : c * 10 ^ (j + 1) + w = 10 * (c * 10 ^ j + w / 10) + w % 10 := by
      have h1 : c * 10 ^ (j + 1) = 10 * (c * 10 ^ j) := by rw [Nat.pow_succ]; ring
      omega
    have hwrew : w = 10 * (w / 10) + w % 10 := (Nat.div_add_mod w 10).symm
    rw [hrew, digitSum_ten_mul_add _ _ hr, ih (w / 10) hq]
    conv_rhs => rw [hwrew]
    rw [digitSum_ten_mul_add _ _ hr]
    omega


private lemma digitSum_comp_pow (j x : ℕ) (hx : x < 10 ^ j) :
    digitSum x + digitSum (10 ^ j - 1 - x) = 9 * j := by
  induction j generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; omega
    simp [hx0, digitSum]
  | succ j ih =>
    have hq : x / 10 < 10 ^ j := by
      rw [Nat.pow_succ] at hx
      omega
    have hr : x % 10 < 10 := Nat.mod_lt x (by omega)
    have hcomp : 10 ^ (j + 1) - 1 - x = 10 * (10 ^ j - 1 - x / 10) + (9 - x % 10) := by
      have h10 : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by omega)
      rw [Nat.pow_succ]
      omega
    have hxrew : x = 10 * (x / 10) + x % 10 := (Nat.div_add_mod x 10).symm
    rw [hcomp, digitSum_ten_mul_add _ _ (by omega)]
    conv_lhs => arg 1; rw [hxrew]
    rw [digitSum_ten_mul_add _ _ hr]
    have hih := ih (x / 10) hq
    omega


private lemma digitSum_half_comp (j u : ℕ) (hu : u < 5 * 10 ^ j) :
    digitSum u + digitSum (5 * 10 ^ j - 1 - u) = 4 + 9 * j := by
  have h10pos : 0 < 10 ^ j := Nat.pos_of_ne_zero (by positivity)
  set c := u / 10 ^ j
  set w := u % 10 ^ j
  have hc : c < 5 := Nat.div_lt_of_lt_mul (by linarith)
  have hw : w < 10 ^ j := Nat.mod_lt u h10pos
  have hu_eq : u = c * 10 ^ j + w := by
    simpa [c, w, mul_comm] using (Nat.div_add_mod u (10 ^ j)).symm
  have hcomp : 5 * 10 ^ j - 1 - u = (4 - c) * 10 ^ j + (10 ^ j - 1 - w) := by
    have h1 : 1 ≤ 10 ^ j := h10pos
    have hmul : (4 - c) * 10 ^ j + c * 10 ^ j = 4 * 10 ^ j := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have h4c : 4 - c < 10 := lt_of_le_of_lt (Nat.sub_le 4 c) (by decide)
  have hcomp_lt : 10 ^ j - 1 - w < 10 ^ j := by omega
  rw [hcomp, digitSum_mul_pow_add j (4 - c) (10 ^ j - 1 - w) h4c hcomp_lt]
  conv_lhs => rw [hu_eq]
  rw [digitSum_mul_pow_add j c w (by omega) hw]
  have hih := digitSum_comp_pow j w hw
  omega


private lemma digitSum_five_comp (k x : ℕ) (hk : 0 < k) (hx : x < 10 ^ k) :
    digitSum (5 * x) + digitSum (5 * (10 ^ k - 1 - x)) = 9 * k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h10 : 10 ^ (j + 1) = 10 * 10 ^ j := by ring
  set u := x / 2
  have hu : u < 5 * 10 ^ j := by omega
  have hhalf := digitSum_half_comp j u hu
  by_cases hpar : x % 2 = 0
  · have h5x : 5 * x = 10 * u + 0 := by omega
    have h5y : 5 * (10 ^ (j + 1) - 1 - x) = 10 * (5 * 10 ^ j - 1 - u) + 5 := by
      have hpos : 1 ≤ 5 * 10 ^ j := by
        have := Nat.one_le_pow j 10 (by omega)
        omega
      omega
    rw [h5x, h5y, digitSum_ten_mul_add u 0 (by omega), digitSum_ten_mul_add _ 5 (by omega)]
    omega
  · have h5x : 5 * x = 10 * u + 5 := by omega
    have h5y : 5 * (10 ^ (j + 1) - 1 - x) = 10 * (5 * 10 ^ j - 1 - u) + 0 := by
      have hpos : 1 ≤ 5 * 10 ^ j := by
        have := Nat.one_le_pow j 10 (by omega)
        omega
      omega
    rw [h5x, h5y, digitSum_ten_mul_add u 5 (by omega), digitSum_ten_mul_add _ 0 (by omega)]
    omega


private lemma term_comp_add_eq_zero (k x : ℕ) (hk : 0 < k) (hx : x < 10 ^ k) :
    Int.sign ((digitSum (5 * x) : ℤ) - (digitSum x : ℤ)) +
    Int.sign ((digitSum (5 * (10 ^ k - 1 - x)) : ℤ) - (digitSum (10 ^ k - 1 - x) : ℤ)) = 0 := by
  have h1 : (digitSum x : ℤ) + (digitSum (10 ^ k - 1 - x) : ℤ) = (9 * k : ℤ) := by
    exact_mod_cast digitSum_comp_pow k x hx
  have h5 : (digitSum (5 * x) : ℤ) + (digitSum (5 * (10 ^ k - 1 - x)) : ℤ) = (9 * k : ℤ) := by
    exact_mod_cast digitSum_five_comp k x hk hx
  have hneg : (digitSum (5 * (10 ^ k - 1 - x)) : ℤ) - (digitSum (10 ^ k - 1 - x) : ℤ) =
      -((digitSum (5 * x) : ℤ) - (digitSum x : ℤ)) := by omega
  rw [hneg, Int.sign_neg]
  omega


set_option linter.style.formal_proof_palomar false in
/--
Conjecture: For $k \ge 1$, let $m_k = 10^k / 2 - 1$. Then for $i = 0, \ldots, m_k$, we have $a(m_k - i) = a(m_k + i)$.


A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/289411.wip.lean#L167"]
theorem a_symm (k : ℕ) (hk : 0 < k) :
    let m_k : ℕ := (10 ^ k) / 2 - 1
    ∀ i : ℕ, i ≤ m_k → a (m_k - i) = a (m_k + i) := by
  intro m_k i hi
  let f : ℕ → ℤ := fun j => Int.sign ((digitSum (5 * j) : ℤ) - (digitSum j : ℤ))
  have hsum : (Finset.range (m_k - i + 1)).sum f = (Finset.range (m_k + i + 1)).sum f := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i ≤ m_k := by omega
      have hprev := ih hi'
      have hleft : m_k - i = (m_k - (i + 1)) + 1 := by omega
      have h10even : 2 ∣ 10 ^ k := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        exact ⟨5 * 10 ^ j, by rw [Nat.pow_succ]; ring⟩
      have h2m : 2 * m_k + 1 = 10 ^ k - 1 := by
        have hpos : 2 ≤ 10 ^ k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
          have := Nat.one_le_pow j 10 (by omega)
          omega
        rcases h10even with ⟨t, ht⟩
        dsimp only [m_k]
        omega
      have hxlt : m_k - i < 10 ^ k := by
        have h10pos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
        omega
      have hcomp_idx : 10 ^ k - 1 - (m_k - i) = m_k + i + 1 := by omega
      have hcancel : f (m_k - i) + f (m_k + i + 1) = 0 := by
        rw [← hcomp_idx]
        exact term_comp_add_eq_zero k (m_k - i) hk hxlt
      have hl : (Finset.range (m_k - i + 1)).sum f =
          (Finset.range (m_k - (i + 1) + 1)).sum f + f (m_k - i) := by
        rw [hleft, Finset.sum_range_succ]
      have hr : (Finset.range (m_k + (i + 1) + 1)).sum f =
          (Finset.range (m_k + i + 1)).sum f + f (m_k + i + 1) := by
        rw [show m_k + (i + 1) + 1 = (m_k + i + 1) + 1 by omega, Finset.sum_range_succ]
      omega
  simpa only [a, f, digitSum] using congrArg Int.toNat hsum


end OeisA289411