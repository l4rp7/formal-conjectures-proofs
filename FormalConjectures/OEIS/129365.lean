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
# Ratio of product of GCDs to product of factorials of floor divisions


$$a(n) = \frac{\prod_{j=1}^n \prod_{k=1}^n \gcd(j,k)}{\prod_{k=1}^n (\lfloor n/k \rfloor!)^k}$$


*References:*
- [A129365](https://oeis.org/A129365)
-/


@[expose] public section


namespace OeisA129365


/-- $a(n) = \frac{\prod_{j=1}^n \prod_{k=1}^n \gcd(j,k)}{\prod_{k=1}^n (\lfloor n/k \rfloor!)^k}$. -/
def a (n : ℕ) : ℚ :=
  let num : ℚ := (Finset.Icc 1 n).prod fun j => (Finset.Icc 1 n).prod fun k => Nat.gcd j k
  let den : ℚ := (Finset.Icc 1 n).prod fun k => (n / k).factorial ^ k
  num / den


/-- Sequence A004125: sum of remainders $n \bmod k$ for $1 \le k \le n$. -/
def b (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (n % k)


/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by unfold a; simp


/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by unfold a; simp


/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by unfold a; simp [Finset.prod_Icc_succ_top]


/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by unfold a; simp [Finset.prod_Icc_succ_top]; norm_num


/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by unfold a; simp [Finset.prod_Icc_succ_top]; norm_num


private def numNat (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).prod fun j => (Finset.Icc 1 n).prod fun k => Nat.gcd j k


private def denNat (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).prod fun k => (n / k).factorial ^ k


private lemma numNat_ne_zero (n : ℕ) : numNat n ≠ 0 := by
  unfold numNat
  refine Finset.prod_ne_zero_iff.mpr fun j hj => Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  have hjpos : 0 < j := by
    have := (Finset.mem_Icc.mp hj).1
    omega
  exact (Nat.gcd_pos_of_pos_left k hjpos).ne'


private lemma denNat_ne_zero (n : ℕ) : denNat n ≠ 0 := by
  unfold denNat
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  exact pow_ne_zero k (Nat.factorial_ne_zero (n / k))


private lemma a_eq_div (n : ℕ) : a n = (numNat n : ℚ) / (denNat n : ℚ) := by
  unfold a numNat denNat
  push_cast
  rfl


private lemma padicValNat_prod {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat p (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat p (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hfx : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hfs : ∀ y ∈ s, f y ≠ 0 := fun y hy => hf y (Finset.mem_insert_of_mem hy)
    have hprod : ∏ y ∈ s, f y ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [padicValNat.mul hfx hprod, ih hfs]


private lemma card_filter_dvd_Icc (n d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 n).filter (fun j => d ∣ j)).card = n / d := by
  have hbij : (Finset.Icc 1 (n / d)).card = ((Finset.Icc 1 n).filter (fun j => d ∣ j)).card := by
    refine Finset.card_bij (fun t _ => d * t) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htn⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d t⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd.ne' (by omega))
      · exact (Nat.mul_le_mul_left d htn).trans (Nat.mul_div_le n d)
    · intro t₁ _ t₂ _ h
      exact mul_left_cancel₀ hd.ne' h
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjIcc, ⟨t, rfl⟩⟩
      rcases Finset.mem_Icc.mp hjIcc with ⟨hj1, hjn⟩
      refine ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra ht0
        have : t = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hjn)
  rw [← hbij, Nat.card_Icc, Nat.add_sub_cancel]


private lemma padicValNat_eq_card_filter_Icc {p m N : ℕ} [hp : Fact p.Prime]
    (hm : m ≠ 0) (hmN : m ≤ N) :
    padicValNat p m = ((Finset.Icc 1 N).filter (fun r => p ^ r ∣ m)).card := by
  have hset : (Finset.Icc 1 N).filter (fun r => p ^ r ∣ m) = Finset.Icc 1 (padicValNat p m) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, padicValNat_dvd_iff_le hm]
    constructor
    · rintro ⟨⟨h1, _⟩, hr⟩
      exact ⟨h1, hr⟩
    · rintro ⟨h1, hr⟩
      refine ⟨⟨h1, ?_⟩, hr⟩
      have hdvd : p ^ r ∣ m := (padicValNat_dvd_iff_le hm).mpr hr
      have hle_m : p ^ r ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
      have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
      have h2_le_p : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.out.two_le r
      omega
  rw [hset, Nat.card_Icc]
  omega


private lemma padicValNat_numNat (n p : ℕ) [hp : Fact p.Prime] :
    padicValNat p (numNat n) = ∑ r ∈ Finset.Icc 1 n, (n / p ^ r) ^ 2 := by
  unfold numNat
  rw [padicValNat_prod _ _ (fun j hj => Finset.prod_ne_zero_iff.mpr fun k _ =>
    (Nat.gcd_pos_of_pos_left k (by have := (Finset.mem_Icc.mp hj).1; omega)).ne')]
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      padicValNat p ((Finset.Icc 1 n).prod fun k => Nat.gcd j k) =
        ∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 n, if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0 := by
    intro j hj
    have hjpos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [padicValNat_prod _ _ (fun k _ => (Nat.gcd_pos_of_pos_left k hjpos).ne')]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hgcd0 : Nat.gcd j k ≠ 0 := (Nat.gcd_pos_of_pos_left k hjpos).ne'
    have hgcd_le : Nat.gcd j k ≤ n := (Nat.gcd_le_left k hjpos).trans hjn
    rw [padicValNat_eq_card_filter_Icc hgcd0 hgcd_le, Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Nat.dvd_gcd_iff]
  rw [Finset.sum_congr rfl hinner]
  calc
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 n,
        (if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0)
      = ∑ j ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          (if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          (if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0) := Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc 1 n, (n / p ^ r) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hfac :
            ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
              (if p ^ r ∣ j ∧ p ^ r ∣ k then 1 else 0) =
            (∑ j ∈ Finset.Icc 1 n, if p ^ r ∣ j then 1 else 0) *
              (∑ k ∈ Finset.Icc 1 n, if p ^ r ∣ k then 1 else 0) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          by_cases hj : p ^ r ∣ j <;> by_cases hk : p ^ r ∣ k <;> simp [hj, hk]
        rw [hfac, ← Finset.card_filter, card_filter_dvd_Icc n (p ^ r) (pow_pos hp.out.pos r), sq]


private lemma factorial_eq_prod_Icc (m : ℕ) : m.factorial = ∏ j ∈ Finset.Icc 1 m, j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, ih, Finset.prod_Icc_succ_top (by omega), mul_comm]


private lemma padicValNat_factorial_Icc (m N p : ℕ) [hp : Fact p.Prime] (hmN : m ≤ N) :
    padicValNat p m.factorial = ∑ r ∈ Finset.Icc 1 N, m / p ^ r := by
  rw [factorial_eq_prod_Icc, padicValNat_prod _ _ (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)]
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      padicValNat p j = ∑ r ∈ Finset.Icc 1 N, if p ^ r ∣ j then 1 else 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    rw [padicValNat_eq_card_filter_Icc (by omega) (hjm.trans hmN), Finset.card_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.card_filter, card_filter_dvd_Icc m (p ^ r) (pow_pos hp.out.pos r)]


private lemma padicValNat_denNat (n p : ℕ) [hp : Fact p.Prime] :
    padicValNat p (denNat n) = ∑ r ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, k * ((n / p ^ r) / k) := by
  unfold denNat
  rw [padicValNat_prod _ _ (fun k _ => pow_ne_zero k (Nat.factorial_ne_zero (n / k)))]
  calc
    ∑ k ∈ Finset.Icc 1 n, padicValNat p ((n / k).factorial ^ k)
      = ∑ k ∈ Finset.Icc 1 n, k * padicValNat p (n / k).factorial := by
        refine Finset.sum_congr rfl fun k _ => padicValNat.pow _ _
    _ = ∑ k ∈ Finset.Icc 1 n, k * ∑ r ∈ Finset.Icc 1 n, (n / k) / p ^ r := by
        refine Finset.sum_congr rfl fun k _ => by
          rw [padicValNat_factorial_Icc (n / k) n p (Nat.div_le_self n k)]
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 n, k * ((n / p ^ r) / k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.div_div_eq_div_mul, mul_comm k (p ^ r), ← Nat.div_div_eq_div_mul]
    _ = ∑ r ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, k * ((n / p ^ r) / k) := Finset.sum_comm


private lemma sum_mul_div_add_b (m n : ℕ) (hmn : m ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k * (m / k)) + b m = m ^ 2 := by
  have hsub : ∑ k ∈ Finset.Icc 1 n, k * (m / k) = ∑ k ∈ Finset.Icc 1 m, k * (m / k) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) fun k hk hnmk => ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    have hmk : m < k := by
      by_contra hle
      exact hnmk (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    simp [Nat.div_eq_of_lt hmk]
  rw [hsub, b, ← Finset.sum_add_distrib]
  have hconst : ∑ k ∈ Finset.Icc 1 m, (k * (m / k) + m % k) = ∑ _k ∈ Finset.Icc 1 m, m :=
    Finset.sum_congr rfl fun k _ => Nat.div_add_mod m k
  rw [hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  simp [sq]


private lemma padicValNat_den_add_sum_b (n p : ℕ) [hp : Fact p.Prime] :
    padicValNat p (denNat n) + ∑ r ∈ Finset.Icc 1 n, b (n / p ^ r) = padicValNat p (numNat n) := by
  rw [padicValNat_denNat, padicValNat_numNat, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => sum_mul_div_add_b (n / p ^ r) n (Nat.div_le_self n _)


private lemma padicValRat_a_eq_sum (n p : ℕ) [hp : Fact p.Prime] :
    padicValRat p (a n) = ∑ r ∈ Finset.Icc 1 n, (b (n / p ^ r) : ℤ) := by
  rw [a_eq_div]
  have hnum : (numNat n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (numNat_ne_zero n)
  have hden : (denNat n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denNat_ne_zero n)
  rw [padicValRat.div hnum hden, padicValRat.of_nat, padicValRat.of_nat]
  have h := padicValNat_den_add_sum_b n p
  have hcast :
      (padicValNat p (denNat n) : ℤ) + ∑ r ∈ Finset.Icc 1 n, (b (n / p ^ r) : ℤ) =
        (padicValNat p (numNat n) : ℤ) := by
    exact_mod_cast h
  omega


private lemma b_zero : b 0 = 0 := by simp [b]


private lemma padicValRat_a_eq_tsum (n p : ℕ) [hp : Fact p.Prime] :
    padicValRat p (a n) = ∑' i : ℕ, (b (n / p ^ (i + 1)) : ℤ) := by
  rw [padicValRat_a_eq_sum]
  have htsum :
      (∑' i : ℕ, (b (n / p ^ (i + 1)) : ℤ)) =
        ∑ i ∈ Finset.range n, (b (n / p ^ (i + 1)) : ℤ) := by
    refine tsum_eq_sum fun i hi => ?_
    have hni : n ≤ i := by
      simp only [Finset.mem_range, not_lt] at hi
      exact hi
    have hlt : n < p ^ (i + 1) := by
      have h1 : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (i + 1) ≤ p ^ (i + 1) := Nat.pow_le_pow_left hp.out.two_le (i + 1)
      omega
    rw [Nat.div_eq_of_lt hlt, b_zero]
    rfl
  rw [htsum]
  symm
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
    exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl


private lemma b_pos_iff (m : ℕ) : 0 < b m ↔ 3 ≤ m := by
  constructor
  · intro hpos
    by_contra hlt
    interval_cases m <;> simp [b, Finset.sum_Icc_succ_top] at hpos
  · intro hm3
    have hmem : m - 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmod : m % (m - 1) = 1 := by
      have hsub : m % (m - 1) = (m - (m - 1)) % (m - 1) := Nat.mod_eq_sub_mod (by omega)
      rw [hsub]
      have h1 : m - (m - 1) = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hle : m % (m - 1) ≤ b m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega


set_option linter.style.formal_proof_palomar false in
/--
Conjecture (1): $a(n)$ is always an integer (the denominator divides the numerator).


Proof summary:


Let $c(n) = \prod_{j=1}^n \prod_{k=1}^n (j,k)$ be the numerator.
Observe that
$$\textrm{ord}(c(n), p) = \left\lfloor \frac{n}{p} \right\rfloor^2 + \left\lfloor \frac{n}{p^2} \right\rfloor^2 + ...$$
proven similar to Legendre's formula for $\textrm{ord}(n!, p)$.


Next let $d(n) = \prod_{k=1}^n (\lfloor n/k \rfloor!)^k$ be the denominator.
Observe that
$$\textrm{ord}(d(n), p) = \sum_{k=1}^n k\,\textrm{ord}(\lfloor n/k \rfloor, p) = \sum_{k=1}^n \sum_{r \geq 1} k \left\lfloor \frac{\lfloor n/p^r \rfloor}{k} \right\rfloor.$$


Combining the two gives:
$$\textrm{ord}(a(n), p) = \sum_{r \geq 1} \sum_{k=1}^n \left(\left\lfloor \frac{n}{p^r} \right\rfloor \textrm{mod } k\right).$$


Defining $b(m) = \sum_{k=1}^m m \textrm{ mod } k$, we obtain $\textrm{ord}(a(n), p) = \sum_{r \geq 1} b(\lfloor n/p^r \rfloor)$.


As $b(m) \geq 0$, $\textrm{ord}(a(n), p)$ is non-negative for any $p$, so $a(n)$ is an integer.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a129365-conjectures/blob/9c0201540c337733d6b8afb2aff209f5489c122a/lean/OeisA129365FC.lean#L234-L395"]
theorem conjecture1 (n : ℕ) (hn : 0 < n) :
    ((Finset.Icc 1 n).prod fun k => (n / k).factorial ^ k) ∣
      ((Finset.Icc 1 n).prod fun j => (Finset.Icc 1 n).prod fun k => Nat.gcd j k) := by
  have _ : 0 < n := hn
  change denNat n ∣ numNat n
  rw [← Nat.factorization_le_iff_dvd (denNat_ne_zero n) (numNat_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def (denNat n) hp, Nat.factorization_def (numNat n) hp]
    have h := padicValNat_den_add_sum_b n p
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime (denNat n) hp]
    exact Nat.zero_le _


set_option linter.style.formal_proof_palomar false in
/--
Conjecture (2): If $p$ is a prime, then $p \mid a(n)$ if and only if $p \le n/3$.


Proof summary:


We use the formula shown above:
$\textrm{ord}(a(n), p) = \sum_{r \geq 1} b(\lfloor n/p^r \rfloor)$ where
$b(m) = \sum_{k=1}^m m \textrm{ mod } k$.


If $p ∣ a(n)$ then $b(\lfloor n/p^r \rfloor) ≥ 1$ for some $r ≥ 1$. Since b(m) = 0$ for $m \leq 2$,
we must have $n / p^r \geq 3$. If the inequality holds for $r \geq 1$, it must be true for $r = 1$.
Hence $n \geq 3p$, proving the conjecture.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a129365-conjectures/blob/9c0201540c337733d6b8afb2aff209f5489c122a/lean/OeisA129365FC.lean#L234-L395"]
theorem conjecture2 (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    (∃ m : ℕ, a n = m ∧ p ∣ m) ↔ p ≤ n / 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : denNat n ∣ numNat n := conjecture1 n hn
  rcases hdvd with ⟨m₀, hm₀⟩
  have hm₀_ne : m₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm₀
    exact numNat_ne_zero n hm₀
  have ha_eq : a n = (m₀ : ℚ) := by
    rw [a_eq_div, hm₀, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (denNat_ne_zero n))]
  have hval_m₀ : padicValNat p m₀ = ∑ r ∈ Finset.Icc 1 n, b (n / p ^ r) := by
    have h1 := padicValNat_den_add_sum_b n p
    rw [hm₀, padicValNat.mul (denNat_ne_zero n) hm₀_ne] at h1
    omega
  constructor
  · rintro ⟨m, ham, hpm⟩
    have hm_eq : m = m₀ := Nat.cast_injective (by linarith : (m : ℚ) = (m₀ : ℚ))
    subst hm_eq
    have hval_pos : 0 < ∑ r ∈ Finset.Icc 1 n, b (n / p ^ r) := by
      rw [← hval_m₀]
      exact Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero hm₀_ne).mp hpm)
    rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hval_pos) with ⟨r, hrIcc, hbr⟩
    have h3le : 3 ≤ n / p ^ r := (b_pos_iff _).mp (Nat.pos_of_ne_zero hbr)
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrIcc).1
    have hp_le_pow : p ≤ p ^ r := by
      simpa using Nat.pow_le_pow_right hp.pos hr1
    have h3le_p : 3 ≤ n / p := h3le.trans (Nat.div_le_div_left hp_le_pow hp.pos)
    have h3p_le_n : 3 * p ≤ n := (Nat.le_div_iff_mul_le hp.pos).mp h3le_p
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  · intro hp_le
    have h3p_le_n : 3 * p ≤ n := by
      have := (Nat.le_div_iff_mul_le (by norm_num)).mp hp_le
      linarith
    have h3le_p : 3 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr h3p_le_n
    have hb_pos : 0 < b (n / p ^ 1) := by
      rw [pow_one]
      exact (b_pos_iff _).mpr h3le_p
    have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hsum_pos : 0 < ∑ r ∈ Finset.Icc 1 n, b (n / p ^ r) :=
      lt_of_lt_of_le hb_pos (Finset.single_le_sum (f := fun r => b (n / p ^ r)) (fun _ _ => Nat.zero_le _) hmem)
    have hpm₀ : p ∣ m₀ := (dvd_iff_padicValNat_ne_zero hm₀_ne).mpr (by omega)
    exact ⟨m₀, ha_eq, hpm₀⟩


set_option linter.style.formal_proof_palomar false in
/--
Conjecture (3): For each positive integer $n$, prime $p$, and $0 \le k < p$,
$\mathrm{ord}_p(a(np)) = \mathrm{ord}_p(a(np + k))$.


Proof summary:


This follows from the formula shown above:
$\textrm{ord}(a(n), p) = \sum_{r \geq 1} b(\lfloor n/p^r \rfloor)$ where
$b(m) = \sum_{k=1}^m m \textrm{ mod } k$.


Since $k < p$, we have $\lfloor (np + k)/p^r \rfloor = \lfloor np/p^r \rfloor$ for every $r \geq 1$,
proving the claim.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a129365-conjectures/blob/9c0201540c337733d6b8afb2aff209f5489c122a/lean/OeisA129365FC.lean#L234-L395"]
theorem conjecture3 (n p k : ℕ) (hn : 0 < n) (hp : p.Prime) (hk : k < p) :
    padicValRat p (a (n * p)) = padicValRat p (a (n * p + k)) := by
  have _ : 0 < n := hn
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat_a_eq_tsum (n * p) p, padicValRat_a_eq_tsum (n * p + k) p]
  congr 1
  ext i
  have hdiv : (n * p + k) / p ^ (i + 1) = (n * p) / p ^ (i + 1) := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have h1 : (n * p + k) / p = n := by
      rw [mul_comm n p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hk, add_zero]
    have h2 : (n * p) / p = n := Nat.mul_div_cancel n hp.pos
    rw [h1, h2]
  rw [hdiv]


set_option linter.style.formal_proof_palomar false in
/--
Conjecture (4): Let $b(n) = \mathrm{A004125}(n) = \sum_{k=1}^n (n \bmod k)$. Then
$\mathrm{ord}_p(a(np)) = \sum_{i \ge 0} b(\lfloor n/p^i \rfloor)$.


Proof summary:


This follows directly from the formula shown at the beginning:
$\textrm{ord}(a(n), p) = \sum_{r \geq 1} b(\lfloor n/p^r \rfloor)$ where
$b(m) = \sum_{k=1}^m m \textrm{ mod } k$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a129365-conjectures/blob/9c0201540c337733d6b8afb2aff209f5489c122a/lean/OeisA129365FC.lean#L234-L395"]
theorem conjecture4 (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    padicValRat p (a (n * p)) = ∑' i : ℕ, (b (n / p ^ i) : ℤ) := by
  have _ : 0 < n := hn
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat_a_eq_tsum (n * p) p]
  congr 1
  ext i
  rw [pow_succ, Nat.mul_div_mul_right n (p ^ i) hp.pos]


end OeisA129365