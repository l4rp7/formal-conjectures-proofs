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
# Maximum exponent in the prime factorization of $n$ (A051903) — Solved: `conjecture2` & `conjecture3`


*References:*
- [A051903](https://oeis.org/A051903)
-/


@[expose] public section


namespace OeisA51903


/-- Maximum exponent in the prime factorization of $n$. -/
def a (n : ℕ) : ℕ :=
  (n.primeFactorsList.map (n.primeFactorsList.count ·)).foldr max 0


/-! ### Helper lemmas for `conjecture2` -/


private lemma mem_of_foldr_max_eq {l : List ℕ} {k : ℕ} (hk : 0 < k)
    (h : l.foldr max 0 = k) : k ∈ l := by
  induction l with
  | nil => simp at h; omega
  | cons x xs ih =>
    simp only [List.foldr_cons] at h
    rcases max_choice x (xs.foldr max 0) with hm | hm
    · rw [hm] at h; subst h; exact List.mem_cons_self
    · rw [hm] at h; exact List.mem_cons_of_mem x (ih h)


private lemma le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)


private lemma foldr_max_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact max_le (h y (List.mem_cons_self)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))


/-- Elementary Lifting the Exponent (odd prime):
for any odd prime `q ≥ 3` and any `t : ℕ`, `(q + 1) ^ (q ^ t) = 1 + c * q ^ (t + 1)`
for some `c` not divisible by `q`. -/
private lemma pow_add_one_prime_pow {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    ∀ t : ℕ, ∃ c : ℕ, ¬ q ∣ c ∧ (q + 1) ^ (q ^ t) = 1 + c * q ^ (t + 1)
  | 0 => ⟨1, by intro hd; have := Nat.le_of_dvd one_pos hd; omega, by ring⟩
  | t + 1 => by
    obtain ⟨c, hc, hrec⟩ := pow_add_one_prime_pow hq hq3 t
    have hpow : (q + 1) ^ (q ^ (t + 1)) = (c * q ^ (t + 1) + 1) ^ q := by
      conv_lhs => rw [pow_succ q t, pow_mul, hrec, add_comm]
    rw [hpow, add_pow]
    simp only [one_pow, mul_one]
    -- Peel off j = 0 and j = 1
    have hq_ge2 : 2 ≤ q + 1 := by omega
    rw [Finset.sum_range_succ', show q = (q - 1) + 1 by omega, Finset.sum_range_succ']
    rw [show q - 1 + 1 = q by omega]
    simp only [Nat.cast_id, zero_add, pow_zero, one_mul, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
    -- Remaining terms j' + 2 (for j' ∈ range (q - 1)) are all divisible by q ^ (t + 3)
    have hdvd_rem : q ^ (t + 3) ∣
        ∑ j ∈ Finset.range (q - 1), (c * q ^ (t + 1)) ^ (j + 2) * q.choose (j + 2) := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj_lt : j + 2 ≤ q := by
        have := Finset.mem_range.mp hj; omega
      by_cases hj0 : j = 0
      · subst hj0
        have hch : q ∣ q.choose 2 := hq.dvd_choose_self (by omega) (by omega)
        obtain ⟨u, hu⟩ := hch
        rw [hu, mul_pow, ← pow_mul]
        have hexp : t + 3 ≤ (t + 1) * 2 + 1 := by omega
        have h1 : q ^ ((t + 1) * 2 + 1) ∣ c ^ 2 * q ^ ((t + 1) * 2) * (q * u) :=
          ⟨c ^ 2 * u, by rw [pow_succ]; ring⟩
        exact dvd_trans (Nat.pow_dvd_pow q hexp) h1
      · have hj_ge1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        rw [mul_pow, ← pow_mul]
        have hexp : t + 3 ≤ (t + 1) * (j + 2) := by nlinarith
        exact dvd_trans (Nat.pow_dvd_pow q hexp)
          ⟨c ^ (j + 2) * q.choose (j + 2), by ring⟩
    obtain ⟨K, hK⟩ := hdvd_rem
    rw [hK]
    refine ⟨c + q * K, ?_, ?_⟩
    · intro hd
      have : q ∣ c := (Nat.dvd_add_left ⟨K, rfl⟩).mp hd
      exact hc this
    · have : c * q ^ (t + 1) * q = c * q ^ (t + 2) := by rw [pow_succ]; ring
      have : q ^ (t + 3) * K = (q * K) * q ^ (t + 2) := by rw [pow_succ]; ring
      linarith


/-- If `q ≥ 3` is prime and `q ^ (t + 1) ∣ (q + 1) ^ m - 1`, then `q ^ t ∣ m`. -/
private lemma prime_pow_dvd_of_dvd_pow_sub_one {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    ∀ t m : ℕ, q ^ (t + 1) ∣ (q + 1) ^ m - 1 → q ^ t ∣ m
  | 0, _, _ => one_dvd _
  | t + 1, m, hdvd => by
    have hprev : q ^ (t + 1) ∣ (q + 1) ^ m - 1 :=
      dvd_trans (Nat.pow_dvd_pow q (Nat.le_succ _)) hdvd
    obtain ⟨r, rfl⟩ := prime_pow_dvd_of_dvd_pow_sub_one hq hq3 t m hprev
    obtain ⟨c, hc, hbase⟩ := pow_add_one_prime_pow hq hq3 t
    have hpow : (q + 1) ^ (q ^ t * r) = (1 + c * q ^ (t + 1)) ^ r := by
      rw [pow_mul, hbase]
    -- Show (1 + c * q^(t+1))^r ≡ 1 + r * c * q^(t+1) [MOD q^(t+2)]
    have hmod_r : ∀ k : ℕ, (1 + c * q ^ (t + 1)) ^ k ≡ 1 + k * c * q ^ (t + 1) [MOD q ^ (t + 2)] := by
      intro k
      induction k with
      | zero => simp [Nat.ModEq]
      | succ k ih =>
        rw [pow_succ]
        have hmul := ih.mul_right (1 + c * q ^ (t + 1))
        have hexp_eq : (1 + k * c * q ^ (t + 1)) * (1 + c * q ^ (t + 1)) =
            (1 + (k + 1) * c * q ^ (t + 1)) + k * c ^ 2 * q ^ (2 * t + 2) := by
          have hqq : q ^ (2 * t + 2) = q ^ (t + 1) * q ^ (t + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hqq]; ring
        have hq_dvd : q ^ (t + 2) ∣ k * c ^ 2 * q ^ (2 * t + 2) :=
          dvd_trans (Nat.pow_dvd_pow q (by omega)) (dvd_mul_left _ _)
        have hcong : (1 + k * c * q ^ (t + 1)) * (1 + c * q ^ (t + 1)) ≡
            1 + (k + 1) * c * q ^ (t + 1) [MOD q ^ (t + 2)] := by
          rw [hexp_eq]
          obtain ⟨u, hu⟩ := hq_dvd
          rw [hu, Nat.ModEq, Nat.add_mul_mod_self_left]
        exact hmul.trans hcong
    have h1 : (q + 1) ^ (q ^ t * r) ≡ 1 [MOD q ^ (t + 2)] := by
      have hge1 : 1 ≤ (q + 1) ^ (q ^ t * r) := Nat.one_le_pow _ _ (by omega)
      obtain ⟨u, hu⟩ := hdvd
      have heq : (q + 1) ^ (q ^ t * r) = 1 + q ^ (t + 2) * u := by
        rw [show t + 1 + 1 = t + 2 by omega] at hu; omega
      rw [heq, Nat.ModEq, Nat.add_mul_mod_self_left]
    have h2 : 1 + r * c * q ^ (t + 1) ≡ 1 [MOD q ^ (t + 2)] :=
      ((hmod_r r).symm.trans (hpow ▸ h1))
    have h3 : q ^ (t + 2) ∣ r * c * q ^ (t + 1) := by
      have := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + r * c * q ^ (t + 1))).mp h2.symm
      simpa using this
    have h4 : q ∣ r * c := by
      rw [pow_succ] at h3
      exact (Nat.mul_dvd_mul_iff_right (pow_pos hq.pos (t + 1))).mp (by simpa [mul_comm] using h3)
    have hqr : q ∣ r := (hq.dvd_mul.mp h4).resolve_right hc
    obtain ⟨s, rfl⟩ := hqr
    exact ⟨s, by rw [pow_succ]; ring⟩


private lemma pow_count_dvd_prod (l : List ℕ) (q : ℕ) : q ^ (l.count q) ∣ l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, List.count_cons]
    split_ifs with h
    · have hxq : x = q := beq_iff_eq.mp h
      subst hxq
      rw [pow_succ']
      exact mul_dvd_mul_left x ih
    · simp only [add_zero]
      exact dvd_mul_of_dvd_right ih x

private lemma lt_three_pow_pred : ∀ E : ℕ, 2 ≤ E → E < 3 ^ (E - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | E + 3, _ => by
    have ih := lt_three_pow_pred (E + 2) (by omega)
    have : 3 ^ (E + 2) = 3 * 3 ^ (E + 1) := by rw [pow_succ, mul_comm]
    have h1 : E + 3 - 1 = E + 2 := rfl
    have h2 : E + 2 - 1 = E + 1 := rfl
    rw [h1]; rw [h2] at ih
    omega


set_option linter.style.formal_proof_palomar false in
/--
Are there odd numbers $n$ such that $a(n) > 1$ and $n \equiv a(n) \pmod{\lambda(n)}$?
(Equivalently, odd numbers $n$ such that $a(n) > 1$ and $b^n \equiv b^{a(n)} \pmod n$ for all $b$.)
- Thomas Ordowski, Dec 02 2019


The answer is no.
-/
@[category research solved, question, AMS 11]
theorem conjecture2 :
    ¬ ∃ n : ℕ, Odd n ∧ 1 < a n ∧ ∀ b : ℕ, b ^ n ≡ b ^ (a n) [MOD n] := by
  rintro ⟨n, hodd, ha, hmod⟩
  set E := a n with hE_def
  have hE2 : 2 ≤ E := ha
  have hn_pos : 0 < n := by obtain ⟨k, rfl⟩ := hodd; omega
  have hmem_map : E ∈ n.primeFactorsList.map (n.primeFactorsList.count ·) :=
    mem_of_foldr_max_eq (by omega) hE_def.symm
  obtain ⟨q, hq_mem, hq_cnt⟩ := List.mem_map.mp hmem_map
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactorsList hq_mem
  have hq_odd : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqE_dvd : q ^ E ∣ n := by
    rw [← hq_cnt]
    conv_rhs => rw [← Nat.prod_primeFactorsList hn_pos.ne']
    exact pow_count_dvd_prod n.primeFactorsList q
  have hE_lt_qE : E < q ^ E := by
    calc E < 3 ^ (E - 1) := lt_three_pow_pred E hE2
      _ ≤ q ^ (E - 1) := Nat.pow_le_pow_left hq3 _
      _ ≤ q ^ E := Nat.pow_le_pow_right hq.pos (by omega)
  have hE_le_n : E ≤ n := le_trans hE_lt_qE.le (Nat.le_of_dvd hn_pos hqE_dvd)
  -- Specialize to b = q + 1
  have hcong : (q + 1) ^ n ≡ (q + 1) ^ E [MOD q ^ E] :=
    (hmod (q + 1)).of_dvd hqE_dvd
  have hcop : Nat.Coprime ((q + 1) ^ E) (q ^ E) := by
    have h1 : Nat.Coprime (q + 1) q := by simp
    exact (h1.pow_left E).pow_right E
  have hcong2 : (q + 1) ^ (n - E) ≡ 1 [MOD q ^ E] := by
    have hsplit : (q + 1) ^ (n - E) * (q + 1) ^ E ≡ 1 * (q + 1) ^ E [MOD q ^ E] := by
      rw [← pow_add, Nat.sub_add_cancel hE_le_n, one_mul]
      exact hcong
    exact Nat.ModEq.cancel_right_of_coprime hcop.symm hsplit
  have hdvd_sub : q ^ E ∣ (q + 1) ^ (n - E) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hcong2.symm
  have hdvd_nE : q ^ (E - 1) ∣ n - E := by
    have hdvd_sub' : q ^ (E - 1 + 1) ∣ (q + 1) ^ (n - E) - 1 := by
      rwa [show E - 1 + 1 = E by omega]
    exact prime_pow_dvd_of_dvd_pow_sub_one hq hq3 (E - 1) (n - E) hdvd_sub'
  have hdvd_n : q ^ (E - 1) ∣ n :=
    dvd_trans (Nat.pow_dvd_pow q (by omega)) hqE_dvd
  have hdvd_E : q ^ (E - 1) ∣ E := by
    have heq : n - (n - E) = E := Nat.sub_sub_self hE_le_n
    conv_rhs => rw [← heq]
    exact Nat.dvd_sub hdvd_n hdvd_nE
  have hle : q ^ (E - 1) ≤ E := Nat.le_of_dvd (by omega) hdvd_E
  have hlt : E < q ^ (E - 1) :=
    lt_of_lt_of_le (lt_three_pow_pred E hE2) (Nat.pow_le_pow_left hq3 _)
  omega


/-! ### Helper lemmas and proof for `conjecture3` -/


private lemma modEq_pow_two_of_ord {m d q : ℕ} (hd : 2 ^ d ≡ 1 [MOD m]) :
    2 ^ (d * q + 2) ≡ 2 ^ 2 [MOD m] := by
  rw [pow_add, pow_mul]
  have h1 : (2 ^ d) ^ q ≡ 1 ^ q [MOD m] := hd.pow q
  rw [one_pow] at h1
  simpa only [one_mul] using h1.mul_right (2 ^ 2)


private lemma pow_mod_sq {b e m r : ℕ} (h : b ^ e % m = r) :
    b ^ (e * 2) % m = (r * r) % m := by
  rw [pow_mul, Nat.pow_mod, h, sq]

private lemma pow_mod_mul {b e1 e2 m r1 r2 : ℕ}
    (h1 : b ^ e1 % m = r1) (h2 : b ^ e2 % m = r2) :
    b ^ (e1 + e2) % m = (r1 * r2) % m := by
  rw [pow_add, Nat.mul_mod, h1, h2]


private lemma pow2_3_mod_7 : 2 ^ 3 ≡ 1 [MOD 7] := by
  change 2 ^ 3 % 7 = 1 % 7
  have h0 : 2 ^ 1 % 7 = 2 := rfl
  have h1 : 2 ^ 2 % 7 = 4 := by
    rw [show (2 : ℕ) = 1 * 2 from rfl, pow_mod_sq h0]
  have hc1 : 2 ^ 3 % 7 = 1 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_mod_mul h0 h1]
  rw [hc1]

private lemma pow2_45_mod_631 : 2 ^ 45 ≡ 1 [MOD 631] := by
  change 2 ^ 45 % 631 = 1 % 631
  have h0 : 2 ^ 1 % 631 = 2 := rfl
  have h1 : 2 ^ 2 % 631 = 4 := by
    rw [show (2 : ℕ) = 1 * 2 from rfl, pow_mod_sq h0]
  have h2 : 2 ^ 4 % 631 = 16 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mod_sq h1]
  have h3 : 2 ^ 8 % 631 = 256 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mod_sq h2]
  have h4 : 2 ^ 16 % 631 = 543 := by
    rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mod_sq h3]
  have h5 : 2 ^ 32 % 631 = 172 := by
    rw [show (32 : ℕ) = 16 * 2 from rfl, pow_mod_sq h4]
  have hc1 : 2 ^ 5 % 631 = 32 := by
    rw [show (5 : ℕ) = 1 + 4 from rfl, pow_mod_mul h0 h2]
  have hc2 : 2 ^ 13 % 631 = 620 := by
    rw [show (13 : ℕ) = 5 + 8 from rfl, pow_mod_mul hc1 h3]
  have hc3 : 2 ^ 45 % 631 = 1 := by
    rw [show (45 : ℕ) = 13 + 32 from rfl, pow_mod_mul hc2 h5]
  rw [hc3]

private lemma pow2_55_mod_881 : 2 ^ 55 ≡ 1 [MOD 881] := by
  change 2 ^ 55 % 881 = 1 % 881
  have h0 : 2 ^ 1 % 881 = 2 := rfl
  have h1 : 2 ^ 2 % 881 = 4 := by
    rw [show (2 : ℕ) = 1 * 2 from rfl, pow_mod_sq h0]
  have h2 : 2 ^ 4 % 881 = 16 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mod_sq h1]
  have h3 : 2 ^ 8 % 881 = 256 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mod_sq h2]
  have h4 : 2 ^ 16 % 881 = 342 := by
    rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mod_sq h3]
  have h5 : 2 ^ 32 % 881 = 672 := by
    rw [show (32 : ℕ) = 16 * 2 from rfl, pow_mod_sq h4]
  have hc1 : 2 ^ 3 % 881 = 8 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_mod_mul h0 h1]
  have hc2 : 2 ^ 7 % 881 = 128 := by
    rw [show (7 : ℕ) = 3 + 4 from rfl, pow_mod_mul hc1 h2]
  have hc3 : 2 ^ 23 % 881 = 607 := by
    rw [show (23 : ℕ) = 7 + 16 from rfl, pow_mod_mul hc2 h4]
  have hc4 : 2 ^ 55 % 881 = 1 := by
    rw [show (55 : ℕ) = 23 + 32 from rfl, pow_mod_mul hc3 h5]
  rw [hc4]

private lemma pow2_1755_mod_3511sq : 2 ^ 1755 ≡ 1 [MOD 12327121] := by
  change 2 ^ 1755 % 12327121 = 1 % 12327121
  have h0 : 2 ^ 1 % 12327121 = 2 := rfl
  have h1 : 2 ^ 2 % 12327121 = 4 := by
    rw [show (2 : ℕ) = 1 * 2 from rfl, pow_mod_sq h0]
  have h2 : 2 ^ 4 % 12327121 = 16 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mod_sq h1]
  have h3 : 2 ^ 8 % 12327121 = 256 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mod_sq h2]
  have h4 : 2 ^ 16 % 12327121 = 65536 := by
    rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mod_sq h3]
  have h5 : 2 ^ 32 % 12327121 = 5129188 := by
    rw [show (32 : ℕ) = 16 * 2 from rfl, pow_mod_sq h4]
  have h6 : 2 ^ 64 % 12327121 = 3246902 := by
    rw [show (64 : ℕ) = 32 * 2 from rfl, pow_mod_sq h5]
  have h7 : 2 ^ 128 % 12327121 = 9157347 := by
    rw [show (128 : ℕ) = 64 * 2 from rfl, pow_mod_sq h6]
  have h8 : 2 ^ 256 % 12327121 = 697606 := by
    rw [show (256 : ℕ) = 128 * 2 from rfl, pow_mod_sq h7]
  have h9 : 2 ^ 512 % 12327121 = 4048398 := by
    rw [show (512 : ℕ) = 256 * 2 from rfl, pow_mod_sq h8]
  have h10 : 2 ^ 1024 % 12327121 = 2640854 := by
    rw [show (1024 : ℕ) = 512 * 2 from rfl, pow_mod_sq h9]
  have hc1 : 2 ^ 3 % 12327121 = 8 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_mod_mul h0 h1]
  have hc2 : 2 ^ 11 % 12327121 = 2048 := by
    rw [show (11 : ℕ) = 3 + 8 from rfl, pow_mod_mul hc1 h3]
  have hc3 : 2 ^ 27 % 12327121 = 10946518 := by
    rw [show (27 : ℕ) = 11 + 16 from rfl, pow_mod_mul hc2 h4]
  have hc4 : 2 ^ 91 % 12327121 = 947018 := by
    rw [show (91 : ℕ) = 27 + 64 from rfl, pow_mod_mul hc3 h6]
  have hc5 : 2 ^ 219 % 12327121 = 5836383 := by
    rw [show (219 : ℕ) = 91 + 128 from rfl, pow_mod_mul hc4 h7]
  have hc6 : 2 ^ 731 % 12327121 = 4414805 := by
    rw [show (731 : ℕ) = 219 + 512 from rfl, pow_mod_mul hc5 h9]
  have hc7 : 2 ^ 1755 % 12327121 = 1 := by
    rw [show (1755 : ℕ) = 731 + 1024 from rfl, pow_mod_mul hc6 h10]
  rw [hc7]

private lemma pow2_55_mod_201961 : 2 ^ 55 ≡ 1 [MOD 201961] := by
  change 2 ^ 55 % 201961 = 1 % 201961
  have h0 : 2 ^ 1 % 201961 = 2 := rfl
  have h1 : 2 ^ 2 % 201961 = 4 := by
    rw [show (2 : ℕ) = 1 * 2 from rfl, pow_mod_sq h0]
  have h2 : 2 ^ 4 % 201961 = 16 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mod_sq h1]
  have h3 : 2 ^ 8 % 201961 = 256 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mod_sq h2]
  have h4 : 2 ^ 16 % 201961 = 65536 := by
    rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mod_sq h3]
  have h5 : 2 ^ 32 % 201961 = 64670 := by
    rw [show (32 : ℕ) = 16 * 2 from rfl, pow_mod_sq h4]
  have hc1 : 2 ^ 3 % 201961 = 8 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_mod_mul h0 h1]
  have hc2 : 2 ^ 7 % 201961 = 128 := by
    rw [show (7 : ℕ) = 3 + 4 from rfl, pow_mod_mul hc1 h2]
  have hc3 : 2 ^ 23 % 201961 = 108207 := by
    rw [show (23 : ℕ) = 7 + 16 from rfl, pow_mod_mul hc2 h4]
  have hc4 : 2 ^ 55 % 201961 = 1 := by
    rw [show (55 : ℕ) = 23 + 32 from rfl, pow_mod_mul hc3 h5]
  rw [hc4]

private lemma no_dvd_201961 : ∀ i : Fin 16, ∀ j : Fin 28,
    201961 % (28 * i.val + j.val + 2) ≠ 0 := by decide

private lemma prime_201961 : Nat.Prime 201961 := by
  rw [Nat.prime_def_lt']
  refine ⟨by decide, fun m hm2 hmlt hdvd => ?_⟩
  have hcheck : ∀ d : ℕ, 2 ≤ d → d ≤ 449 → ¬ d ∣ 201961 := by
    intro d hd2 hd449 hdd
    have hmod := no_dvd_201961 ⟨(d - 2) / 28, by omega⟩ ⟨(d - 2) % 28, by omega⟩
    rw [show 28 * ((d - 2) / 28) + (d - 2) % 28 + 2 = d by omega] at hmod
    exact hmod (Nat.mod_eq_zero_of_dvd hdd)
  rcases le_or_gt m 449 with hle | hgt
  · exact hcheck m hm2 hle hdvd
  · obtain ⟨k, hk⟩ := hdvd
    exact hcheck k (by nlinarith) (by nlinarith) ⟨m, by linarith⟩

private lemma a_eq_two_of_primeFactors {n : ℕ} {l : List ℕ}
    (hl_prod : l.prod = n) (hl_prime : ∀ p ∈ l, p.Prime)
    (hle : ∀ p ∈ l, l.count p ≤ 2) (hmem : ∃ p ∈ l, l.count p = 2) :
    a n = 2 := by
  have hperm : n.primeFactorsList.Perm l :=
    (Nat.primeFactorsList_unique hl_prod hl_prime).symm
  have hcnt : ∀ p, n.primeFactorsList.count p = l.count p :=
    fun p => hperm.count_eq p
  apply le_antisymm
  · unfold a
    apply foldr_max_le_of_forall
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [hcnt p]
    exact hle p (hperm.subset hp)
  · obtain ⟨p, hp, hpc⟩ := hmem
    unfold a
    apply le_foldr_max_of_mem
    refine List.mem_map.mpr ⟨p, hperm.symm.subset hp, ?_⟩
    rw [hcnt p, hpc]

private lemma modEq_crt_5 {n m1 m2 m3 m4 m5 : ℕ}
    (h1 : 2 ^ n ≡ 2 ^ 2 [MOD m1]) (h2 : 2 ^ n ≡ 2 ^ 2 [MOD m2])
    (h3 : 2 ^ n ≡ 2 ^ 2 [MOD m3]) (h4 : 2 ^ n ≡ 2 ^ 2 [MOD m4])
    (h5 : 2 ^ n ≡ 2 ^ 2 [MOD m5])
    (hc12 : m1.Coprime m2) (hc123 : (m1 * m2).Coprime m3)
    (hc1234 : (m1 * m2 * m3).Coprime m4) (hc12345 : (m1 * m2 * m3 * m4).Coprime m5)
    (hn : m1 * m2 * m3 * m4 * m5 = n) :
    2 ^ n ≡ 2 ^ 2 [MOD n] := by
  have h : 2 ^ n ≡ 2 ^ 2 [MOD m1 * m2 * m3 * m4 * m5] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc12345).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul hc1234).mp
        ⟨(Nat.modEq_and_modEq_iff_modEq_mul hc123).mp
          ⟨(Nat.modEq_and_modEq_iff_modEq_mul hc12).mp ⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  rwa [hn] at h

private lemma a_witness_eq_two : a 9687963167864344937 = 2 := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp631 : Nat.Prime 631 := by norm_num
  have hp881 : Nat.Prime 881 := by norm_num
  have hp3511 : Nat.Prime 3511 := by norm_num
  have hp201961 : Nat.Prime 201961 := prime_201961
  have hl_prod : ([7, 631, 881, 3511, 3511, 201961] : List ℕ).prod = 9687963167864344937 := by
    norm_num
  have hl_prime : ∀ p ∈ ([7, 631, 881, 3511, 3511, 201961] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact a_eq_two_of_primeFactors hl_prod hl_prime
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    ⟨3511, by decide, by decide⟩

private lemma modEq_of_eq_mul_add_two {n m d q : ℕ}
    (hd : 2 ^ d ≡ 1 [MOD m]) (hq : n = d * q + 2) :
    2 ^ n ≡ 2 ^ 2 [MOD m] :=
  hq ▸ modEq_pow_two_of_ord hd

set_option linter.style.formal_proof_palomar false in
/--
Are there odd numbers $n$ such that $a(n) > 1$ and $n \equiv a(n) \pmod{\operatorname{ord}_n(2)}$?
(Equivalently, odd numbers $n$ such that $a(n) > 1$ and $2^n \equiv 2^{a(n)} \pmod n$.)
- Thomas Ordowski, Dec 02 2019

The answer is yes: $n = 7 \cdot 631 \cdot 881 \cdot 3511^2 \cdot 201961 = 9687963167864344937$.
-/
@[category research solved, question, AMS 11]
theorem conjecture3 :
    ∃ n : ℕ, Odd n ∧ 1 < a n ∧ 2 ^ n ≡ 2 ^ (a n) [MOD n] := by
  refine ⟨9687963167864344937, ⟨4843981583932172468, by norm_num⟩, ?_⟩
  rw [a_witness_eq_two]
  refine ⟨by decide, ?_⟩
  exact modEq_crt_5
    (modEq_of_eq_mul_add_two pow2_3_mod_7 (show (9687963167864344937 : ℕ) = 3 * 3229321055954781645 + 2 by norm_num))
    (modEq_of_eq_mul_add_two pow2_45_mod_631 (show (9687963167864344937 : ℕ) = 45 * 215288070396985443 + 2 by norm_num))
    (modEq_of_eq_mul_add_two pow2_55_mod_881 (show (9687963167864344937 : ℕ) = 55 * 176144784870260817 + 2 by norm_num))
    (modEq_of_eq_mul_add_two ((show (12327121 : ℕ) = 3511 ^ 2 from rfl) ▸ pow2_1755_mod_3511sq)
      (show (9687963167864344937 : ℕ) = 1755 * 5520206933256037 + 2 by norm_num))
    (modEq_of_eq_mul_add_two pow2_55_mod_201961 (show (9687963167864344937 : ℕ) = 55 * 176144784870260817 + 2 by norm_num))
    (by decide) (by decide) (by decide) (by decide) (by norm_num)

end OeisA51903
