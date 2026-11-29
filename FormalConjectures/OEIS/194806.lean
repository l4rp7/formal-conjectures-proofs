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
# Size of smallest subset of $\{1, 2, \dots, n\}$ with distinct subset sums


Size of the smallest subset $S$ of $T = \{1,2,3,\dots,n\}$
such that $S \cdot S$ contains $T$,
where $S \cdot S$ is the set of all products of elements of $S$.


*References:*
- [A194806](https://oeis.org/A194806)
- [arxiv/2605.22763](https://arxiv.org/abs/2605.22763) *Advancing Mathematics Research with AI-Driven Formal Proof Search* by George Tsoukalas et al.
-/


@[expose] public section


namespace OeisA194806




open Finset Nat


/-- The set of all products of elements from a Finset S. -/
def setProd (S : Finset ℕ) : Finset ℕ :=
  (S.product S).image fun p : ℕ × ℕ => p.fst * p.snd


/--
Size of the smallest subset $S$ of $T = \{1,2,3,\dots,n\}$
such that $S \cdot S$ contains $T$,
where $S \cdot S$ is the set of all products of elements of $S$.
-/
def a (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else
    let T_n := Icc 1 n


    -- The set of subsets $S \subseteq T_n$ such that $T_n \subseteq S \cdot S$.
    let valid_subsets : Finset (Finset ℕ) :=
      T_n.powerset.filter (fun S : Finset ℕ => T_n ⊆ setProd S)


    -- Proof that $T_n$ is guaranteed to be a valid subset, ensuring `valid_subsets` is non-empty.
    have T_n_is_valid : T_n ∈ valid_subsets := by
      apply mem_filter.mpr
      constructor
      -- 1. T_n ∈ T_n.powerset (i.e., T_n ⊆ T_n)
      apply mem_powerset.mpr; rfl
      -- 2. T_n ⊆ setProd T_n
      intro k hk


      have one_le_n : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
      have h1 : 1 ∈ T_n := mem_Icc.mpr ⟨Nat.le_refl 1, one_le_n⟩


      -- We show k = k * 1 is in setProd T_n
      -- setProd T_n is the image of T_n × T_n under multiplication.
      simp only [setProd, mem_image, Prod.exists]
      use k, 1
      constructor
      -- Show that (k, 1) ∈ T_n × T_n
      · exact mem_product.mpr ⟨hk, h1⟩
      -- Show that k * 1 = k
      · exact Nat.mul_one k


    have h_nonempty : valid_subsets.Nonempty := ⟨T_n, T_n_is_valid⟩


    let sizes := valid_subsets.image Finset.card


    -- The min' function requires proof that the finset is non-empty.
    have h_sizes_nonempty : sizes.Nonempty := h_nonempty.image Finset.card


    -- We return the minimum card of all valid subsets.
    sizes.min' h_sizes_nonempty




@[category test, AMS 11]
lemma a_1 : a 1 = 1 := by rfl


@[category test, AMS 11]
lemma a_2 : a 2 = 2 := by rfl


@[category test, AMS 11]
lemma a_3 : a 3 = 3 := by rfl


@[category test, AMS 11]
lemma a_4 : a 4 = 3 := by rfl


@[category test, AMS 11]
lemma a_5 : a 5 = 4 := by rfl


/-- If every prime factor of $k \ge M$ is at most $M$, then $k$ has a divisor in $[M, M^2]$. -/
private lemma exists_dvd_Icc_sq {M : ℕ} (hM : 1 ≤ M) :
    ∀ k : ℕ, M ≤ k → (∀ p : ℕ, p.Prime → p ∣ k → p ≤ M) →
      ∃ u : ℕ, u ∣ k ∧ M ≤ u ∧ u ≤ M ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkM hsmooth
    by_cases hle : k ≤ M ^ 2
    · exact ⟨k, dvd_refl k, hkM, hle⟩
    · push Not at hle
      have hk1 : k ≠ 1 := by
        have : 1 ≤ M ^ 2 := by nlinarith
        omega
      let p := k.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hk1
      have hp_dvd : p ∣ k := Nat.minFac_dvd k
      have hp_le : p ≤ M := hsmooth p hp_prime hp_dvd
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      have hk_pos : 0 < k := by omega
      let k' := k / p
      have hpk' : p * k' = k := Nat.mul_div_cancel' hp_dvd
      have hk'_lt : k' < k := Nat.div_lt_self hk_pos (by omega)
      have hk'_ge : M ≤ k' := by
        have h1 : p * M ≤ M ^ 2 := by nlinarith
        nlinarith
      have hsmooth' : ∀ q : ℕ, q.Prime → q ∣ k' → q ≤ M := fun q hq hqk' =>
        hsmooth q hq (dvd_trans hqk' ⟨p, by linarith⟩)
      obtain ⟨u, hu_dvd, hu_ge, hu_le⟩ := ih k' hk'_lt hk'_ge hsmooth'
      exact ⟨u, dvd_trans hu_dvd ⟨p, by linarith⟩, hu_ge, hu_le⟩


/-- Upper bound on $a(n)$: any valid subset $S \subseteq \{1, \dots, n\}$ covering $\{1, \dots, n\}$
gives $a(n) \le |S|$. -/
private lemma a_le_card {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hsub : S ⊆ Icc 1 n) (hcov : Icc 1 n ⊆ setProd S) : a n ≤ S.card := by
  unfold a
  rw [dif_neg hn]
  apply Finset.min'_le
  rw [Finset.mem_image]
  refine ⟨S, ?_, rfl⟩
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsub, hcov⟩


/-- The number of primes in $\{1, \dots, n\}$ equals `Nat.primeCounting n`. -/
private lemma card_filter_prime_Icc (n : ℕ) :
    ((Icc 1 n).filter Nat.Prime).card = Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hpn, hp⟩
  · rintro ⟨hpn, hp⟩
    exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hpn⟩, hp⟩


/-- Constructive bound $a(n) \le M^2 + \pi(n)$ whenever $1 \le n \le M^3$. -/
private lemma a_le_sq_add_primeCounting {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (hnM : n ≤ M ^ 3) :
    a n ≤ M ^ 2 + Nat.primeCounting n := by
  let S : Finset ℕ := Icc 1 (min n (M ^ 2)) ∪ (Icc 1 n).filter Nat.Prime
  have hsub : S ⊆ Icc 1 n := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rw [Finset.mem_Icc] at hx1 ⊢
      exact ⟨hx1.1, le_trans hx1.2 (min_le_left _ _)⟩
    · exact (Finset.mem_filter.mp hx2).1
  have h1S : 1 ∈ S := by
    apply Finset.mem_union_left
    rw [Finset.mem_Icc]
    refine ⟨le_refl 1, le_min hn (by nlinarith)⟩
  have hcov : Icc 1 n ⊆ setProd S := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    simp only [setProd, Finset.mem_image, Prod.exists]
    by_cases hkle : k ≤ M ^ 2
    · refine ⟨k, 1, Finset.mem_product.mpr ⟨?_, h1S⟩, mul_one k⟩
      apply Finset.mem_union_left
      rw [Finset.mem_Icc]
      exact ⟨hk.1, le_min hk.2 hkle⟩
    · push Not at hkle
      by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ M < p
      · obtain ⟨p, hp, hpk, hMp⟩ := hex
        let v := k / p
        have hpv : p * v = k := Nat.mul_div_cancel' hpk
        have hv_pos : 1 ≤ v := by
          by_contra hv0
          have hvz : v = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hv0)
          rw [hvz, mul_zero] at hpv
          omega
        have hv_le_sq : v ≤ M ^ 2 := by
          have : M * v < p * v := Nat.mul_lt_mul_of_pos_right hMp hv_pos
          have : M * v < M * M ^ 2 := by
            calc M * v < p * v := this
              _ = k := hpv
              _ ≤ n := hk.2
              _ ≤ M ^ 3 := hnM
              _ = M * M ^ 2 := by ring
          exact le_of_lt (Nat.lt_of_mul_lt_mul_left this)
        have hv_le_n : v ≤ n := le_trans (Nat.div_le_self k p) hk.2
        have hp_le_n : p ≤ n := le_trans (Nat.le_of_dvd (by omega) hpk) hk.2
        refine ⟨p, v, Finset.mem_product.mpr ⟨?_, ?_⟩, hpv⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp.one_le, hp_le_n⟩, hp⟩
        · apply Finset.mem_union_left
          rw [Finset.mem_Icc]
          exact ⟨hv_pos, le_min hv_le_n hv_le_sq⟩
      · push Not at hex
        have hkM : M ≤ k := by nlinarith
        obtain ⟨u, huk, huM, hu_sq⟩ := exists_dvd_Icc_sq hM k hkM hex
        let v := k / u
        have huv : u * v = k := Nat.mul_div_cancel' huk
        have hv_pos : 1 ≤ v := by
          by_contra hv0
          have hvz : v = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hv0)
          rw [hvz, mul_zero] at huv
          omega
        have hv_le_sq : v ≤ M ^ 2 := by
          have : M * v ≤ M * M ^ 2 := by
            calc M * v ≤ u * v := Nat.mul_le_mul_right v huM
              _ = k := huv
              _ ≤ n := hk.2
              _ ≤ M ^ 3 := hnM
              _ = M * M ^ 2 := by ring
          exact Nat.le_of_mul_le_mul_left this (by omega)
        have hu_le_n : u ≤ n := le_trans (Nat.le_of_dvd (by omega) huk) hk.2
        have hv_le_n : v ≤ n := le_trans (Nat.div_le_self k u) hk.2
        refine ⟨u, v, Finset.mem_product.mpr ⟨?_, ?_⟩, huv⟩
        · apply Finset.mem_union_left
          rw [Finset.mem_Icc]
          exact ⟨le_trans hM huM, le_min hu_le_n hu_sq⟩
        · apply Finset.mem_union_left
          rw [Finset.mem_Icc]
          exact ⟨hv_pos, le_min hv_le_n hv_le_sq⟩
  calc a n ≤ S.card := a_le_card (by omega) hsub hcov
    _ ≤ (Icc 1 (min n (M ^ 2))).card + ((Icc 1 n).filter Nat.Prime).card := Finset.card_union_le _ _
    _ ≤ M ^ 2 + Nat.primeCounting n := by
      rw [card_filter_prime_Icc, Nat.card_Icc]
      omega


/-- Elementary bound: for $x \ge 1$, $\log x \le 6 x^{1/6}$. -/
private lemma log_le_six_mul_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 6)) ≤ x ^ ((1 : ℝ) / 6) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1
  linarith


set_option linter.style.formal_proof_palomar false in
/--
Is $a(n) / \pi(n)$ bounded as $n \to \infty$? - _Robert Israel_, Jan 09 2017


A formal proof has been found with the methods described in
[arxiv/2605.22763](https://arxiv.org/abs/2605.22763).
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/194806.wip.lean#L472"]
theorem a_div_prime_counting_bounded : ∃ C : ℝ,
    ∀ n : ℕ, 2 ≤ n → (a n : ℝ) / (Nat.primeCounting n : ℝ) ≤ C := by
  refine ⟨1000, fun n hn => ?_⟩
  have hpi_ge1 : (1 : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
    have h2 : 1 ≤ Nat.primeCounting 2 := by decide
    exact_mod_cast le_trans h2 (Nat.monotone_primeCounting hn)
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting n : ℝ) := by linarith
  by_cases hsmall : n < 1000
  · have ha_le_n : a n ≤ n := by
      have hcard : (Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
      have h1n : 1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
      have hcov : Icc 1 n ⊆ setProd (Icc 1 n) := by
        intro k hk
        simp only [setProd, Finset.mem_image, Prod.exists]
        exact ⟨k, 1, Finset.mem_product.mpr ⟨hk, h1n⟩, mul_one k⟩
      simpa [hcard] using a_le_card (by omega) (subset_refl _) hcov
    rw [div_le_iff₀ hpi_pos]
    have hn_le : (n : ℝ) ≤ 1000 := by exact_mod_cast le_of_lt hsmall
    have ha_le : (a n : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_le_n
    nlinarith
  · push Not at hsmall
    have hx : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
    have hxpos : (0 : ℝ) < (n : ℝ) := by linarith
    let M : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1
    have hM_ge1 : 1 ≤ M := Nat.succ_pos _
    have hM_gt : (n : ℝ) ^ ((1 : ℝ) / 3) < (M : ℝ) := by
      simpa [M] using Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 3))
    have hnM_real : (n : ℝ) ≤ (M : ℝ) ^ 3 := by
      have h1 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hxpos)]
        norm_num
      calc (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := h1.symm
        _ ≤ (M : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) (le_of_lt hM_gt) 3
    have hnM : n ≤ M ^ 3 := by exact_mod_cast hnM_real
    have ha_bound : (a n : ℝ) ≤ (M : ℝ) ^ 2 + (Nat.primeCounting n : ℝ) := by
      exact_mod_cast a_le_sq_add_primeCounting (by omega) hM_ge1 hnM
    have hM_le : (M : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hfloor : (⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
        Nat.floor_le (by positivity)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
        exact Real.one_le_rpow (by linarith) (by norm_num)
      have hM_cast : (M : ℝ) = (⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) + 1 := by
        simp [M]
      linarith
    have hM2_le : (M : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : (M : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM_le 2
      have h2 : (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (le_of_lt hxpos)]
        norm_num
      linarith
    have hcheb := Chebyshev.pi_ge n
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog_np1 : Real.log ((n : ℝ) + 1) ≤ 0.2 * (n : ℝ) := by
      have h1 : Real.log (((n : ℝ) + 1) / 100) ≤ ((n : ℝ) + 1) / 100 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at h1
      have h100 : Real.log 100 ≤ 7 := by
        have hlt : Real.log 100 ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at hlt; push_cast at hlt
        have hl2 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have := Real.exp_one_gt_d9; linarith
        linarith
      linarith
    have hnum : 0.4 * (n : ℝ) ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
      nlinarith
    have hlogn_le : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 6) :=
      log_le_six_mul_rpow (by linarith)
    have hpi_lower : (0.4 * (n : ℝ)) / (6 * (n : ℝ) ^ ((1 : ℝ) / 6)) ≤ (Nat.primeCounting n : ℝ) := by
      calc (0.4 * (n : ℝ)) / (6 * (n : ℝ) ^ ((1 : ℝ) / 6))
          ≤ (0.4 * (n : ℝ)) / Real.log (n : ℝ) := by
            exact div_le_div_of_nonneg_left (by positivity) hlogn_pos hlogn_le
        _ ≤ ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) := by
            exact div_le_div_of_nonneg_right hnum (le_of_lt hlogn_pos)
        _ ≤ (Nat.primeCounting n : ℝ) := hcheb
    have hrpow_eq : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((5 : ℝ) / 6) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hxpos]
      norm_num
    have h56_ge_23 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hM2_le_pi : (M : ℝ) ^ 2 ≤ 60 * (Nat.primeCounting n : ℝ) := by
      have h1 : (0.4 / 6) * (n : ℝ) ^ ((5 : ℝ) / 6) ≤ (Nat.primeCounting n : ℝ) := by
        calc (0.4 / 6) * (n : ℝ) ^ ((5 : ℝ) / 6)
            = (0.4 * (n : ℝ)) / (6 * (n : ℝ) ^ ((1 : ℝ) / 6)) := by
              rw [← hrpow_eq]; ring
          _ ≤ (Nat.primeCounting n : ℝ) := hpi_lower
      linarith
    rw [div_le_iff₀ hpi_pos]
    linarith


end OeisA194806