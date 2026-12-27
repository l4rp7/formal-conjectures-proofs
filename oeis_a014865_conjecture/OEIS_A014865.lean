/-
  OEIS A014865: Unconditional Proof of All Three Parts of Harvey P. Dale's 2020 Conjecture
  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Toolchain: Pure Lean 4 Core v4.33.1 (zero external imports, zero sorry, standard axioms only)

  OEIS A014865 (N. J. A. Sloane, Olivier Gérard):
    "Numbers k that divide s(k), where s(1) = 1, s(j) = 15 * s(j - 1) + j."
    Open Conjecture (Harvey P. Dale, Dec 04, 2020):
      (1) All terms are odd;
      (2) All terms greater than 7 are composite;
      (3) All terms greater than 1 are divisible by 3 or 5 or 7 (some combination thereof).

  Main Kernel-Verified Results:
    1. `s_closed_form`             : 196 * s(k) + 14 * k + 15 = 15^(k + 1) for all k : Nat.
    2. `a014865_odd`               : Every term k >= 1 of A014865 is odd (Part 1).
    3. `a014865_dvd_3_or_5_or_7`   : Every term k > 1 of A014865 is divisible by 3, 5, or 7 (Part 3).
    4. `a014865_gt_7_composite`    : Every term k > 7 of A014865 is composite (Part 2).
    5. `a014865_all_three_parts`   : Combined theorem resolving all three conjectures simultaneously.
    6. `witnesses_A014865`         : Kernel verification of the initial terms 1, 3, 5, 7, 15, 21, 35.
-/

namespace OEIS_A014865

/-! ## 1. Core Definitions -/

/-- The recurrence sequence `s(0) = 0, s(1) = 1, s(j) = 15 * s(j - 1) + j`. -/
def s : Nat → Nat
  | 0 => 0
  | n + 1 => 15 * s n + (n + 1)

/-- Primality predicate on natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Composite predicate on natural numbers. -/
def IsComposite (n : Nat) : Prop :=
  n ≥ 2 ∧ ¬ IsPrime n

/-- Membership predicate for OEIS A014865: positive integers `k` dividing `s(k)`. -/
def InA014865 (k : Nat) : Prop :=
  k ≥ 1 ∧ k ∣ s k

/-! ## 2. Closed Form of `s(k)` -/

/-- Exact `Nat` closed form: `196 * s(k) + 14 * k + 15 = 15^(k + 1)`. -/
theorem s_closed_form (k : Nat) : 196 * s k + 14 * k + 15 = 15 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hpow : 15 ^ (n + 1 + 1) = 15 * 15 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [s, hpow, ← ih]
    omega

/-! ## 3. Elementary Number Theory & Fermat's Little Theorem -/

theorem dvd_of_gcd_eq_one_mul_left {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 hdvd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · exact h1
  · exfalso
    apply hnd
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_of_gcd_eq_one_mul_left (prime_coprime_of_not_dvd hp ha) h)

/-- Binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [choose, ih, choose_gt (Nat.lt_succ_self m)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hrec : choose (m + 1) 1 = choose m 0 + choose m 1 := rfl
    rw [hrec, ih]
    simp [choose]
    omega

/-- Absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ r =>
      have h1 : choose 1 (r + 2) = 0 := choose_gt (by omega)
      have h2 : choose 0 (r + 1) = 0 := rfl
      rw [h1, h2]
      simp
  | succ m ih =>
    cases k with
    | zero =>
      have h1 : choose (m + 2) 1 = m + 2 := choose_one (m + 2)
      have h2 : choose (m + 1) 0 = 1 := rfl
      rw [h1, h2]
      omega
    | succ r =>
      have hrec : choose (m + 2) (r + 2) = choose (m + 1) (r + 1) + choose (m + 1) (r + 2) := rfl
      rw [hrec, Nat.mul_add]
      have ih1 := ih r
      have ih2 := ih (r + 1)
      have hsplit : (r + 2) * choose (m + 1) (r + 1) =
          (r + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by
        calc (r + 2) * choose (m + 1) (r + 1)
            = ((r + 1) + 1) * choose (m + 1) (r + 1) := rfl
          _ = (r + 1) * choose (m + 1) (r + 1) + 1 * choose (m + 1) (r + 1) := Nat.add_mul ..
          _ = (r + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by rw [Nat.one_mul]
      rw [hsplit, ih1, ih2]
      have hrec2 : choose (m + 1) (r + 1) = choose m r + choose m (r + 1) := rfl
      have hdist : (m + 1) * choose m r + (m + 1) * choose m (r + 1) =
          (m + 1) * choose (m + 1) (r + 1) := by
        rw [hrec2, Nat.mul_add]
      have hrhs : (m + 1 + 1) * choose (m + 1) (r + 1) =
          (m + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ n =>
    cases k with
    | zero => omega
    | succ r =>
      have habs := succ_mul_choose n r
      have hpdvd : (n + 1) ∣ (r + 1) * choose (n + 1) (r + 1) := ⟨choose n r, habs⟩
      have hnd : ¬ (n + 1) ∣ (r + 1) := by
        intro hd
        have := Nat.le_of_dvd (Nat.succ_pos r) hd
        omega
      exact dvd_of_gcd_eq_one_mul_left (prime_coprime_of_not_dvd hp hnd) hpdvd

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def finSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    finSum (fun i => c * f i) n = c * finSum f n := by
  induction n with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum, ih, Nat.mul_add]

theorem finSum_succ_first (f : Nat → Nat) (n : Nat) :
    finSum f (n + 1) = f 0 + finSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    have h1 : finSum f (m + 2) = finSum f (m + 1) + f (m + 1) := rfl
    have h2 : finSum (fun i => f (i + 1)) (m + 1) =
        finSum (fun i => f (i + 1)) m + f (m + 1) := rfl
    rw [h1, h2, ih]
    omega

theorem dvd_finSum {p : Nat} {f : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → p ∣ f i) : p ∣ finSum f n := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ m ih =>
    simp only [finSum]
    exact Nat.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem binomial_pow_add_one (a n : Nat) :
    (a + 1) ^ n = finSum (fun k => choose n k * a ^ k) (n + 1) := by
  induction n with
  | zero => simp [finSum, choose]
  | succ m ih =>
    have hpow : (a + 1) ^ (m + 1) = (a + 1) ^ m * a + (a + 1) ^ m := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    rw [hpow, ih]
    have hshift : ∀ r,
        finSum (fun k => choose (m + 1) k * a ^ k) (r + 1) =
        1 + finSum (fun j => choose m j * a ^ (j + 1)) r +
            finSum (fun j => choose m (j + 1) * a ^ (j + 1)) r := by
      intro r
      induction r with
      | zero => simp [finSum, choose]
      | succ t iht =>
        have hl : finSum (fun k => choose (m + 1) k * a ^ k) (t + 2) =
            finSum (fun k => choose (m + 1) k * a ^ k) (t + 1) +
            choose (m + 1) (t + 1) * a ^ (t + 1) := rfl
        have hr1 : finSum (fun j => choose m j * a ^ (j + 1)) (t + 1) =
            finSum (fun j => choose m j * a ^ (j + 1)) t + choose m t * a ^ (t + 1) := rfl
        have hr2 : finSum (fun j => choose m (j + 1) * a ^ (j + 1)) (t + 1) =
            finSum (fun j => choose m (j + 1) * a ^ (j + 1)) t + choose m (t + 1) * a ^ (t + 1) := rfl
        rw [hl, iht, hr1, hr2]
        have hch : choose (m + 1) (t + 1) = choose m t + choose m (t + 1) := rfl
        rw [hch, Nat.add_mul]
        omega
    rw [hshift (m + 1)]
    have h1 : finSum (fun j => choose m j * a ^ (j + 1)) (m + 1) =
        finSum (fun k => choose m k * a ^ k) (m + 1) * a := by
      have hfun : (fun j => choose m j * a ^ (j + 1)) = (fun j => a * (choose m j * a ^ j)) := by
        funext j
        rw [Nat.pow_succ]
        calc choose m j * (a ^ j * a) = (choose m j * a ^ j) * a := (Nat.mul_assoc ..).symm
          _ = a * (choose m j * a ^ j) := Nat.mul_comm ..
      rw [hfun, finSum_mul_left, Nat.mul_comm]
    have h2 : 1 + finSum (fun j => choose m (j + 1) * a ^ (j + 1)) (m + 1) =
        finSum (fun k => choose m k * a ^ k) (m + 1) := by
      have hlast : choose m (m + 1) * a ^ (m + 1) = 0 := by
        rw [choose_gt (Nat.lt_succ_self m), Nat.zero_mul]
      have hstep : finSum (fun j => choose m (j + 1) * a ^ (j + 1)) (m + 1) =
          finSum (fun j => choose m (j + 1) * a ^ (j + 1)) m + choose m (m + 1) * a ^ (m + 1) := rfl
      rw [hstep, hlast, Nat.add_zero]
      have hf := finSum_succ_first (fun k => choose m k * a ^ k) m
      simp only [choose, Nat.pow_zero, Nat.mul_one] at hf
      exact hf.symm
    omega

/-- Freshman's Dream: `(a + 1)^p ≡ a^p + 1 (mod p)` for prime `p`. -/
theorem pow_add_one_mod_prime {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [binomial_pow_add_one a p]
  cases p with
  | zero => have := hp.1; omega
  | succ m =>
    have hsplit_last : finSum (fun k => choose (m + 1) k * a ^ k) (m + 2) =
        finSum (fun k => choose (m + 1) k * a ^ k) (m + 1) +
        choose (m + 1) (m + 1) * a ^ (m + 1) := rfl
    rw [hsplit_last, choose_self, Nat.one_mul]
    have hmid := finSum_succ_first (fun k => choose (m + 1) k * a ^ k) m
    have h0 : choose (m + 1) 0 * a ^ 0 = 1 := by simp [choose]
    rw [h0] at hmid
    rw [hmid]
    have hdvd : (m + 1) ∣ finSum (fun j => choose (m + 1) (j + 1) * a ^ (j + 1)) m := by
      apply dvd_finSum
      intro j hj
      exact Nat.dvd_trans (prime_dvd_choose hp (Nat.succ_pos j) (by omega))
        (Nat.dvd_mul_right _ _)
    rcases hdvd with ⟨q, hq⟩
    rw [hq]
    have hrearr : 1 + (m + 1) * q + a ^ (m + 1) = (a ^ (m + 1) + 1) + (m + 1) * q := by omega
    rw [hrearr, Nat.add_mul_mod_self_left]

/-- Fermat's Little Theorem (additive form): `a^p ≡ a (mod p)` for prime `p`. -/
theorem fermat_little_pow {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp_pos : p ≥ 1 := by have := hp.1; omega
    have : 0 ^ p = 0 := Nat.zero_pow hp_pos
    rw [this]
  | succ k ih =>
    rw [pow_add_one_mod_prime hp k, Nat.add_mod, ih, ← Nat.add_mod]

/-- Fermat's Little Theorem (multiplicative form): `a^(p-1) ≡ 1 (mod p)` when `p ∤ a`. -/
theorem fermat_little_one {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : p ≥ 2 := hp.1
  have hfl : a ^ p % p = a % p := fermat_little_pow hp a
  have ha_pos : a ≥ 1 := by
    cases a with
    | zero => exact absurd (Nat.dvd_zero p) hnd
    | succ _ => exact Nat.succ_pos _
  have hpow_ge : a ^ (p - 1) ≥ 1 := Nat.pow_pos ha_pos
  have hsplit : a * a ^ (p - 1) = a ^ p := by
    have hp_eq : p = (p - 1) + 1 := by omega
    calc a * a ^ (p - 1) = a ^ (p - 1) * a := Nat.mul_comm ..
      _ = a ^ ((p - 1) + 1) := (Nat.pow_succ a (p - 1)).symm
      _ = a ^ p := by rw [← hp_eq]
  have hmul : a * (a ^ (p - 1) - 1) + a = a ^ p := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hle : a ≤ a * a ^ (p - 1) := by
      have : a * 1 ≤ a * a ^ (p - 1) := Nat.mul_le_mul_left a hpow_ge
      simpa using this
    omega
  have hpdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hmod : (a * (a ^ (p - 1) - 1) + a) % p = a % p := by rw [hmul, hfl]
    have h0 : (a * (a ^ (p - 1) - 1)) % p = 0 := by
      rw [Nat.add_mod] at hmod
      have hlt : a % p < p := Nat.mod_lt a (by omega)
      have hlt2 : (a * (a ^ (p - 1) - 1)) % p < p := Nat.mod_lt _ (by omega)
      by_cases hsum : (a * (a ^ (p - 1) - 1)) % p + a % p < p
      · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    exact Nat.dvd_of_mod_eq_zero h0
  have hpdvd1 : p ∣ a ^ (p - 1) - 1 :=
    dvd_of_gcd_eq_one_mul_left (prime_coprime_of_not_dvd hp hnd) hpdvd
  rcases hpdvd1 with ⟨q, hq⟩
  have heq : a ^ (p - 1) = 1 + p * q := by omega
  rw [heq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hp2

/-- Pure-Nat Euclidean order lemma: if `a^x ≡ 1` and `a^y ≡ 1 (mod p)` (with `p ≥ 2`),
    then `a^(gcd x y) ≡ 1 (mod p)`. -/
theorem pow_gcd_mod_eq_one {p a : Nat} :
    ∀ n x y : Nat, x + y ≤ n →
      a ^ x % p = 1 → a ^ y % p = 1 → a ^ (Nat.gcd x y) % p = 1 := by
  intro n
  induction n with
  | zero =>
    intro x y hxy hx _
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    simpa using hx
  | succ m ih =>
    intro x y hxy hx hy
    by_cases hx0 : x = 0
    · subst hx0; simpa using hy
    · by_cases hy0 : y = 0
      · subst hy0; simpa using hx
      · by_cases hle : y ≤ x
        · have hsub : a ^ (x - y) % p = 1 := by
            have hdecomp : a ^ x = a ^ (x - y) * a ^ y := by
              rw [← Nat.pow_add]
              have : x - y + y = x := by omega
              rw [this]
            have h1 : (a ^ (x - y) * a ^ y) % p = 1 := by rw [← hdecomp]; exact hx
            rw [Nat.mul_mod, hy, Nat.mul_one, Nat.mod_mod] at h1
            exact h1
          have hgcd : Nat.gcd x y = Nat.gcd (x - y) y := by
            have h1 : x = (x - y) + y := by omega
            calc Nat.gcd x y = Nat.gcd ((x - y) + y) y := by rw [← h1]
              _ = Nat.gcd y ((x - y) + y) := Nat.gcd_comm ..
              _ = Nat.gcd y (x - y) := Nat.gcd_add_self_right y (x - y)
              _ = Nat.gcd (x - y) y := Nat.gcd_comm ..
          rw [hgcd]
          exact ih (x - y) y (by omega) hsub hy
        · have hsub : a ^ (y - x) % p = 1 := by
            have hdecomp : a ^ y = a ^ (y - x) * a ^ x := by
              rw [← Nat.pow_add]
              have : y - x + x = y := by omega
              rw [this]
            have h1 : (a ^ (y - x) * a ^ x) % p = 1 := by rw [← hdecomp]; exact hy
            rw [Nat.mul_mod, hx, Nat.mul_one, Nat.mod_mod] at h1
            exact h1
          have hgcd : Nat.gcd x y = Nat.gcd x (y - x) := by
            have h1 : y = (y - x) + x := by omega
            calc Nat.gcd x y = Nat.gcd x ((y - x) + x) := by rw [← h1]
              _ = Nat.gcd x (y - x) := Nat.gcd_add_self_right x (y - x)
          rw [hgcd]
          exact ih x (y - x) (by omega) hx hsub

/-! ## 4. Part 1: Every Term of A014865 is Odd -/

/-- Exact 2-adic factorization of any positive integer: `k = 2^e * u` with `u` odd. -/
theorem exists_two_adic (k : Nat) : k > 0 → ∃ e u : Nat, k = 2 ^ e * u ∧ u % 2 = 1 := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hev : n % 2 = 0
    · have hhalf_pos : n / 2 > 0 := by omega
      have hhalf_lt : n / 2 < n := by omega
      rcases ih (n / 2) hhalf_lt hhalf_pos with ⟨e, u, hnu, hu⟩
      refine ⟨e + 1, u, ?_, hu⟩
      have h2n : n = 2 * (n / 2) := by omega
      calc n = 2 * (n / 2) := h2n
        _ = 2 * (2 ^ e * u) := by rw [hnu]
        _ = (2 ^ e * 2) * u := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ e)]
        _ = 2 ^ (e + 1) * u := by rw [Nat.pow_succ]
    · exact ⟨0, n, by simp, by omega⟩

theorem mod8_pow_225 (u : Nat) : 225 ^ u % 8 = 1 := by
  induction u with
  | zero => decide
  | succ m ihm =>
    rw [Nat.pow_succ, Nat.mul_mod, ihm]

theorem odd_pow_15 (m : Nat) : 15 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk]

/-- Key 2-adic lifting lemma: for all `e ≥ 1` and `u : Nat`, `2^(e+2) ∣ 15^(2^e * u) - 1`. -/
theorem two_pow_dvd_fifteen_pow_sub_one (e u : Nat) (he : e ≥ 1) :
    2 ^ (e + 2) ∣ 15 ^ (2 ^ e * u) - 1 := by
  induction e with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      have hpow : 15 ^ (2 ^ 1 * u) = 225 ^ u := by
        have h1 : 2 ^ 1 * u = 2 * u := by omega
        rw [h1, Nat.pow_mul]
      rw [hpow]
      have hmod := mod8_pow_225 u
      have hge1 : 225 ^ u ≥ 1 := Nat.pow_pos (by decide : 225 > 0)
      have hsub0 : (225 ^ u - 1) % 8 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hsub0
    | succ t =>
      have hprev : 2 ^ (t + 1 + 2) ∣ 15 ^ (2 ^ (t + 1) * u) - 1 := ih (by omega)
      let X := 15 ^ (2 ^ (t + 1) * u)
      have hX_pos : X ≥ 1 := Nat.pow_pos (by decide : 15 > 0)
      have hX_odd : X % 2 = 1 := odd_pow_15 (2 ^ (t + 1) * u)
      have h2_add : 2 ∣ X + 1 := by omega
      have hsq : 15 ^ (2 ^ (t + 2) * u) = X * X := by
        have hexp : 2 ^ (t + 2) * u = 2 ^ (t + 1) * u + 2 ^ (t + 1) * u := by
          rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]
        rw [hexp, Nat.pow_add]
      have hdiff : X * X - 1 = (X - 1) * (X + 1) := by
        have h1 : (X - 1) * (X + 1) + 1 = X * X := by
          have ha : (X - 1) * (X + 1) = (X - 1) * X + (X - 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          have hb : (X - 1) * X + X = X * X := by
            have : (X - 1) + 1 = X := by omega
            calc (X - 1) * X + X = (X - 1) * X + 1 * X := by rw [Nat.one_mul]
              _ = ((X - 1) + 1) * X := by rw [← Nat.add_mul]
              _ = X * X := by rw [this]
          omega
        omega
      rw [hsq, hdiff]
      have hpow_step : 2 ^ (t + 2 + 2) = 2 ^ (t + 1 + 2) * 2 := by rw [Nat.pow_succ]
      rw [hpow_step]
      exact Nat.mul_dvd_mul hprev h2_add

/-- Theorem 1 (OEIS A014865 Conjecture Part 1): Every term of A014865 is odd. -/
theorem a014865_odd {k : Nat} (hk : InA014865 k) : k % 2 = 1 := by
  by_cases hodd : k % 2 = 1
  · exact hodd
  · exfalso
    rcases exists_two_adic k (by have := hk.1; omega) with ⟨e, u, hku, hu⟩
    have he_pos : e ≥ 1 := by
      cases e with
      | zero => simp at hku; omega
      | succ _ => exact Nat.succ_pos _
    have h2e_dvd_k : 2 ^ e ∣ k := ⟨u, hku⟩
    have h2e_dvd_s : 2 ^ e ∣ s k := Nat.dvd_trans h2e_dvd_k hk.2
    have h4_dvd_196 : 2 ^ 2 ∣ 196 := by decide
    have h2e2_dvd_196s : 2 ^ (e + 2) ∣ 196 * s k := by
      have : 2 ^ (e + 2) = 2 ^ 2 * 2 ^ e := by rw [Nat.add_comm, Nat.pow_add]
      rw [this]
      exact Nat.mul_dvd_mul h4_dvd_196 h2e_dvd_s
    have h2e2_dvd_pow : 2 ^ (e + 2) ∣ 15 ^ k - 1 := by
      rw [hku]
      exact two_pow_dvd_fifteen_pow_sub_one e u he_pos
    have h15k_ge1 : 15 ^ k ≥ 1 := Nat.pow_pos (by decide : 15 > 0)
    have hcf := s_closed_form k
    have hsum_eq : 196 * s k + 14 * k = 15 * (15 ^ k - 1) := by
      have h1 : 15 ^ (k + 1) = 15 * 15 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 15 * (15 ^ k - 1) + 15 = 15 * 15 ^ k := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have : 15 * 1 ≤ 15 * 15 ^ k := Nat.mul_le_mul_left 15 h15k_ge1
        omega
      omega
    have h2e2_dvd_rhs : 2 ^ (e + 2) ∣ 196 * s k + 14 * k := by
      rw [hsum_eq]
      exact Nat.dvd_trans h2e2_dvd_pow (Nat.dvd_mul_left _ 15)
    have h2e2_dvd_14k : 2 ^ (e + 2) ∣ 14 * k :=
      (Nat.dvd_add_right h2e2_dvd_196s).mp h2e2_dvd_rhs
    have h14k_eq : 14 * k = 2 ^ (e + 1) * (7 * u) := by
      rw [hku, Nat.pow_succ]
      calc 14 * (2 ^ e * u) = (2 * 7) * (2 ^ e * u) := rfl
        _ = (2 ^ e * 2) * (7 * u) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm 7 (2 ^ e) u, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ e)]
    have hstep : 2 ^ (e + 1) * 2 ∣ 2 ^ (e + 1) * (7 * u) := by
      rw [← Nat.pow_succ, ← h14k_eq]
      exact h2e2_dvd_14k
    have h2_dvd_7u : 2 ∣ 7 * u :=
      Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 2 > 0)) hstep
    omega

/-! ## 5. Part 3 & Part 2: Divisibility by 3, 5, or 7 and Compositeness for `k > 7` -/

/-- Find the smallest divisor `d ≥ 2` of `n ≥ 2` by searching upwards from `d`. -/
def leastDivFrom (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if d ∣ n then d else leastDivFrom n (d + 1) fuel'

theorem leastDivFrom_spec {n d fuel : Nat} (hd : d ≥ 2) (hcov : n < d + fuel) (hd_le : d ≤ n)
    (hnone : ∀ x, 2 ≤ x → x < d → ¬ (x ∣ n)) :
    let p := leastDivFrom n d fuel
    p ≥ 2 ∧ p ∣ n ∧ ∀ x, 2 ≤ x → x < p → ¬ (x ∣ n) := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel' ih =>
    simp only [leastDivFrom]
    by_cases hdiv : d ∣ n
    · simp only [if_pos hdiv]
      exact ⟨hd, hdiv, hnone⟩
    · simp only [if_neg hdiv]
      have hd1_le : d + 1 ≤ n := by
        by_cases heq : d = n
        · subst heq; exact absurd (Nat.dvd_refl d) hdiv
        · omega
      exact ih (by omega) (by omega) hd1_le (fun x hx2 hxlt => by
        by_cases hxd : x = d
        · subst hxd; exact hdiv
        · exact hnone x hx2 (by omega))

/-- Every integer `k ≥ 2` has a least divisor `p ≥ 2`, which is prime and satisfies `gcd k (p - 1) = 1`. -/
theorem exists_least_prime_factor {k : Nat} (hk : k ≥ 2) :
    ∃ p : Nat, IsPrime p ∧ p ∣ k ∧ Nat.gcd k (p - 1) = 1 := by
  have hspec := leastDivFrom_spec (n := k) (d := 2) (fuel := k) (by omega) (by omega) (by omega)
    (fun x hx2 hxlt => by omega)
  let p := leastDivFrom k 2 k
  rcases hspec with ⟨hp2, hpk, hmin⟩
  have hp_prime : IsPrime p := by
    refine ⟨hp2, fun d hd => ?_⟩
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exfalso
        have hd_pos : d > 0 := by
          cases d with
          | zero => rcases hd with ⟨q, hq⟩; simp at hq; omega
          | succ _ => exact Nat.succ_pos _
        have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
        exact hmin d (by omega) (by omega) (Nat.dvd_trans hd hpk)
  have hcop : Nat.gcd k (p - 1) = 1 := by
    let g := Nat.gcd k (p - 1)
    by_cases hg1 : g = 1
    · exact hg1
    · exfalso
      have hg_pos : g > 0 := by
        have hne : g ≠ 0 := fun h0 => by
          have := (Nat.gcd_eq_zero_iff.mp h0).1; omega
        omega
      have hg_le : g ≤ p - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k (p - 1))
      exact hmin g (by omega) (by omega) (Nat.gcd_dvd_left k (p - 1))
  exact ⟨p, hp_prime, hpk, hcop⟩

/-- Theorem 2 (OEIS A014865 Conjecture Part 3):
    Every term `k > 1` of A014865 is divisible by 3, 5, or 7. -/
theorem a014865_dvd_3_or_5_or_7 {k : Nat} (hk : InA014865 k) (hgt1 : k > 1) :
    3 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k := by
  by_cases h3 : 3 ∣ k
  · exact Or.inl h3
  · by_cases h5 : 5 ∣ k
    · exact Or.inr (Or.inl h5)
    · by_cases h7 : 7 ∣ k
      · exact Or.inr (Or.inr h7)
      · exfalso
        have hodd : k % 2 = 1 := a014865_odd hk
        rcases exists_least_prime_factor (by omega : k ≥ 2) with ⟨p, hp, hpk, hcop⟩
        have hp_ne_2 : p ≠ 2 := by
          intro h2; subst h2; rcases hpk with ⟨q, hq⟩; omega
        have hp_ne_3 : p ≠ 3 := by
          intro h; subst h; exact h3 hpk
        have hp_ne_5 : p ≠ 5 := by
          intro h; subst h; exact h5 hpk
        have hp_ne_7 : p ≠ 7 := by
          intro h; subst h; exact h7 hpk
        have hp_ndvd_15 : ¬ p ∣ 15 := by
          intro hd
          rcases prime_dvd_mul hp (by simpa using hd : p ∣ 3 * 5) with h3' | h5'
          · have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3'
            have := hp.1
            omega
          · have hle : p ≤ 5 := Nat.le_of_dvd (by decide) h5'
            have := hp.1
            have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
            rcases hcases with rfl | rfl | rfl | rfl
            · exact hp_ne_2 rfl
            · exact hp_ne_3 rfl
            · rcases hp.2 2 (by decide) with h | h <;> omega
            · exact hp_ne_5 rfl
        have hp_ndvd_14 : ¬ p ∣ 14 := by
          intro hd
          rcases prime_dvd_mul hp (by simpa using hd : p ∣ 2 * 7) with h2' | h7'
          · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
            have := hp.1; omega
          · have hle : p ≤ 7 := Nat.le_of_dvd (by decide) h7'
            have := hp.1
            have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hp_ne_2 rfl
            · exact hp_ne_3 rfl
            · rcases hp.2 2 (by decide) with h | h <;> omega
            · exact hp_ne_5 rfl
            · rcases hp.2 2 (by decide) with h | h <;> omega
            · exact hp_ne_7 rfl
        have hp_dvd_s : p ∣ s k := Nat.dvd_trans hpk hk.2
        have hp_dvd_lhs : p ∣ 196 * s k + 14 * k :=
          Nat.dvd_add (Nat.dvd_trans hp_dvd_s (Nat.dvd_mul_left _ 196))
            (Nat.dvd_trans hpk (Nat.dvd_mul_left _ 14))
        have h15k_ge1 : 15 ^ k ≥ 1 := Nat.pow_pos (by decide : 15 > 0)
        have hsum_eq : 196 * s k + 14 * k = 15 * (15 ^ k - 1) := by
          have hcf := s_closed_form k
          have h1 : 15 ^ (k + 1) = 15 * 15 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          have h2 : 15 * (15 ^ k - 1) + 15 = 15 * 15 ^ k := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have : 15 * 1 ≤ 15 * 15 ^ k := Nat.mul_le_mul_left 15 h15k_ge1
            omega
          omega
        rw [hsum_eq] at hp_dvd_lhs
        have hp_dvd_pow : p ∣ 15 ^ k - 1 :=
          dvd_of_gcd_eq_one_mul_left (prime_coprime_of_not_dvd hp hp_ndvd_15) hp_dvd_lhs
        have hpow_k : 15 ^ k % p = 1 := by
          rcases hp_dvd_pow with ⟨q, hq⟩
          have heq : 15 ^ k = 1 + p * q := by omega
          rw [heq, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt hp.1
        have hpow_pm1 : 15 ^ (p - 1) % p = 1 := fermat_little_one hp hp_ndvd_15
        have hpow_gcd : 15 ^ (Nat.gcd k (p - 1)) % p = 1 :=
          pow_gcd_mod_eq_one (k + (p - 1)) k (p - 1) (Nat.le_refl _) hpow_k hpow_pm1
        rw [hcop, Nat.pow_one] at hpow_gcd
        have hp_dvd_14 : p ∣ 14 := by
          have hdiv_eq : 15 = p * (15 / p) + 15 % p := (Nat.div_add_mod 15 p).symm
          rw [hpow_gcd] at hdiv_eq
          exact ⟨15 / p, by omega⟩
        exact hp_ndvd_14 hp_dvd_14

/-- Theorem 3 (OEIS A014865 Conjecture Part 2):
    Every term `k > 7` of A014865 is composite. -/
theorem a014865_gt_7_composite {k : Nat} (hk : InA014865 k) (hgt7 : k > 7) :
    IsComposite k := by
  refine ⟨by omega, fun hprime => ?_⟩
  rcases a014865_dvd_3_or_5_or_7 hk (by omega) with h3 | h5 | h7
  · rcases hprime.2 3 h3 with h | h <;> omega
  · rcases hprime.2 5 h5 with h | h <;> omega
  · rcases hprime.2 7 h7 with h | h <;> omega

/-- Theorem 4 (Combined Resolution of Harvey P. Dale's 2020 Conjecture on OEIS A014865):
    For every term `k ∈ A014865`:
      (1) `k` is odd;
      (2) if `k > 7`, then `k` is composite;
      (3) if `k > 1`, then `3 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k`. -/
theorem a014865_all_three_parts {k : Nat} (hk : InA014865 k) :
    k % 2 = 1 ∧ (k > 7 → IsComposite k) ∧ (k > 1 → 3 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k) :=
  ⟨a014865_odd hk, a014865_gt_7_composite hk, a014865_dvd_3_or_5_or_7 hk⟩

/-! ## 6. Concrete Kernel-Verified Initial Terms -/

theorem witnesses_A014865 :
    InA014865 1 ∧ InA014865 3 ∧ InA014865 5 ∧ InA014865 7 ∧
    InA014865 15 ∧ InA014865 21 ∧ InA014865 35 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
          ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
          ⟨by decide, by decide⟩⟩

end OEIS_A014865

#print axioms OEIS_A014865.s_closed_form
#print axioms OEIS_A014865.a014865_odd
#print axioms OEIS_A014865.a014865_dvd_3_or_5_or_7
#print axioms OEIS_A014865.a014865_gt_7_composite
#print axioms OEIS_A014865.a014865_all_three_parts
#print axioms OEIS_A014865.witnesses_A014865
