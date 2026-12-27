/-
  OEIS A394815: Unconditional Proof of Divisibility by 36 and Complete Structural Classification
  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Toolchain: Pure Lean 4 Core v4.33.1 (zero external imports, zero sorry, standard axioms only)

  OEIS A394815 (Aied Sulaiman, May 1, 2026):
    "Numbers k in A014574 (averages of twin prime pairs) such that gcd(k, sigma(k)) = 2."
    Open Conjecture (OEIS A394815): "Every term is divisible by 36."

  Main Kernel-Verified Results:
    1. `a394815_dvd_6`                  : Every term k satisfies 6 ∣ k.
    2. `a394815_v2_pos_even`            : For every term k, v_2(k) >= 2 and v_2(k) is even (hence 4 ∣ k).
    3. `a394815_v3_pos_even`            : For every term k, v_3(k) >= 2 and v_3(k) is even (hence 9 ∣ k).
    4. `a394815_dvd_36`                 : Every term k satisfies 36 ∣ k. (Proves OEIS A394815 Conjecture.)
    5. `a394815_odd_exp_prime_congruence`: Every prime p dividing k to an odd exponent e satisfies
                                          p ≡ 1 (mod 12) and e ≡ 1 (mod 4).
    6. `a394815_at_most_one_odd_exp_prime`: At most one prime divides k to an odd exponent.
    7. `a394815_canonical_factorization`: Every term k has canonical form k = p * s^2 with
                                          p prime, p ≡ 1 (mod 12), and 6 ∣ s.
    8. `witness_5652`                   : Kernel-verified first term k = 5652 = 36 * 157 ∈ A394815.
-/

namespace OEIS_A394815

/-! ## 1. Core Definitions -/

/-- Primality predicate on natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- List of all positive divisors of `n` in ascending order. -/
def divs (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => decide (d > 0 ∧ d ∣ n))

/-- Sum-of-divisors function σ(n) = ∑_{d ∣ n, d > 0} d. -/
def sigma (n : Nat) : Nat :=
  listSum (divs n)

/-- Exact prime-power multiplicity: `p^e ‖ n` (i.e. `p^e ∣ n` and `¬ p^(e+1) ∣ n`). -/
def ExactPow (p e n : Nat) : Prop :=
  p ^ e ∣ n ∧ ¬ (p ^ (e + 1) ∣ n)

/-- Membership predicate for OEIS A394815. -/
def InA394815 (k : Nat) : Prop :=
  IsPrime (k - 1) ∧ IsPrime (k + 1) ∧ Nat.gcd k (sigma k) = 2

/-! ## 2. Elementary Number Theory Helpers -/

theorem dvd_mul_right_of_dvd {a b c : Nat} (h : a ∣ c) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_left c b)

theorem dvd_mul_left_of_dvd {a b c : Nat} (h : a ∣ b) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_right b c)

theorem dvd_of_gcd_eq_one_mul_left {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  have h1 : a ∣ a * c := Nat.dvd_mul_right a c
  have h2 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 hdvd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h2
  exact h2

theorem dvd_of_gcd_eq_one_mul_right {a b c : Nat} (hcop : Nat.gcd a c = 1) (hdvd : a ∣ b * c) :
    a ∣ b := by
  rw [Nat.mul_comm] at hdvd
  exact dvd_of_gcd_eq_one_mul_left hcop hdvd

theorem coprime_mul_right {a b c : Nat} (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  have h1 : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left a (b * c)
  have h2 : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hgb : Nat.gcd (Nat.gcd a (b * c)) b = 1 := by
    have hd1 : Nat.gcd (Nat.gcd a (b * c)) b ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) h1
    have hd2 : Nat.gcd (Nat.gcd a (b * c)) b ∣ b := Nat.gcd_dvd_right _ _
    have hdg : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
    rw [hab] at hdg
    exact Nat.eq_one_of_dvd_one hdg
  have h3 : Nat.gcd a (b * c) ∣ c := dvd_of_gcd_eq_one_mul_left hgb h2
  have h4 : Nat.gcd a (b * c) ∣ Nat.gcd a c := Nat.dvd_gcd h1 h3
  rw [hac] at h4
  exact Nat.eq_one_of_dvd_one h4

theorem coprime_mul_left {a b c : Nat} (hac : Nat.gcd a c = 1) (hbc : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  rw [Nat.gcd_comm] at hac hbc ⊢
  exact coprime_mul_right hac hbc

theorem coprime_pow_right {a b : Nat} (h : Nat.gcd a b = 1) (e : Nat) :
    Nat.gcd a (b ^ e) = 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact coprime_mul_right ih h

theorem coprime_pow_left {a b : Nat} (h : Nat.gcd a b = 1) (e : Nat) :
    Nat.gcd (a ^ e) b = 1 := by
  rw [Nat.gcd_comm] at h ⊢
  exact coprime_pow_right h e

theorem coprime_of_dvd_left {a b c : Nat} (hd : a ∣ b) (hcop : Nat.gcd b c = 1) :
    Nat.gcd a c = 1 := by
  have h1 : Nat.gcd a c ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left a c) hd
  have h2 : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
  have h3 : Nat.gcd a c ∣ Nat.gcd b c := Nat.dvd_gcd h1 h2
  rw [hcop] at h3
  exact Nat.eq_one_of_dvd_one h3

theorem coprime_of_dvd_right {a b c : Nat} (hd : a ∣ c) (hcop : Nat.gcd b c = 1) :
    Nat.gcd b a = 1 := by
  rw [Nat.gcd_comm] at hcop ⊢
  exact coprime_of_dvd_left hd hcop

theorem mul_dvd_of_coprime {a b n : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := dvd_of_gcd_eq_one_mul_left (by rw [Nat.gcd_comm]; exact hcop) hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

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

theorem prime_coprime_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  apply prime_coprime_of_not_dvd hp
  intro hd
  rcases hq.2 p hd with h1 | h2
  · have := hp.1; omega
  · exact hne h2

/-- Every divisor of `p^e` (for prime `p`) is `p^i` for some `i ≤ e`. -/
theorem dvd_prime_pow {p e d : Nat} (hp : IsPrime p) (hd : d ∣ p ^ e) :
    ∃ i, i ≤ e ∧ d = p ^ i := by
  induction e generalizing d with
  | zero =>
    have : d = 1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    exact ⟨0, Nat.le_refl 0, by simpa using this⟩
  | succ k ih =>
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨m, rfl⟩
      have hm : m ∣ p ^ k := by
        rw [Nat.pow_succ] at hd
        have hp_pos : p > 0 := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
        rw [Nat.mul_comm p m, Nat.mul_comm (p ^ k) p] at hd
        rw [Nat.mul_comm p (p ^ k)] at hd
        exact Nat.dvd_of_mul_dvd_mul_right hp_pos hd
      rcases ih hm with ⟨i, hi, rfl⟩
      exact ⟨i + 1, Nat.succ_le_succ hi, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hcop : Nat.gcd d p = 1 := by
        rw [Nat.gcd_comm]
        exact prime_coprime_of_not_dvd hp hpd
      have hdk : d ∣ p ^ k := by
        rw [Nat.pow_succ] at hd
        exact dvd_of_gcd_eq_one_mul_right hcop hd
      rcases ih hdk with ⟨i, hi, rfl⟩
      exact ⟨i, Nat.le_trans hi (Nat.le_succ k), rfl⟩

/-- Factorization of a positive integer into its exact `p`-power and `p`-free part. -/
theorem exists_exact_pow (p : Nat) (hp : p ≥ 2) :
    ∀ n : Nat, n > 0 → ∃ e m : Nat, n = p ^ e * m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · rcases hd with ⟨q, hq⟩
      have hq_pos : q > 0 := by
        cases q with
        | zero => simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      have hq_lt : q < n := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
        omega
      rcases ih q hq_lt hq_pos with ⟨e, m, hqm, hnd⟩
      refine ⟨e + 1, m, ?_, hnd⟩
      calc n = p * q := hq
        _ = p * (p ^ e * m) := by rw [hqm]
        _ = (p * p ^ e) * m := by rw [Nat.mul_assoc]
        _ = p ^ (e + 1) * m := by rw [Nat.pow_succ, Nat.mul_comm p (p ^ e)]
    · exact ⟨0, n, by simp, hd⟩

theorem exact_pow_of_decomp {p e m : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ m) :
    ExactPow p e (p ^ e * m) := by
  refine ⟨Nat.dvd_mul_right (p ^ e) m, ?_⟩
  intro h
  rw [Nat.pow_succ] at h
  have hp_pos : p > 0 := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  have hpe_pos : p ^ e > 0 := Nat.pow_pos hp_pos
  exact hnd (Nat.dvd_of_mul_dvd_mul_left hpe_pos h)

theorem exact_pow_unique {p e1 e2 n : Nat} (h1 : ExactPow p e1 n) (h2 : ExactPow p e2 n) :
    e1 = e2 := by
  rcases Nat.lt_trichotomy e1 e2 with hlt | heq | hgt
  · exfalso
    exact h1.2 (Nat.dvd_trans (Nat.pow_dvd_pow p hlt) h2.1)
  · exact heq
  · exfalso
    exact h2.2 (Nat.dvd_trans (Nat.pow_dvd_pow p hgt) h1.1)

/-! ## 3. List Sum & Multiplicativity of `sigma` -/

theorem listSum_append (l1 l2 : List Nat) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map_mul (c : Nat) (l : List Nat) :
    listSum (l.map (fun y => c * y)) = c * listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons y ys ih => simp [listSum, ih, Nat.mul_add]

theorem listSum_flatMap_mul (l1 l2 : List Nat) :
    listSum (l1.flatMap (fun x => l2.map (fun y => x * y))) = listSum l1 * listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [List.flatMap_cons, listSum_append, listSum_map_mul, ih, listSum, Nat.add_mul]

/-- Erase one occurrence of `a` from a list of `Nat`. -/
def eraseOne (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

theorem listSum_eraseOne {a : Nat} {l : List Nat} (h : a ∈ l) :
    listSum l = a + listSum (eraseOne a l) := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    simp only [eraseOne]
    by_cases hxa : x = a
    · subst hxa
      simp [listSum]
    · simp only [if_neg hxa, listSum]
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      rw [ih hmem]
      omega

theorem mem_eraseOne_of_nodup {a y : Nat} {l : List Nat} (hn : l.Nodup) :
    y ∈ eraseOne a l ↔ y ∈ l ∧ y ≠ a := by
  induction l with
  | nil => simp [eraseOne]
  | cons x xs ih =>
    have hxn : x ∉ xs := (List.nodup_cons.mp hn).1
    have hxsn : xs.Nodup := (List.nodup_cons.mp hn).2
    simp only [eraseOne]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      constructor
      · intro hy
        exact ⟨List.mem_cons_of_mem x hy, fun heq => hxn (heq ▸ hy)⟩
      · rintro ⟨hy, hne⟩
        cases hy with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
    · simp only [if_neg hxa, List.mem_cons]
      rw [ih hxsn]
      constructor
      · rintro (rfl | ⟨hy, hne⟩)
        · exact ⟨Or.inl rfl, hxa⟩
        · exact ⟨Or.inr hy, hne⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hne⟩

theorem nodup_eraseOne {a : Nat} {l : List Nat} (hn : l.Nodup) :
    (eraseOne a l).Nodup := by
  induction l with
  | nil => simp [eraseOne]
  | cons x xs ih =>
    have hxn : x ∉ xs := (List.nodup_cons.mp hn).1
    have hxsn : xs.Nodup := (List.nodup_cons.mp hn).2
    simp only [eraseOne]
    by_cases hxa : x = a
    · simp [if_pos hxa, hxsn]
    · simp only [if_neg hxa, List.nodup_cons]
      refine ⟨?_, ih hxsn⟩
      intro hmem
      exact hxn ((mem_eraseOne_of_nodup hxsn).mp hmem).1

theorem listSum_eq_of_nodup_iff {l1 l2 : List Nat}
    (hn1 : l1.Nodup) (hn2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    listSum l1 = listSum l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List Nat) := (hiff y).mpr (List.mem_cons_self ..)
      contradiction
  | cons x xs ih =>
    have hxn : x ∉ xs := (List.nodup_cons.mp hn1).1
    have hxsn : xs.Nodup := (List.nodup_cons.mp hn1).2
    have hx2 : x ∈ l2 := (hiff x).mp (List.mem_cons_self ..)
    rw [listSum, listSum_eraseOne hx2]
    congr 1
    apply ih hxsn (nodup_eraseOne hn2)
    intro y
    rw [mem_eraseOne_of_nodup hn2]
    constructor
    · intro hy
      refine ⟨(hiff y).mp (List.mem_cons_of_mem x hy), ?_⟩
      intro heq
      exact hxn (heq ▸ hy)
    · rintro ⟨hy, hne⟩
      have hy1 := (hiff y).mpr hy
      cases hy1 with
      | head => exact absurd rfl hne
      | tail _ hm => exact hm

theorem mem_divs_iff {n d : Nat} (hn : n > 0) : d ∈ divs n ↔ d > 0 ∧ d ∣ n := by
  simp only [divs, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hpos, hd⟩; exact ⟨hpos, hd⟩
  · rintro ⟨hpos, hd⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hpos, hd⟩

theorem nodup_divs (n : Nat) : (divs n).Nodup :=
  (@List.nodup_range (n + 1)).filter _

theorem gcd_mul_of_coprime_left {a b x y : Nat}
    (hcop : Nat.gcd a b = 1) (hx : x ∣ a) (hy : y ∣ b) :
    Nat.gcd (x * y) a = x := by
  have hy_cop : Nat.gcd y a = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_of_dvd_right hy hcop
  have h1 : x ∣ Nat.gcd (x * y) a := Nat.dvd_gcd (Nat.dvd_mul_right x y) hx
  have h2 : Nat.gcd (x * y) a ∣ x := by
    have hgy : Nat.gcd (Nat.gcd (x * y) a) y = 1 :=
      coprime_of_dvd_left (Nat.gcd_dvd_right (x * y) a) (by rw [Nat.gcd_comm]; exact hy_cop)
    exact dvd_of_gcd_eq_one_mul_right hgy (Nat.gcd_dvd_left (x * y) a)
  exact Nat.dvd_antisymm h2 h1

theorem dvd_decomp_coprime {a b d : Nat} (ha : a > 0)
    (hcop : Nat.gcd a b = 1) (hd : d ∣ a * b) :
    d = Nat.gcd d a * Nat.gcd d b := by
  have hga : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
  have hgb : Nat.gcd d b ∣ d := Nat.gcd_dvd_left d b
  have hgcop : Nat.gcd (Nat.gcd d a) (Nat.gcd d b) = 1 :=
    coprime_of_dvd_left (Nat.gcd_dvd_right d a) (coprime_of_dvd_right (Nat.gcd_dvd_right d b) hcop)
  have hmul_dvd : Nat.gcd d a * Nat.gcd d b ∣ d := mul_dvd_of_coprime hgcop hga hgb
  have hga_pos : Nat.gcd d a > 0 := by
    have hne : Nat.gcd d a ≠ 0 := fun h0 => by
      have := (Nat.gcd_eq_zero_iff.mp h0).2
      omega
    omega
  have hd_dvd : d ∣ Nat.gcd d a * Nat.gcd d b := by
    rcases hga with ⟨q, hq⟩
    have hq_dvd_d : q ∣ d := ⟨Nat.gcd d a, by rw [Nat.mul_comm]; exact hq⟩
    rcases Nat.gcd_dvd_right d a with ⟨a', ha'⟩
    have hq_cop_a' : Nat.gcd q a' = 1 := by
      have hg_eq : Nat.gcd (Nat.gcd d a * q) (Nat.gcd d a * a') = Nat.gcd d a := by
        rw [← hq, ← ha']
      rw [Nat.gcd_mul_left] at hg_eq
      have : Nat.gcd d a * Nat.gcd q a' = Nat.gcd d a * 1 := by simpa using hg_eq
      exact Nat.eq_of_mul_eq_mul_left hga_pos this
    have hq_dvd_a'b : q ∣ a' * b := by
      have h1 : Nat.gcd d a * q ∣ Nat.gcd d a * (a' * b) := by
        rw [← hq, ← Nat.mul_assoc, ← ha']
        exact hd
      exact Nat.dvd_of_mul_dvd_mul_left hga_pos h1
    have hq_dvd_b : q ∣ b := dvd_of_gcd_eq_one_mul_left hq_cop_a' hq_dvd_a'b
    have hq_dvd_gb : q ∣ Nat.gcd d b := Nat.dvd_gcd hq_dvd_d hq_dvd_b
    have hstep : Nat.gcd d a * q ∣ Nat.gcd d a * Nat.gcd d b :=
      Nat.mul_dvd_mul_left (Nat.gcd d a) hq_dvd_gb
    rwa [← hq] at hstep
  exact Nat.dvd_antisymm hd_dvd hmul_dvd

theorem nodup_map_inj {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b) {l : List Nat}
    (hn : l.Nodup) : (l.map f).Nodup :=
  hn.map f (fun _ _ hne heq => hne (hinj _ _ heq))

theorem nodup_append_of_disjoint {l1 l2 : List Nat}
    (hn1 : l1.Nodup) (hn2 : l2.Nodup) (hdisj : ∀ z, z ∈ l1 → z ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using hn2
  | cons x xs ih =>
    have hxn : x ∉ xs := (List.nodup_cons.mp hn1).1
    have hxsn : xs.Nodup := (List.nodup_cons.mp hn1).2
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxsn (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hxn h1
    · exact hdisj x (List.mem_cons_self ..) h2

theorem nodup_flatMap_mul_aux {a b : Nat} (ha : a > 0) (hb : b > 0) (hcop : Nat.gcd a b = 1)
    (l1 : List Nat) (hn1 : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ divs a) :
    (l1.flatMap (fun x => (divs b).map (fun y => x * y))).Nodup := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    have hxn : x ∉ xs := (List.nodup_cons.mp hn1).1
    have hxsn : xs.Nodup := (List.nodup_cons.mp hn1).2
    have hxa : x ∈ divs a := hsub x (List.mem_cons_self ..)
    have hx_info := (mem_divs_iff ha).mp hxa
    have hhead_nodup : ((divs b).map (fun y => x * y)).Nodup :=
      nodup_map_inj (fun y1 y2 h => Nat.eq_of_mul_eq_mul_left hx_info.1 h) (nodup_divs b)
    have htail_nodup : (xs.flatMap (fun x' => (divs b).map (fun y => x' * y))).Nodup :=
      ih hxsn (fun x' hx' => hsub x' (List.mem_cons_of_mem x hx'))
    rw [List.flatMap_cons]
    apply nodup_append_of_disjoint hhead_nodup htail_nodup
    intro z hz1 hz2
    rcases List.mem_map.mp hz1 with ⟨y1, hy1, rfl⟩
    rcases List.mem_flatMap.mp hz2 with ⟨x', hx', hy2⟩
    rcases List.mem_map.mp hy2 with ⟨y2, hy2', heq⟩
    have hx'a : x' ∣ a := ((mem_divs_iff ha).mp (hsub x' (List.mem_cons_of_mem x hx'))).2
    have hy1b : y1 ∣ b := ((mem_divs_iff hb).mp hy1).2
    have hy2b : y2 ∣ b := ((mem_divs_iff hb).mp hy2').2
    have g1 := gcd_mul_of_coprime_left hcop hx_info.2 hy1b
    have g2 := gcd_mul_of_coprime_left hcop hx'a hy2b
    rw [heq] at g2
    have hxx' : x' = x := by rw [← g2, g1]
    exact hxn (hxx' ▸ hx')

/-- Multiplicativity of `sigma` on coprime positive integers. -/
theorem sigma_mul_coprime {a b : Nat} (ha : a > 0) (hb : b > 0) (hcop : Nat.gcd a b = 1) :
    sigma (a * b) = sigma a * sigma b := by
  unfold sigma
  rw [← listSum_flatMap_mul]
  apply listSum_eq_of_nodup_iff (nodup_divs (a * b))
    (nodup_flatMap_mul_aux ha hb hcop (divs a) (nodup_divs a) (fun _ h => h))
  intro d
  have hab : a * b > 0 := Nat.mul_pos ha hb
  rw [mem_divs_iff hab, List.mem_flatMap]
  constructor
  · rintro ⟨_, hd⟩
    refine ⟨Nat.gcd d a, ?_, ?_⟩
    · rw [mem_divs_iff ha]
      refine ⟨?_, Nat.gcd_dvd_right d a⟩
      have : Nat.gcd d a ≠ 0 := fun h0 => by
        have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
      omega
    · rw [List.mem_map]
      refine ⟨Nat.gcd d b, ?_, (dvd_decomp_coprime ha hcop hd).symm⟩
      rw [mem_divs_iff hb]
      refine ⟨?_, Nat.gcd_dvd_right d b⟩
      have : Nat.gcd d b ≠ 0 := fun h0 => by
        have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
      omega
  · rintro ⟨x, hx, hy⟩
    rw [List.mem_map] at hy
    rcases hy with ⟨y, hy, rfl⟩
    have hx' := (mem_divs_iff ha).mp hx
    have hy' := (mem_divs_iff hb).mp hy
    exact ⟨Nat.mul_pos hx'.1 hy'.1, Nat.mul_dvd_mul hx'.2 hy'.2⟩

/-! ## 4. Prime Power Formula & Modular Properties of `sigma (p^e)` -/

/-- Geometric sum `1 + p + p^2 + ... + p^e`. -/
def geomSum (p : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => geomSum p e + p ^ (e + 1)

theorem listSum_map_pow (p e : Nat) :
    listSum ((List.range (e + 1)).map (fun i => p ^ i)) = geomSum p e := by
  induction e with
  | zero => simp [geomSum, listSum]
  | succ k ih =>
    rw [List.range_succ, List.map_append, listSum_append, ih]
    simp [geomSum, listSum]

theorem pow_strict_mono {p : Nat} (hp : p ≥ 2) {i j : Nat} (hij : i < j) : p ^ i < p ^ j := by
  have hp_pos : p > 0 := by omega
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k
    · subst h
      rw [Nat.pow_succ]
      have hpos : p ^ i > 0 := Nat.pow_pos hp_pos
      have : p ^ i * 2 ≤ p ^ i * p := Nat.mul_le_mul_left (p ^ i) hp
      omega
    · have hik : i < k := by omega
      have h1 := ih hik
      rw [Nat.pow_succ]
      have hpos : p ^ k > 0 := Nat.pow_pos hp_pos
      have : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left (p ^ k) hp
      omega

theorem pow_injective {p : Nat} (hp : p ≥ 2) {i j : Nat} (h : p ^ i = p ^ j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (pow_strict_mono hp hlt))
  · exact heq
  · exact absurd h (Nat.ne_of_gt (pow_strict_mono hp hgt))

theorem sigma_prime_pow {p : Nat} (hp : IsPrime p) (e : Nat) :
    sigma (p ^ e) = geomSum p e := by
  unfold sigma
  rw [← listSum_map_pow]
  have hp_pos : p > 0 := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  have hpe_pos : p ^ e > 0 := Nat.pow_pos hp_pos
  apply listSum_eq_of_nodup_iff (nodup_divs (p ^ e))
    (nodup_map_inj (fun _ _ h => pow_injective hp.1 h) (@List.nodup_range (e + 1)))
  intro d
  rw [mem_divs_iff hpe_pos, List.mem_map]
  constructor
  · rintro ⟨_, hd⟩
    rcases dvd_prime_pow hp hd with ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have hle : i ≤ e := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    exact ⟨Nat.pow_pos hp_pos, Nat.pow_dvd_pow p hle⟩

theorem pow_pair_factor (p n : Nat) : p ^ n + p ^ (n + 1) = p ^ n * (1 + p) := by
  rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]

theorem three_dvd_geomSum_two_odd (r : Nat) : 3 ∣ geomSum 2 (2 * r + 1) := by
  induction r with
  | zero => decide
  | succ k ih =>
    have hstep : geomSum 2 (2 * (k + 1) + 1) = geomSum 2 (2 * k + 1) + (2 ^ (2 * k + 2) + 2 ^ (2 * k + 3)) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this]
      simp [geomSum, Nat.add_assoc]
    rw [hstep]
    have h3 : 3 ∣ 2 ^ (2 * k + 2) + 2 ^ (2 * k + 3) := by
      rw [pow_pair_factor 2 (2 * k + 2)]
      exact dvd_mul_right_of_dvd (by decide : 3 ∣ 1 + 2)
    exact Nat.dvd_add ih h3

theorem four_dvd_geomSum_three_odd (r : Nat) : 4 ∣ geomSum 3 (2 * r + 1) := by
  induction r with
  | zero => decide
  | succ k ih =>
    have hstep : geomSum 3 (2 * (k + 1) + 1) = geomSum 3 (2 * k + 1) + (3 ^ (2 * k + 2) + 3 ^ (2 * k + 3)) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this]
      simp [geomSum, Nat.add_assoc]
    rw [hstep]
    have h4 : 4 ∣ 3 ^ (2 * k + 2) + 3 ^ (2 * k + 3) := by
      rw [pow_pair_factor 3 (2 * k + 2)]
      exact dvd_mul_right_of_dvd (by decide : 4 ∣ 1 + 3)
    exact Nat.dvd_add ih h4

theorem geomSum_odd_prime_mod_2 {p : Nat} (hodd : p % 2 = 1) (e : Nat) :
    geomSum p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [geomSum]
  | succ k ih =>
    have hpow : p ^ (k + 1) % 2 = 1 := by
      clear ih
      induction (k + 1) with
      | zero => simp
      | succ m ihm =>
        rw [Nat.pow_succ, Nat.mul_mod, ihm, hodd]
    simp only [geomSum]
    omega

theorem three_dvd_geomSum_mod3_eq2_odd {p : Nat} (hp : p % 3 = 2) (r : Nat) :
    3 ∣ geomSum p (2 * r + 1) := by
  induction r with
  | zero =>
    simp only [geomSum, Nat.zero_add, Nat.pow_one]
    omega
  | succ k ih =>
    have hstep : geomSum p (2 * (k + 1) + 1) = geomSum p (2 * k + 1) + (p ^ (2 * k + 2) + p ^ (2 * k + 3)) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this]
      simp [geomSum, Nat.add_assoc]
    rw [hstep]
    have hpair : 3 ∣ p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      rw [pow_pair_factor p (2 * k + 2)]
      exact dvd_mul_right_of_dvd (by omega : 3 ∣ 1 + p)
    exact Nat.dvd_add ih hpair

theorem four_dvd_geomSum_mod4_eq3_odd {p : Nat} (hp : p % 4 = 3) (r : Nat) :
    4 ∣ geomSum p (2 * r + 1) := by
  induction r with
  | zero =>
    simp only [geomSum, Nat.zero_add, Nat.pow_one]
    omega
  | succ k ih =>
    have hstep : geomSum p (2 * (k + 1) + 1) = geomSum p (2 * k + 1) + (p ^ (2 * k + 2) + p ^ (2 * k + 3)) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this]
      simp [geomSum, Nat.add_assoc]
    rw [hstep]
    have hpair : 4 ∣ p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      rw [pow_pair_factor p (2 * k + 2)]
      exact dvd_mul_right_of_dvd (by omega : 4 ∣ 1 + p)
    exact Nat.dvd_add ih hpair

theorem geomSum_mod4_of_mod4_eq1 {p : Nat} (hp : p % 4 = 1) (e : Nat) :
    geomSum p e % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp [geomSum]
  | succ k ih =>
    have hpow : p ^ (k + 1) % 4 = 1 := by
      clear ih
      induction (k + 1) with
      | zero => simp
      | succ m ihm =>
        rw [Nat.pow_succ, Nat.mul_mod, ihm, hp]
    simp only [geomSum]
    omega

/-! ## 5. Main Theorems for OEIS A394815 -/

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : d > 0 := by
    cases d with
    | zero => rcases hd with ⟨k, hk⟩; simp at hk
    | succ _ => exact Nat.succ_pos _
  omega

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  have hpos : d > 0 := by
    cases d with
    | zero => rcases hd with ⟨k, hk⟩; simp at hk
    | succ _ => exact Nat.succ_pos _
  rcases hd with ⟨k, hk⟩
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl rfl
  · omega
  · exact Or.inr rfl

theorem a394815_ge_6 {k : Nat} (hk : InA394815 k) : k ≥ 6 := by
  have hm : k - 1 ≥ 2 := hk.1.1
  by_cases h6 : k ≥ 6
  · exact h6
  · exfalso
    have hcases : k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h2 : 2 ∣ 4 := by decide
      rcases hk.2.1.2 2 h2 with h | h <;> omega
    · have hg : Nat.gcd 4 (sigma 4) = 1 := by decide
      have := hk.2.2
      omega
    · have h2 : 2 ∣ 4 := by decide
      rcases hk.1.2 2 h2 with h | h <;> omega

/-- Theorem 1: Every term of A394815 is divisible by 6. -/
theorem a394815_dvd_6 {k : Nat} (hk : InA394815 k) : 6 ∣ k := by
  have hk6 : k ≥ 6 := a394815_ge_6 hk
  have h2 : 2 ∣ k := by
    by_cases h : 2 ∣ k
    · exact h
    · exfalso
      have h2m : 2 ∣ k - 1 := by omega
      rcases hk.1.2 2 h2m with h1 | h1 <;> omega
  have h3 : 3 ∣ k := by
    by_cases h : 3 ∣ k
    · exact h
    · exfalso
      have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with hm1 | hm2
      · have h3m : 3 ∣ k - 1 := by omega
        rcases hk.1.2 3 h3m with h1 | h1 <;> omega
      · have h3p : 3 ∣ k + 1 := by omega
        rcases hk.2.1.2 3 h3p with h1 | h1 <;> omega
  omega

/-- Helper: if `p^e ‖ k` (with `p` prime, `k > 0`), then `sigma (p^e) ∣ sigma k`. -/
theorem sigma_prime_pow_dvd_sigma {p e k : Nat} (hp : IsPrime p) (hk_pos : k > 0)
    (hex : ExactPow p e k) : sigma (p ^ e) ∣ sigma k := by
  rcases exists_exact_pow p hp.1 k hk_pos with ⟨e', m, hkm, hnd⟩
  have hex' : ExactPow p e' k := by
    rw [hkm]
    exact exact_pow_of_decomp hp hnd
  have heq : e = e' := exact_pow_unique hex hex'
  subst heq
  have hp_pos : p > 0 := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  have hpe_pos : p ^ e > 0 := Nat.pow_pos hp_pos
  have hm_pos : m > 0 := by
    cases m with
    | zero => simp at hkm; omega
    | succ _ => exact Nat.succ_pos _
  have hcop : Nat.gcd (p ^ e) m = 1 :=
    coprime_pow_left (prime_coprime_of_not_dvd hp hnd) e
  rw [hkm, sigma_mul_coprime hpe_pos hm_pos hcop]
  exact Nat.dvd_mul_right (sigma (p ^ e)) (sigma m)

/-- Theorem 2: For every term k of A394815, the 2-adic valuation v_2(k) is positive and even. -/
theorem a394815_v2_pos_even {k e : Nat} (hk : InA394815 k) (hex : ExactPow 2 e k) :
    e ≥ 2 ∧ e % 2 = 0 := by
  have hk6 : k ≥ 6 := a394815_ge_6 hk
  have h6 : 6 ∣ k := a394815_dvd_6 hk
  have h2k : 2 ∣ k := Nat.dvd_trans (by decide : 2 ∣ 6) h6
  have h3k : 3 ∣ k := Nat.dvd_trans (by decide : 3 ∣ 6) h6
  have he_pos : e ≥ 1 := by
    cases e with
    | zero => exact absurd (by simpa using h2k) hex.2
    | succ _ => exact Nat.succ_pos _
  have he_even : e % 2 = 0 := by
    by_cases hev : e % 2 = 0
    · exact hev
    · exfalso
      have hr : e = 2 * (e / 2) + 1 := by omega
      have h3_sig_pe : 3 ∣ sigma (2 ^ e) := by
        rw [sigma_prime_pow isPrime_two, hr]
        exact three_dvd_geomSum_two_odd (e / 2)
      have h3_sig : 3 ∣ sigma k :=
        Nat.dvd_trans h3_sig_pe (sigma_prime_pow_dvd_sigma isPrime_two (by omega) hex)
      have h3_gcd : 3 ∣ Nat.gcd k (sigma k) := Nat.dvd_gcd h3k h3_sig
      rw [hk.2.2] at h3_gcd
      have := Nat.le_of_dvd (by omega) h3_gcd
      omega
  exact ⟨by omega, he_even⟩

/-- Corollary 2b: Every term of A394815 is divisible by 4. -/
theorem a394815_dvd_4 {k : Nat} (hk : InA394815 k) : 4 ∣ k := by
  have hk6 : k ≥ 6 := a394815_ge_6 hk
  rcases exists_exact_pow 2 (by omega) k (by omega) with ⟨e, m, hkm, hnd⟩
  have hex : ExactPow 2 e k := by
    rw [hkm]; exact exact_pow_of_decomp isPrime_two hnd
  have he2 : e ≥ 2 := (a394815_v2_pos_even hk hex).1
  have h4 : 2 ^ 2 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he2
  exact Nat.dvd_trans h4 hex.1

/-- Theorem 3: For every term k of A394815, the 3-adic valuation v_3(k) is positive and even. -/
theorem a394815_v3_pos_even {k e : Nat} (hk : InA394815 k) (hex : ExactPow 3 e k) :
    e ≥ 2 ∧ e % 2 = 0 := by
  have hk6 : k ≥ 6 := a394815_ge_6 hk
  have h6 : 6 ∣ k := a394815_dvd_6 hk
  have h3k : 3 ∣ k := Nat.dvd_trans (by decide : 3 ∣ 6) h6
  have h4k : 4 ∣ k := a394815_dvd_4 hk
  have he_pos : e ≥ 1 := by
    cases e with
    | zero => exact absurd (by simpa using h3k) hex.2
    | succ _ => exact Nat.succ_pos _
  have he_even : e % 2 = 0 := by
    by_cases hev : e % 2 = 0
    · exact hev
    · exfalso
      have hr : e = 2 * (e / 2) + 1 := by omega
      have h4_sig_pe : 4 ∣ sigma (3 ^ e) := by
        rw [sigma_prime_pow isPrime_three, hr]
        exact four_dvd_geomSum_three_odd (e / 2)
      have h4_sig : 4 ∣ sigma k :=
        Nat.dvd_trans h4_sig_pe (sigma_prime_pow_dvd_sigma isPrime_three (by omega) hex)
      have h4_gcd : 4 ∣ Nat.gcd k (sigma k) := Nat.dvd_gcd h4k h4_sig
      rw [hk.2.2] at h4_gcd
      have := Nat.le_of_dvd (by omega) h4_gcd
      omega
  exact ⟨by omega, he_even⟩

/-- Corollary 3b: Every term of A394815 is divisible by 9. -/
theorem a394815_dvd_9 {k : Nat} (hk : InA394815 k) : 9 ∣ k := by
  have hk6 : k ≥ 6 := a394815_ge_6 hk
  rcases exists_exact_pow 3 (by omega) k (by omega) with ⟨e, m, hkm, hnd⟩
  have hex : ExactPow 3 e k := by
    rw [hkm]; exact exact_pow_of_decomp isPrime_three hnd
  have he2 : e ≥ 2 := (a394815_v3_pos_even hk hex).1
  have h9 : 3 ^ 2 ∣ 3 ^ e := Nat.pow_dvd_pow 3 he2
  exact Nat.dvd_trans h9 hex.1

/-- Theorem 4 (OEIS A394815 Open Conjecture): Every term of A394815 is divisible by 36. -/
theorem a394815_dvd_36 {k : Nat} (hk : InA394815 k) : 36 ∣ k := by
  have h4 : 4 ∣ k := a394815_dvd_4 hk
  have h9 : 9 ∣ k := a394815_dvd_9 hk
  exact mul_dvd_of_coprime (by decide : Nat.gcd 4 9 = 1) h4 h9

/-- Theorem 5 (Structural Congruence): Any prime p dividing k ∈ A394815 to an odd exponent e
    must satisfy p ≡ 1 (mod 12) and e ≡ 1 (mod 4). -/
theorem a394815_odd_exp_prime_congruence {k p e : Nat}
    (hk : InA394815 k) (hp : IsPrime p) (hex : ExactPow p e k) (hodd : e % 2 = 1) :
    p % 12 = 1 ∧ e % 4 = 1 := by
  have hk6 : k ≥ 6 := a394815_ge_6 hk
  have h4k : 4 ∣ k := a394815_dvd_4 hk
  have h3k : 3 ∣ k := Nat.dvd_trans (by decide : 3 ∣ 6) (a394815_dvd_6 hk)
  have hp_ne_2 : p ≠ 2 := by
    intro h2; subst h2
    have := (a394815_v2_pos_even hk hex).2
    omega
  have hp_ne_3 : p ≠ 3 := by
    intro h3; subst h3
    have := (a394815_v3_pos_even hk hex).2
    omega
  have hp_ge_5 : p ≥ 5 := by
    have hp2 := hp.1
    by_cases h5 : p ≥ 5
    · exact h5
    · exfalso
      have : p = 4 := by omega
      subst this
      rcases hp.2 2 (by decide) with h | h <;> omega
  have hp_odd : p % 2 = 1 := by
    by_cases h : p % 2 = 1
    · exact h
    · exfalso
      have h2p : 2 ∣ p := by omega
      rcases hp.2 2 h2p with h1 | h1 <;> omega
  have hp_mod3_ne0 : p % 3 ≠ 0 := by
    intro h0
    have h3p : 3 ∣ p := by omega
    rcases hp.2 3 h3p with h1 | h1 <;> omega
  have hp_mod3_eq1 : p % 3 = 1 := by
    by_cases h : p % 3 = 1
    · exact h
    · exfalso
      have hm2 : p % 3 = 2 := by omega
      have hr : e = 2 * (e / 2) + 1 := by omega
      have h3_sig_pe : 3 ∣ sigma (p ^ e) := by
        rw [sigma_prime_pow hp, hr]
        exact three_dvd_geomSum_mod3_eq2_odd hm2 (e / 2)
      have h3_sig : 3 ∣ sigma k :=
        Nat.dvd_trans h3_sig_pe (sigma_prime_pow_dvd_sigma hp (by omega) hex)
      have h3_gcd : 3 ∣ Nat.gcd k (sigma k) := Nat.dvd_gcd h3k h3_sig
      rw [hk.2.2] at h3_gcd
      have := Nat.le_of_dvd (by omega) h3_gcd
      omega
  have hp_mod4_eq1 : p % 4 = 1 := by
    by_cases h : p % 4 = 1
    · exact h
    · exfalso
      have hm3 : p % 4 = 3 := by omega
      have hr : e = 2 * (e / 2) + 1 := by omega
      have h4_sig_pe : 4 ∣ sigma (p ^ e) := by
        rw [sigma_prime_pow hp, hr]
        exact four_dvd_geomSum_mod4_eq3_odd hm3 (e / 2)
      have h4_sig : 4 ∣ sigma k :=
        Nat.dvd_trans h4_sig_pe (sigma_prime_pow_dvd_sigma hp (by omega) hex)
      have h4_gcd : 4 ∣ Nat.gcd k (sigma k) := Nat.dvd_gcd h4k h4_sig
      rw [hk.2.2] at h4_gcd
      have := Nat.le_of_dvd (by omega) h4_gcd
      omega
  have he_mod4_eq1 : e % 4 = 1 := by
    by_cases h : e % 4 = 1
    · exact h
    · exfalso
      have h4_sig_pe : 4 ∣ sigma (p ^ e) := by
        rw [sigma_prime_pow hp]
        have hmod := geomSum_mod4_of_mod4_eq1 hp_mod4_eq1 e
        omega
      have h4_sig : 4 ∣ sigma k :=
        Nat.dvd_trans h4_sig_pe (sigma_prime_pow_dvd_sigma hp (by omega) hex)
      have h4_gcd : 4 ∣ Nat.gcd k (sigma k) := Nat.dvd_gcd h4k h4_sig
      rw [hk.2.2] at h4_gcd
      have := Nat.le_of_dvd (by omega) h4_gcd
      omega
  exact ⟨by omega, he_mod4_eq1⟩

/-- Theorem 6 (Uniqueness of the Odd-Exponent Prime Factor):
    No term of A394815 can have two distinct primes dividing it to odd exponents. -/
theorem a394815_at_most_one_odd_exp_prime {k p1 e1 p2 e2 : Nat}
    (hk : InA394815 k) (hp1 : IsPrime p1) (hp2 : IsPrime p2)
    (hex1 : ExactPow p1 e1 k) (hex2 : ExactPow p2 e2 k)
    (hodd1 : e1 % 2 = 1) (hodd2 : e2 % 2 = 1) :
    p1 = p2 := by
  by_cases heq : p1 = p2
  · exact heq
  · exfalso
    have hk6 : k ≥ 6 := a394815_ge_6 hk
    have h4k : 4 ∣ k := a394815_dvd_4 hk
    have hcong1 := a394815_odd_exp_prime_congruence hk hp1 hex1 hodd1
    have hcong2 := a394815_odd_exp_prime_congruence hk hp2 hex2 hodd2
    have hcop_pq : Nat.gcd p1 p2 = 1 := prime_coprime_prime hp1 hp2 heq
    have hcop_pow : Nat.gcd (p1 ^ e1) (p2 ^ e2) = 1 :=
      coprime_pow_left (coprime_pow_right hcop_pq e2) e1
    have hprod_dvd : p1 ^ e1 * p2 ^ e2 ∣ k := mul_dvd_of_coprime hcop_pow hex1.1 hex2.1
    rcases hprod_dvd with ⟨m, hkm⟩
    have hm_not_p1 : ¬ p1 ∣ m := by
      intro h
      rcases h with ⟨t, rfl⟩
      apply hex1.2
      refine ⟨p2 ^ e2 * t, ?_⟩
      rw [hkm, Nat.pow_succ]
      calc p1 ^ e1 * p2 ^ e2 * (p1 * t)
          = p1 ^ e1 * (p2 ^ e2 * (p1 * t)) := by rw [Nat.mul_assoc]
        _ = p1 ^ e1 * (p1 * (p2 ^ e2 * t)) := by rw [Nat.mul_left_comm (p2 ^ e2) p1 t]
        _ = (p1 ^ e1 * p1) * (p2 ^ e2 * t) := by rw [← Nat.mul_assoc]
    have hm_not_p2 : ¬ p2 ∣ m := by
      intro h
      rcases h with ⟨t, rfl⟩
      apply hex2.2
      refine ⟨p1 ^ e1 * t, ?_⟩
      rw [hkm, Nat.pow_succ]
      calc p1 ^ e1 * p2 ^ e2 * (p2 * t)
          = p1 ^ e1 * ((p2 ^ e2 * p2) * t) := by rw [Nat.mul_assoc, Nat.mul_assoc]
        _ = (p2 ^ e2 * p2) * (p1 ^ e1 * t) := by rw [Nat.mul_left_comm]
    have hcop_prod_m : Nat.gcd (p1 ^ e1 * p2 ^ e2) m = 1 :=
      coprime_mul_left
        (coprime_pow_left (prime_coprime_of_not_dvd hp1 hm_not_p1) e1)
        (coprime_pow_left (prime_coprime_of_not_dvd hp2 hm_not_p2) e2)
    have hpe1_pos : p1 ^ e1 > 0 := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp1.1)
    have hpe2_pos : p2 ^ e2 > 0 := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp2.1)
    have hm_pos : m > 0 := by
      cases m with
      | zero => simp at hkm; omega
      | succ _ => exact Nat.succ_pos _
    have hsig_k : sigma k = sigma (p1 ^ e1) * sigma (p2 ^ e2) * sigma m := by
      rw [hkm, sigma_mul_coprime (Nat.mul_pos hpe1_pos hpe2_pos) hm_pos hcop_prod_m,
          sigma_mul_coprime hpe1_pos hpe2_pos hcop_pow]
    have h2_sig1 : 2 ∣ sigma (p1 ^ e1) := by
      rw [sigma_prime_pow hp1]
      have := geomSum_odd_prime_mod_2 (by omega : p1 % 2 = 1) e1
      omega
    have h2_sig2 : 2 ∣ sigma (p2 ^ e2) := by
      rw [sigma_prime_pow hp2]
      have := geomSum_odd_prime_mod_2 (by omega : p2 % 2 = 1) e2
      omega
    have h4_sig : 4 ∣ sigma k := by
      rw [hsig_k]
      have h4p : 2 * 2 ∣ sigma (p1 ^ e1) * sigma (p2 ^ e2) := Nat.mul_dvd_mul h2_sig1 h2_sig2
      exact dvd_mul_left_of_dvd h4p
    have h4_gcd : 4 ∣ Nat.gcd k (sigma k) := Nat.dvd_gcd h4k h4_sig
    rw [hk.2.2] at h4_gcd
    have := Nat.le_of_dvd (by omega) h4_gcd
    omega

theorem exists_prime_dvd_of_ge_2 : ∀ n : Nat, n ≥ 2 → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hcomp : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hn, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exfalso; exact hno ⟨d, hd, h1, h2⟩
      rcases hcomp with ⟨d, hd, hd1, hdn⟩
      have hd_pos : d > 0 := by
        cases d with
        | zero => rcases hd with ⟨q, hq⟩; simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < n := by omega
      have hd_ge2 : d ≥ 2 := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

theorem is_square_of_all_prime_exp_even :
    ∀ n : Nat, n > 0 →
      (∀ p e, IsPrime p → ExactPow p e n → e % 2 = 0) →
      ∃ s : Nat, n = s * s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hall
    by_cases hn1 : n = 1
    · exact ⟨1, by omega⟩
    · have hn2 : n ≥ 2 := by omega
      rcases exists_prime_dvd_of_ge_2 n hn2 with ⟨p, hp, hpn⟩
      rcases exists_exact_pow p hp.1 n hn with ⟨e, m, hnm, hnd⟩
      have hex : ExactPow p e n := by
        rw [hnm]; exact exact_pow_of_decomp hp hnd
      have he_even : e % 2 = 0 := hall p e hp hex
      have he_pos : e ≥ 1 := by
        cases e with
        | zero => exact absurd (by simpa using hpn) hex.2
        | succ _ => exact Nat.succ_pos _
      have hm_pos : m > 0 := by
        cases m with
        | zero => simp at hnm; omega
        | succ _ => exact Nat.succ_pos _
      have hm_lt : m < n := by
        have hp2 : p ^ e ≥ 2 := by
          have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1) he_pos
          rw [Nat.pow_one] at h1
          exact Nat.le_trans hp.1 h1
        have : 2 * m ≤ p ^ e * m := Nat.mul_le_mul_right m hp2
        omega
      have hall_m : ∀ q f, IsPrime q → ExactPow q f m → f % 2 = 0 := by
        intro q f hq hexq
        by_cases hqp : q = p
        · subst q
          cases f with
          | zero => rfl
          | succ f' =>
            exfalso
            have hpm : p ∣ m := Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p (Nat.succ_pos f')) hexq.1
            exact hnd hpm
        · have hcop_q : Nat.gcd (q ^ (f + 1)) (p ^ e) = 1 :=
            coprime_pow_left (coprime_pow_right (prime_coprime_prime hq hp hqp) e) (f + 1)
          have hexq_n : ExactPow q f n := by
            refine ⟨?_, ?_⟩
            · rw [hnm]; exact dvd_mul_right_of_dvd hexq.1
            · intro hbad
              rw [hnm] at hbad
              exact hexq.2 (dvd_of_gcd_eq_one_mul_left hcop_q hbad)
          exact hall q f hq hexq_n
      rcases ih m hm_lt hm_pos hall_m with ⟨s, rfl⟩
      refine ⟨p ^ (e / 2) * s, ?_⟩
      have he_eq : p ^ e = p ^ (e / 2) * p ^ (e / 2) := by
        rw [← Nat.pow_add]
        have : e / 2 + e / 2 = e := by omega
        rw [this]
      rw [hnm, he_eq]
      calc p ^ (e / 2) * p ^ (e / 2) * (s * s)
          = p ^ (e / 2) * (p ^ (e / 2) * (s * s)) := by rw [Nat.mul_assoc]
        _ = p ^ (e / 2) * (s * (p ^ (e / 2) * s)) := by rw [Nat.mul_left_comm (p ^ (e / 2)) s s]
        _ = (p ^ (e / 2) * s) * (p ^ (e / 2) * s) := by rw [← Nat.mul_assoc]

/-- Theorem 7 (Complete Canonical Factorization of OEIS A394815):
    Every term `k ∈ A394815` has the canonical form `k = p * s^2` where `p` is a prime
    with `p ≡ 1 (mod 12)` and `6 ∣ s` (hence `36 ∣ s^2 ∣ k`). -/
theorem a394815_canonical_factorization {k : Nat} (hk : InA394815 k) :
    ∃ p s : Nat, IsPrime p ∧ p % 12 = 1 ∧ 6 ∣ s ∧ k = p * (s * s) := by
  have hk6 : k ≥ 6 := a394815_ge_6 hk
  have hnot_sq : ¬ ∃ t : Nat, k = t * t := by
    rintro ⟨t, ht⟩
    have ht3 : t ≥ 3 := by
      by_cases h3 : t ≥ 3
      · exact h3
      · exfalso
        have : t ≤ 2 := by omega
        have : t * t ≤ 4 := Nat.mul_le_mul this this
        omega
    have hfac : k - 1 = (t - 1) * (t + 1) := by
      rw [ht]
      have : (t - 1) * (t + 1) + 1 = t * t := by
        have h1 : (t - 1) * (t + 1) = (t - 1) * t + (t - 1) := by rw [Nat.mul_add, Nat.mul_one]
        have h2 : (t - 1) * t + t = t * t := by
          have : (t - 1) + 1 = t := by omega
          calc (t - 1) * t + t = (t - 1) * t + 1 * t := by rw [Nat.one_mul]
            _ = ((t - 1) + 1) * t := by rw [← Nat.add_mul]
            _ = t * t := by rw [this]
        omega
      omega
    have hdvd : (t - 1) ∣ (k - 1) := ⟨t + 1, hfac⟩
    rcases hk.1.2 (t - 1) hdvd with h1 | h2
    · omega
    · have : t - 1 < (t - 1) * (t + 1) := by
        have : (t - 1) * 1 < (t - 1) * (t + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        simpa using this
      omega
  have hex_odd : ∃ p e, IsPrime p ∧ ExactPow p e k ∧ e % 2 = 1 := by
    apply Classical.byContradiction
    intro hno
    apply hnot_sq
    apply is_square_of_all_prime_exp_even k (by omega)
    intro p e hp hex
    by_cases hev : e % 2 = 0
    · exact hev
    · exfalso; exact hno ⟨p, e, hp, hex, by omega⟩
  rcases hex_odd with ⟨p, e, hp, hex, hodd⟩
  have hcong := a394815_odd_exp_prime_congruence hk hp hex hodd
  have he_pos : e ≥ 1 := by omega
  have hpk : p ∣ k := Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p he_pos) hex.1
  rcases hpk with ⟨q, hkq⟩
  have hq_pos : q > 0 := by
    cases q with
    | zero => simp at hkq; omega
    | succ _ => exact Nat.succ_pos _
  have hall_q : ∀ r f, IsPrime r → ExactPow r f q → f % 2 = 0 := by
    intro r f hr hexr
    by_cases hrp : r = p
    · subst r
      have hex_k : ExactPow p (f + 1) k := by
        rw [hkq]
        refine ⟨?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.mul_dvd_mul_left p hexr.1
        · intro hbad
          apply hexr.2
          have : p ^ (f + 2) = p * p ^ (f + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [this] at hbad
          exact Nat.dvd_of_mul_dvd_mul_left (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1) hbad
      have hfe : f + 1 = e := exact_pow_unique hex_k hex
      omega
    · have hcop_rp : Nat.gcd (r ^ (f + 1)) p = 1 :=
        coprime_pow_left (prime_coprime_prime hr hp hrp) (f + 1)
      have hex_k : ExactPow r f k := by
        rw [hkq]
        refine ⟨dvd_mul_right_of_dvd hexr.1, ?_⟩
        intro hbad
        exact hexr.2 (dvd_of_gcd_eq_one_mul_left hcop_rp hbad)
      by_cases hfev : f % 2 = 0
      · exact hfev
      · exfalso
        have heq := a394815_at_most_one_odd_exp_prime hk hr hp hex_k hex (by omega) hodd
        exact hrp heq
  rcases is_square_of_all_prime_exp_even q hq_pos hall_q with ⟨s, hqs⟩
  have hks : k = p * (s * s) := by rw [hkq, hqs]
  have h2s : 2 ∣ s := by
    have h2k : 2 ∣ p * (s * s) := hks ▸ Nat.dvd_trans (by decide : 2 ∣ 6) (a394815_dvd_6 hk)
    have h2np : ¬ 2 ∣ p := by omega
    have h2ss : 2 ∣ s * s := (prime_dvd_mul isPrime_two h2k).resolve_left h2np
    rcases prime_dvd_mul isPrime_two h2ss with h | h <;> exact h
  have h3s : 3 ∣ s := by
    have h3k : 3 ∣ p * (s * s) := hks ▸ Nat.dvd_trans (by decide : 3 ∣ 6) (a394815_dvd_6 hk)
    have h3np : ¬ 3 ∣ p := by omega
    have h3ss : 3 ∣ s * s := (prime_dvd_mul isPrime_three h3k).resolve_left h3np
    rcases prime_dvd_mul isPrime_three h3ss with h | h <;> exact h
  have h6s : 6 ∣ s := mul_dvd_of_coprime (by decide : Nat.gcd 2 3 = 1) h2s h3s
  exact ⟨p, s, hp, hcong.1, h6s, hks⟩

/-! ## 6. Concrete Kernel-Verified Witness (k = 5652 = 36 × 157) -/

/-- Sound trial-division primality checker up to √n. -/
def noDivFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel'

theorem noDivFrom_sound {n d fuel : Nat} (h : noDivFrom n d fuel = true)
    (hcov : ∀ x, d ≤ x → x * x ≤ n → x < d + fuel) :
    ∀ x, d ≤ x → x * x ≤ n → ¬ (x ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro x hdx hxsq
    have := hcov x hdx hxsq
    omega
  | succ fuel' ih =>
    intro x hdx hxsq
    simp only [noDivFrom] at h
    by_cases hgt : d * d > n
    · have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · simp only [if_neg hgt] at h
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at h
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hxd : x = d
        · subst hxd
          intro hdvd
          have : n % x = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hmod (beq_iff_eq.mpr this)
        · apply ih h (fun y hdy hysq => by
            have := hcov y (by omega) hysq; omega) x (by omega) hxsq

theorem isPrime_of_noDiv {n fuel : Nat} (hn : n ≥ 2)
    (hfuel : ∀ x, 2 ≤ x → x * x ≤ n → x < 2 + fuel)
    (hcheck : noDivFrom n 2 fuel = true) : IsPrime n := by
  refine ⟨hn, fun d hd => ?_⟩
  have hnodiv := noDivFrom_sound hcheck hfuel
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hn' : d = n
    · exact Or.inr hn'
    · exfalso
      rcases hd with ⟨q, hq⟩
      have hd_pos : d > 0 := by
        cases d with
        | zero => simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      have hq_pos : q > 0 := by
        cases q with
        | zero => simp at hq; omega
        | succ _ => exact Nat.succ_pos _
      have hd2 : d ≥ 2 := by omega
      have hq2 : q ≥ 2 := by
        by_cases hq1 : q = 1
        · subst hq1; simp at hq; exact absurd hq.symm hn'
        · omega
      by_cases hdq : d ≤ q
      · have hdsq : d * d ≤ n := by
          have : d * d ≤ d * q := Nat.mul_le_mul_left d hdq
          omega
        exact hnodiv d hd2 hdsq ⟨q, hq⟩
      · have hqd : q ≤ d := by omega
        have hqsq : q * q ≤ n := by
          have : q * q ≤ q * d := Nat.mul_le_mul_left q hqd
          rw [Nat.mul_comm] at hq
          omega
        exact hnodiv q hq2 hqsq ⟨d, by rw [Nat.mul_comm]; exact hq⟩

theorem isPrime_157 : IsPrime 157 :=
  isPrime_of_noDiv (n := 157) (fuel := 15) (by omega)
    (fun x _ hsq => by
      by_cases h : x < 17
      · exact h
      · have : 17 * 17 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
        omega)
    (by decide)

theorem isPrime_5651 : IsPrime 5651 :=
  isPrime_of_noDiv (n := 5651) (fuel := 80) (by omega)
    (fun x _ hsq => by
      by_cases h : x < 82
      · exact h
      · have : 82 * 82 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
        omega)
    (by decide)

theorem isPrime_5653 : IsPrime 5653 :=
  isPrime_of_noDiv (n := 5653) (fuel := 80) (by omega)
    (fun x _ hsq => by
      by_cases h : x < 82
      · exact h
      · have : 82 * 82 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
        omega)
    (by decide)

/-- Kernel-verified first term of OEIS A394815: `5652 = 2^2 * 3^2 * 157 ∈ A394815`. -/
theorem witness_5652 : InA394815 5652 ∧ sigma 5652 = 14378 ∧ 36 ∣ 5652 := by
  have hsig : sigma 5652 = 14378 := by
    have hsplit : (5652 : Nat) = (2 ^ 2 * 3 ^ 2) * 157 ^ 1 := by decide
    rw [hsplit,
        sigma_mul_coprime (by decide) (by decide) (by decide),
        sigma_mul_coprime (by decide) (by decide) (by decide),
        sigma_prime_pow isPrime_two 2,
        sigma_prime_pow isPrime_three 2,
        sigma_prime_pow isPrime_157 1]
    decide
  refine ⟨⟨isPrime_5651, isPrime_5653, ?_⟩, hsig, by decide⟩
  rw [hsig]
  decide

end OEIS_A394815

#print axioms OEIS_A394815.a394815_dvd_6
#print axioms OEIS_A394815.a394815_v2_pos_even
#print axioms OEIS_A394815.a394815_v3_pos_even
#print axioms OEIS_A394815.a394815_dvd_36
#print axioms OEIS_A394815.a394815_odd_exp_prime_congruence
#print axioms OEIS_A394815.a394815_at_most_one_odd_exp_prime
#print axioms OEIS_A394815.a394815_canonical_factorization
#print axioms OEIS_A394815.witness_5652
