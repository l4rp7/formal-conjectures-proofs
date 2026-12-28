/-
  Proof of John Tyler Rascoe's Conjecture on OEIS A088827 and OEIS A191432
  ========================================================================
  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Lean Version: Lean 4 v4.33.1 (Pure Lean 4 Core, zero external imports)

  Statement (OEIS A088827 & A191432, John Tyler Rascoe, Jul 12 2022):
    Let A088827 be the strictly increasing 1-indexed sequence of positive even
    integers that are even squares or twice squares (equivalently, positive even
    integers with odd divisor sum / odd abundance, i.e., numbers of the form
    (2*r + 1)^2 * 2^(c + 1) for r, c >= 0).
    Let A191432 be the 0-indexed dispersion table D(r, c) of the sequence
      s(n) = floor(n * sqrt(2) + 1 / sqrt(2)) = floor(sqrt(2 * n * (n + 1)))
    (OEIS A001953), whose 0-th column D(r, 0) is the strictly increasing
    enumeration of N_{>= 1} \ {s(k) : k >= 1} (OEIS A001954), and whose rows
    satisfy D(r, c + 1) = s(D(r, c)).

    Then for every n >= 1, if (r, c) is the unique 0-indexed row and column of n
    in A191432 (i.e., D(r, c) = n), then:
      A088827(n) = (2*r + 1)^2 * 2^(c + 1).
-/

namespace OeisA088827A191432

/-! ### Part 1: Irrationality of sqrt(2) and Nat.sqrt helpers -/

theorem lt_succ_sqrt' (x : Nat) : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := by
  simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt x

/-- No positive integer `u` satisfies `2 * u^2 = v^2`. -/
theorem two_mul_sq_ne_sq : ∀ u v : Nat, u ≥ 1 → 2 * (u * u) ≠ v * v := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro v hu h
    have hv_even : v % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · exact hv0
      · exfalso
        have hv_eq : v = 2 * (v / 2) + 1 := by omega
        rw [hv_eq] at h
        have hexp : (2 * (v / 2) + 1) * (2 * (v / 2) + 1) =
            2 * (2 * ((v / 2) * (v / 2)) + 2 * (v / 2)) + 1 := by grind
        omega
    let v' := v / 2
    have hv_eq : v = 2 * v' := by omega
    rw [hv_eq] at h
    have h2 : u * u = 2 * (v' * v') := by grind
    have hu_even : u % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
      · exact hu0
      · exfalso
        have hu_eq : u = 2 * (u / 2) + 1 := by omega
        rw [hu_eq] at h2
        have hexp : (2 * (u / 2) + 1) * (2 * (u / 2) + 1) =
            2 * (2 * ((u / 2) * (u / 2)) + 2 * (u / 2)) + 1 := by grind
        omega
    let u' := u / 2
    have hu_eq : u = 2 * u' := by omega
    have hu'_lt : u' < u := by omega
    have hu'_ge : u' ≥ 1 := by omega
    have h3 : 2 * (u' * u') = v' * v' := by
      rw [hu_eq] at h2
      grind
    exact ih u' hu'_lt v' hu'_ge h3

theorem sqrt_eq_of_bounds {x k : Nat} (h1 : k * k ≤ x) (h2 : x < (k + 1) * (k + 1)) :
    Nat.sqrt x = k := by
  have hle := Nat.sqrt_le x
  have hlt := lt_succ_sqrt' x
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
  · have hle' : Nat.sqrt x + 1 ≤ k := hlt'
    have := Nat.mul_le_mul hle' hle'
    omega
  · have hle' : k + 1 ≤ Nat.sqrt x := hgt'
    have := Nat.mul_le_mul hle' hle'
    omega

theorem sqrt_sq_eq (k : Nat) : Nat.sqrt (k * k) = k :=
  sqrt_eq_of_bounds (Nat.le_refl _) (by grind)

theorem sqrt_step_eq {x : Nat} :
    (∃ k : Nat, k ≥ 1 ∧ x + 1 = k * k) → Nat.sqrt (x + 1) = Nat.sqrt x + 1 := by
  rintro ⟨k, hk, hx1⟩
  have h1 : Nat.sqrt (x + 1) = k := by rw [hx1]; exact sqrt_sq_eq k
  have h2 : Nat.sqrt x = k - 1 := by
    apply sqrt_eq_of_bounds
    · have hk1 : k = (k - 1) + 1 := by omega
      have hsq : k * k = (k - 1) * (k - 1) + 2 * (k - 1) + 1 := by grind
      omega
    · have hk1 : (k - 1) + 1 = k := by omega
      rw [hk1]
      omega
  omega

theorem sqrt_step_same {x : Nat} (hno : ¬ ∃ k : Nat, k ≥ 1 ∧ x + 1 = k * k) :
    Nat.sqrt (x + 1) = Nat.sqrt x := by
  apply sqrt_eq_of_bounds
  · have := Nat.sqrt_le x; omega
  · have hlt := lt_succ_sqrt' x
    have hne : x + 1 ≠ (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := by
      intro heq
      exact hno ⟨Nat.sqrt x + 1, by omega, heq⟩
    omega

/-! ### Part 2: Characterization of OEIS A088827 -/

/-- `isA088827 m` holds iff `m` is a positive even square or twice a positive square. -/
def isA088827 (m : Nat) : Prop :=
  (∃ u : Nat, u ≥ 1 ∧ m = 4 * (u * u)) ∨ (∃ v : Nat, v ≥ 1 ∧ m = 2 * (v * v))

/-- Equivalence with "positive even square or twice a positive square". -/
theorem isA088827_iff_even_sq_or_twice_sq (m : Nat) :
    isA088827 m ↔
      (m > 0 ∧ m % 2 = 0 ∧ ∃ k : Nat, m = k * k) ∨
      (m > 0 ∧ ∃ k : Nat, m = 2 * (k * k)) := by
  unfold isA088827
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · left
      have hpos : 4 * (u * u) > 0 := by
        have : u * u ≥ 1 * 1 := Nat.mul_le_mul hu hu; omega
      exact ⟨hpos, by omega, 2 * u, by grind⟩
    · right
      have hpos : 2 * (v * v) > 0 := by
        have : v * v ≥ 1 * 1 := Nat.mul_le_mul hv hv; omega
      exact ⟨hpos, v, rfl⟩
  · rintro (⟨hm, hev, k, rfl⟩ | ⟨hm, k, rfl⟩)
    · left
      have hk_even : k % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · exact h0
        · exfalso
          have hk_eq : k = 2 * (k / 2) + 1 := by omega
          rw [hk_eq] at hev
          have hexp : (2 * (k / 2) + 1) * (2 * (k / 2) + 1) =
              2 * (2 * ((k / 2) * (k / 2)) + 2 * (k / 2)) + 1 := by grind
          omega
      refine ⟨k / 2, ?_, ?_⟩
      · apply Classical.byContradiction
        intro h0
        have hk0 : k = 0 := by omega
        subst hk0; simp at hm
      · have hk_eq : k = 2 * (k / 2) := by omega
        grind
    · right
      refine ⟨k, ?_, rfl⟩
      apply Classical.byContradiction
      intro h0
      have hk0 : k = 0 := by omega
      subst hk0; simp at hm

/-- Decidable Boolean predicate for `isA088827`. -/
def isA088827Bool (m : Nat) : Bool :=
  (m > 0) &&
    ((m % 4 == 0 && (Nat.sqrt (m / 4)) * (Nat.sqrt (m / 4)) == m / 4) ||
     (m % 2 == 0 && (Nat.sqrt (m / 2)) * (Nat.sqrt (m / 2)) == m / 2))

theorem isA088827Bool_iff (m : Nat) : isA088827Bool m = true ↔ isA088827 m := by
  unfold isA088827Bool isA088827
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hm, ⟨hmod4, hsq4⟩ | ⟨hmod2, hsq2⟩⟩
    · left
      refine ⟨Nat.sqrt (m / 4), ?_, ?_⟩
      · apply Classical.byContradiction
        intro h0
        have hs0 : Nat.sqrt (m / 4) = 0 := by omega
        rw [hs0] at hsq4
        omega
      · omega
    · right
      refine ⟨Nat.sqrt (m / 2), ?_, ?_⟩
      · apply Classical.byContradiction
        intro h0
        have hs0 : Nat.sqrt (m / 2) = 0 := by omega
        rw [hs0] at hsq2
        omega
      · omega
  · intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases h with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · have hpos : 4 * (u * u) > 0 := by
        have : u * u ≥ 1 * 1 := Nat.mul_le_mul hu hu; omega
      refine ⟨hpos, Or.inl ⟨by omega, ?_⟩⟩
      have hdiv : 4 * (u * u) / 4 = u * u := by omega
      rw [hdiv, sqrt_sq_eq]
    · have hpos : 2 * (v * v) > 0 := by
        have : v * v ≥ 1 * 1 := Nat.mul_le_mul hv hv; omega
      refine ⟨hpos, Or.inr ⟨by omega, ?_⟩⟩
      have hdiv : 2 * (v * v) / 2 = v * v := by omega
      rw [hdiv, sqrt_sq_eq]

/-- Every positive integer `n` is `(2*r + 1) * 2^e` for some `e, r : Nat`. -/
theorem exists_pow2_mul_odd : ∀ n : Nat, n ≥ 1 → ∃ e r : Nat, n = (2 * r + 1) * 2 ^ e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hhalf_ge : n / 2 ≥ 1 := by omega
      have hhalf_lt : n / 2 < n := by omega
      rcases ih (n / 2) hhalf_lt hhalf_ge with ⟨e, r, heq⟩
      refine ⟨e + 1, r, ?_⟩
      rw [Nat.pow_succ]
      have hn_eq : n = 2 * (n / 2) := by omega
      rw [hn_eq, heq]
      grind
    · refine ⟨0, n / 2, ?_⟩
      simp
      omega

theorem odd_mul_pow2_unique {a b c d : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : a * 2 ^ c = b * 2 ^ d) : a = b ∧ c = d := by
  induction c generalizing d with
  | zero =>
    cases d with
    | zero => simp at h; exact ⟨h, rfl⟩
    | succ d' =>
      exfalso
      rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ] at h
      have : a % 2 = 0 := by grind
      omega
  | succ c' ih =>
    cases d with
    | zero =>
      exfalso
      rw [Nat.pow_zero, Nat.mul_one, Nat.pow_succ] at h
      have : b % 2 = 0 := by grind
      omega
    | succ d' =>
      rw [Nat.pow_succ, Nat.pow_succ] at h
      have h' : a * 2 ^ c' = b * 2 ^ d' := by grind
      rcases ih h' with ⟨hab, hcd⟩
      exact ⟨hab, congrArg Nat.succ hcd⟩

/-- `isA088827 m` holds iff `m = (2*r + 1)^2 * 2^(c + 1)` for some `r, c : Nat`. -/
theorem isA088827_iff_odd_sq_pow2 (m : Nat) :
    isA088827 m ↔ ∃ r c : Nat, m = (2 * r + 1) * (2 * r + 1) * 2 ^ (c + 1) := by
  unfold isA088827
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · rcases exists_pow2_mul_odd u hu with ⟨e, r, rfl⟩
      refine ⟨r, 2 * e + 1, ?_⟩
      have hpow : 2 ^ (2 * e + 1 + 1) = 4 * (2 ^ e * 2 ^ e) := by
        rw [show 2 * e + 1 + 1 = (e + e) + 2 by omega, Nat.pow_add, Nat.pow_add]
        grind
      rw [hpow]
      grind
    · rcases exists_pow2_mul_odd v hv with ⟨e, r, rfl⟩
      refine ⟨r, 2 * e, ?_⟩
      have hpow : 2 ^ (2 * e + 1) = 2 * (2 ^ e * 2 ^ e) := by
        rw [show 2 * e + 1 = (e + e) + 1 by omega, Nat.pow_add, Nat.pow_add]
        grind
      rw [hpow]
      grind
  · rintro ⟨r, c, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
    · right
      let e := c / 2
      have hc : c = 2 * e := by omega
      refine ⟨(2 * r + 1) * 2 ^ e, ?_, ?_⟩
      · have hpos : 2 ^ e ≥ 1 := Nat.one_le_pow e 2 (by omega)
        have : (2 * r + 1) * 2 ^ e ≥ 1 * 1 := Nat.mul_le_mul (by omega) hpos
        omega
      · rw [hc]
        have hpow : 2 ^ (2 * e + 1) = 2 * (2 ^ e * 2 ^ e) := by
          rw [show 2 * e + 1 = (e + e) + 1 by omega, Nat.pow_add, Nat.pow_add]
          grind
        rw [hpow]
        grind
    · left
      let e := c / 2
      have hc : c = 2 * e + 1 := by omega
      refine ⟨(2 * r + 1) * 2 ^ e, ?_, ?_⟩
      · have hpos : 2 ^ e ≥ 1 := Nat.one_le_pow e 2 (by omega)
        have : (2 * r + 1) * 2 ^ e ≥ 1 * 1 := Nat.mul_le_mul (by omega) hpos
        omega
      · rw [hc]
        have hpow : 2 ^ (2 * e + 1 + 1) = 4 * (2 ^ e * 2 ^ e) := by
          rw [show 2 * e + 1 + 1 = (e + e) + 2 by omega, Nat.pow_add, Nat.pow_add]
          grind
        rw [hpow]
        grind

/-- The representation `(2*r + 1)^2 * 2^(c + 1)` is unique in `(r, c)`. -/
theorem odd_sq_pow2_unique {r1 c1 r2 c2 : Nat}
    (h : (2 * r1 + 1) * (2 * r1 + 1) * 2 ^ (c1 + 1) =
         (2 * r2 + 1) * (2 * r2 + 1) * 2 ^ (c2 + 1)) :
    r1 = r2 ∧ c1 = c2 := by
  have hodd1 : ((2 * r1 + 1) * (2 * r1 + 1)) % 2 = 1 := by
    have : (2 * r1 + 1) * (2 * r1 + 1) = 2 * (2 * (r1 * r1) + 2 * r1) + 1 := by grind
    omega
  have hodd2 : ((2 * r2 + 1) * (2 * r2 + 1)) % 2 = 1 := by
    have : (2 * r2 + 1) * (2 * r2 + 1) = 2 * (2 * (r2 * r2) + 2 * r2) + 1 := by grind
    omega
  rcases odd_mul_pow2_unique hodd1 hodd2 h with ⟨hsq, hc⟩
  have hr : r1 = r2 := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 * r1 + 1 < 2 * r2 + 1 := by omega
      have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      omega
    · have h1 : 2 * r2 + 1 < 2 * r1 + 1 := by omega
      have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      omega
  exact ⟨hr, by omega⟩

/-- Convenience function for `(2*r + 1)^2 * 2^(c + 1)`. -/
def valRC (r c : Nat) : Nat := (2 * r + 1) * (2 * r + 1) * 2 ^ (c + 1)

theorem isA088827_valRC (r c : Nat) : isA088827 (valRC r c) :=
  (isA088827_iff_odd_sq_pow2 _).2 ⟨r, c, rfl⟩

/-! ### Part 3: Exact counting function `countA088827` and 1-indexed sequence `a088827` -/

/-- Exact number of elements of `A088827` in `{1, ..., M}`. -/
def countA088827 (M : Nat) : Nat :=
  Nat.sqrt (M / 4) + Nat.sqrt (M / 2)

theorem sqrt_div4_step_pos {M : Nat} (h : ∃ u : Nat, u ≥ 1 ∧ M + 1 = 4 * (u * u)) :
    Nat.sqrt ((M + 1) / 4) = Nat.sqrt (M / 4) + 1 := by
  rcases h with ⟨u, hu, hM1⟩
  have hdiv : (M + 1) / 4 = M / 4 + 1 := by omega
  rw [hdiv]
  exact sqrt_step_eq ⟨u, hu, by omega⟩

theorem sqrt_div4_step_neg {M : Nat} (h : ¬ ∃ u : Nat, u ≥ 1 ∧ M + 1 = 4 * (u * u)) :
    Nat.sqrt ((M + 1) / 4) = Nat.sqrt (M / 4) := by
  by_cases hmod : (M + 1) % 4 = 0
  · have hdiv : (M + 1) / 4 = M / 4 + 1 := by omega
    rw [hdiv]
    apply sqrt_step_same
    rintro ⟨u, hu, hu_eq⟩
    exact h ⟨u, hu, by omega⟩
  · have hdiv : (M + 1) / 4 = M / 4 := by omega
    rw [hdiv]

theorem sqrt_div2_step_pos {M : Nat} (h : ∃ v : Nat, v ≥ 1 ∧ M + 1 = 2 * (v * v)) :
    Nat.sqrt ((M + 1) / 2) = Nat.sqrt (M / 2) + 1 := by
  rcases h with ⟨v, hv, hM1⟩
  have hdiv : (M + 1) / 2 = M / 2 + 1 := by omega
  rw [hdiv]
  exact sqrt_step_eq ⟨v, hv, by omega⟩

theorem sqrt_div2_step_neg {M : Nat} (h : ¬ ∃ v : Nat, v ≥ 1 ∧ M + 1 = 2 * (v * v)) :
    Nat.sqrt ((M + 1) / 2) = Nat.sqrt (M / 2) := by
  by_cases hmod : (M + 1) % 2 = 0
  · have hdiv : (M + 1) / 2 = M / 2 + 1 := by omega
    rw [hdiv]
    apply sqrt_step_same
    rintro ⟨v, hv, hv_eq⟩
    exact h ⟨v, hv, by omega⟩
  · have hdiv : (M + 1) / 2 = M / 2 := by omega
    rw [hdiv]

/-- `countA088827` jumps by 1 iff `M + 1 ∈ A088827`, and stays constant otherwise. -/
theorem countA088827_step_pos {M : Nat} (h : isA088827 (M + 1)) :
    countA088827 (M + 1) = countA088827 M + 1 := by
  unfold countA088827
  rcases h with h4 | h2
  · have hnot2 : ¬ ∃ v : Nat, v ≥ 1 ∧ M + 1 = 2 * (v * v) := by
      rintro ⟨v, hv, heq2⟩
      rcases h4 with ⟨u, hu, heq4⟩
      have : 2 * (u * u) = v * v := by omega
      exact two_mul_sq_ne_sq u v hu this
    rw [sqrt_div4_step_pos h4, sqrt_div2_step_neg hnot2]
    omega
  · have hnot4 : ¬ ∃ u : Nat, u ≥ 1 ∧ M + 1 = 4 * (u * u) := by
      rintro ⟨u, hu, heq4⟩
      rcases h2 with ⟨v, hv, heq2⟩
      have : 2 * (u * u) = v * v := by omega
      exact two_mul_sq_ne_sq u v hu this
    rw [sqrt_div4_step_neg hnot4, sqrt_div2_step_pos h2]
    omega

theorem countA088827_step_neg {M : Nat} (h : ¬ isA088827 (M + 1)) :
    countA088827 (M + 1) = countA088827 M := by
  unfold countA088827
  have hnot4 : ¬ ∃ u : Nat, u ≥ 1 ∧ M + 1 = 4 * (u * u) := fun h4 => h (Or.inl h4)
  have hnot2 : ¬ ∃ v : Nat, v ≥ 1 ∧ M + 1 = 2 * (v * v) := fun h2 => h (Or.inr h2)
  rw [sqrt_div4_step_neg hnot4, sqrt_div2_step_neg hnot2]

/-- Exact cardinality theorem: `countA088827 M = #{m ∈ {1..M} : isA088827 m}`. -/
theorem countA088827_eq_card (M : Nat) :
    countA088827 M = ((List.range M).filter (fun k => isA088827Bool (k + 1))).length := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : isA088827 (M + 1)
    · rw [countA088827_step_pos h, ih]
      have hb : isA088827Bool (M + 1) = true := (isA088827Bool_iff _).2 h
      simp [hb]
    · rw [countA088827_step_neg h, ih]
      have hb : isA088827Bool (M + 1) = false := by
        cases hval : isA088827Bool (M + 1)
        · rfl
        · exfalso; exact h ((isA088827Bool_iff _).1 hval)
      simp [hb]

theorem countA088827_mono {a b : Nat} (h : a ≤ b) : countA088827 a ≤ countA088827 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    by_cases hm : isA088827 (m + 1)
    · rw [countA088827_step_pos hm]; omega
    · rw [countA088827_step_neg hm]; omega

theorem countA088827_strict_mono_on_A088827 {a b : Nat} (hb : isA088827 b) (hlt : a < b) :
    countA088827 a < countA088827 b := by
  have hb_pos : b ≥ 1 := by
    rcases hb with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · have : u * u ≥ 1 * 1 := Nat.mul_le_mul hu hu; omega
    · have : v * v ≥ 1 * 1 := Nat.mul_le_mul hv hv; omega
  have ha_le : a ≤ b - 1 := by omega
  have h1 : countA088827 a ≤ countA088827 (b - 1) := countA088827_mono ha_le
  have hb_eq : (b - 1) + 1 = b := by omega
  have h2 : countA088827 b = countA088827 (b - 1) + 1 := by
    conv => lhs; rw [← hb_eq]
    exact countA088827_step_pos (by rw [hb_eq]; exact hb)
  omega

theorem countA088827_pos_of_mem {m : Nat} (hm : isA088827 m) : countA088827 m ≥ 1 := by
  have hm_pos : m > 0 := by
    rcases hm with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · have : u * u ≥ 1 * 1 := Nat.mul_le_mul hu hu; omega
    · have : v * v ≥ 1 * 1 := Nat.mul_le_mul hv hv; omega
  have h0 : countA088827 0 = 0 := rfl
  have hlt := countA088827_strict_mono_on_A088827 hm hm_pos
  omega

/-- Constructive search for the smallest `m` with `countA088827 m = n`. -/
def findFirstWithCount (n : Nat) : Nat → Nat → Nat
  | cur, 0 => cur
  | cur, fuel + 1 =>
    if countA088827 cur == n then cur
    else findFirstWithCount n (cur + 1) fuel

/-- The 1-indexed OEIS sequence `A088827(n)`. -/
def a088827 (n : Nat) : Nat :=
  findFirstWithCount n 0 (4 * n * n + 1)

theorem findFirstWithCount_spec (n cur fuel : Nat)
    (hlow : countA088827 cur ≤ n)
    (hhigh : n ≤ countA088827 (cur + fuel))
    (hprev : ∀ k < cur, countA088827 k < n) :
    countA088827 (findFirstWithCount n cur fuel) = n ∧
    ∀ k < findFirstWithCount n cur fuel, countA088827 k < n := by
  induction fuel generalizing cur with
  | zero =>
    simp only [Nat.add_zero] at hhigh
    have heq : countA088827 cur = n := by omega
    exact ⟨heq, hprev⟩
  | succ f ih =>
    unfold findFirstWithCount
    by_cases hcur : countA088827 cur = n
    · rw [show (countA088827 cur == n) = true from beq_iff_eq.mpr hcur]
      simp only [↓reduceIte]
      exact ⟨hcur, hprev⟩
    · have hbeq : (countA088827 cur == n) = false := by
        cases hval : (countA088827 cur == n)
        · rfl
        · exfalso; exact hcur (beq_iff_eq.mp hval)
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcur_lt : countA088827 cur < n := by omega
      have hlow' : countA088827 (cur + 1) ≤ n := by
        by_cases hm : isA088827 (cur + 1)
        · rw [countA088827_step_pos hm]; omega
        · rw [countA088827_step_neg hm]; omega
      have hhigh' : n ≤ countA088827 (cur + 1 + f) := by
        rw [show cur + 1 + f = cur + (f + 1) by omega]; exact hhigh
      have hprev' : ∀ k < cur + 1, countA088827 k < n := by
        intro k hk
        by_cases hkeq : k = cur
        · subst hkeq; exact hcur_lt
        · exact hprev k (by omega)
      exact ih (cur + 1) hlow' hhigh' hprev'

/-- For every `n ≥ 1`, `a088827 n` is the unique element of `A088827` with rank `n`. -/
theorem a088827_spec {n : Nat} (hn : n ≥ 1) :
    isA088827 (a088827 n) ∧ countA088827 (a088827 n) = n := by
  have hlow : countA088827 0 ≤ n := by show 0 ≤ n; omega
  have hhigh : n ≤ countA088827 (0 + (4 * n * n + 1)) := by
    have h4 : 4 * (n * n) ≤ 0 + (4 * n * n + 1) := by
      have : 4 * n * n = 4 * (n * n) := Nat.mul_assoc 4 n n
      omega
    have hm := countA088827_mono h4
    have hc : countA088827 (4 * (n * n)) ≥ n := by
      unfold countA088827
      have hdiv : 4 * (n * n) / 4 = n * n := by omega
      rw [hdiv, sqrt_sq_eq]
      omega
    omega
  have hprev : ∀ k < 0, countA088827 k < n := fun k hk => by omega
  rcases findFirstWithCount_spec n 0 (4 * n * n + 1) hlow hhigh hprev with ⟨hcnt, hmin⟩
  change countA088827 (a088827 n) = n at hcnt
  change ∀ k < a088827 n, countA088827 k < n at hmin
  have hpos : a088827 n ≥ 1 := by
    apply Classical.byContradiction
    intro h0
    have ha0 : a088827 n = 0 := by omega
    have : countA088827 (a088827 n) = 0 := by rw [ha0]; rfl
    omega
  have hmem : isA088827 (a088827 n) := by
    apply Classical.byContradiction
    intro hnot
    have hpred_lt : countA088827 (a088827 n - 1) < n := hmin (a088827 n - 1) (by omega)
    have hstep : countA088827 ((a088827 n - 1) + 1) = countA088827 (a088827 n - 1) :=
      countA088827_step_neg (by rw [show a088827 n - 1 + 1 = a088827 n by omega]; exact hnot)
    rw [show a088827 n - 1 + 1 = a088827 n by omega] at hstep
    omega
  exact ⟨hmem, hcnt⟩

theorem a088827_eq_of_mem_count {n m : Nat} (hm : isA088827 m) (hc : countA088827 m = n) :
    a088827 n = m := by
  have hn : n ≥ 1 := by rw [← hc]; exact countA088827_pos_of_mem hm
  rcases a088827_spec hn with ⟨ha_mem, ha_cnt⟩
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := countA088827_strict_mono_on_A088827 hm hlt; omega
  · have := countA088827_strict_mono_on_A088827 ha_mem hgt; omega

theorem a088827_strict_mono {n1 n2 : Nat} (hn1 : n1 ≥ 1) (hlt : n1 < n2) :
    a088827 n1 < a088827 n2 := by
  rcases a088827_spec hn1 with ⟨h1_mem, h1_cnt⟩
  rcases a088827_spec (by omega : n2 ≥ 1) with ⟨h2_mem, h2_cnt⟩
  apply Classical.byContradiction
  intro hge
  have hle : a088827 n2 ≤ a088827 n1 := by omega
  have := countA088827_mono hle
  omega

/-! ### Part 4: The Beatty step `s` (OEIS A001953) and the Doubling Identity -/

/-- `s(n) = floor(n * sqrt(2) + 1 / sqrt(2)) = floor(sqrt(2 * n * (n + 1)))` (OEIS A001953). -/
def s (n : Nat) : Nat := Nat.sqrt (2 * n * (n + 1))

/-- Exact integer characterization of `s(n) = floor((2*n + 1) / sqrt(2))`. -/
theorem s_spec (n : Nat) :
    2 * (s n * s n) < (2 * n + 1) * (2 * n + 1) ∧
    (2 * n + 1) * (2 * n + 1) < 2 * ((s n + 1) * (s n + 1)) := by
  have h1 : s n * s n ≤ 2 * n * (n + 1) := Nat.sqrt_le _
  have h2 : 2 * n * (n + 1) < (s n + 1) * (s n + 1) := lt_succ_sqrt' _
  have hexp : (2 * n + 1) * (2 * n + 1) = 2 * (2 * n * (n + 1)) + 1 := by grind
  omega

theorem s_eq_of_bounds {n m : Nat}
    (h1 : 2 * (m * m) < (2 * n + 1) * (2 * n + 1))
    (h2 : (2 * n + 1) * (2 * n + 1) < 2 * ((m + 1) * (m + 1))) :
    s n = m := by
  have hexp : (2 * n + 1) * (2 * n + 1) = 2 * (2 * n * (n + 1)) + 1 := by grind
  apply sqrt_eq_of_bounds <;> omega

theorem s_strict_mono {n1 n2 : Nat} (hlt : n1 < n2) : s n1 < s n2 := by
  have hle1 : s n1 * s n1 ≤ 2 * n1 * (n1 + 1) := Nat.sqrt_le _
  have hs_ub : s n1 ≤ 2 * n1 + 1 := by
    apply Classical.byContradiction
    intro hgt
    have hge : 2 * n1 + 2 ≤ s n1 := by omega
    have hsq : (2 * n1 + 2) * (2 * n1 + 2) ≤ s n1 * s n1 := Nat.mul_le_mul hge hge
    have : 2 * n1 * (n1 + 1) < (2 * n1 + 2) * (2 * n1 + 2) := by grind
    omega
  have hstep : (s n1 + 1) * (s n1 + 1) ≤ 2 * (n1 + 1) * (n1 + 2) := by grind
  have hmono : 2 * (n1 + 1) * (n1 + 2) ≤ 2 * n2 * (n2 + 1) := by
    have h1 : 2 * (n1 + 1) ≤ 2 * n2 := by omega
    have h2 : n1 + 2 ≤ n2 + 1 := by omega
    exact Nat.mul_le_mul h1 h2
  have hle_s2 : s n1 + 1 ≤ s n2 := by
    have hlt2 : 2 * n2 * (n2 + 1) < (s n2 + 1) * (s n2 + 1) := lt_succ_sqrt' (2 * n2 * (n2 + 1))
    apply Classical.byContradiction
    intro hnot
    have hge : s n2 + 1 ≤ s n1 + 1 := by omega
    have hsq := Nat.mul_le_mul hge hge
    omega
  omega

/-- Key Doubling Theorem (Case 1): for `m = 4 * u^2` (`u ≥ 1`),
    `countA088827 (2 * m) = s (countA088827 m)`. -/
theorem countA088827_double_even_sq {u : Nat} (hu : u ≥ 1) :
    countA088827 (2 * (4 * (u * u))) = s (countA088827 (4 * (u * u))) := by
  let k := Nat.sqrt (2 * (u * u))
  have hk_le : k * k ≤ 2 * (u * u) := Nat.sqrt_le _
  have hk_ne : k * k ≠ 2 * (u * u) := fun h => two_mul_sq_ne_sq u k hu h.symm
  have hk_lt : k * k < 2 * (u * u) := by omega
  have hk_hi : 2 * (u * u) < (k + 1) * (k + 1) := lt_succ_sqrt' _
  have hc1 : countA088827 (4 * (u * u)) = u + k := by
    unfold countA088827
    have hdiv4 : 4 * (u * u) / 4 = u * u := by omega
    have hdiv2 : 4 * (u * u) / 2 = 2 * (u * u) := by omega
    rw [hdiv4, hdiv2, sqrt_sq_eq]
  have hc2 : countA088827 (2 * (4 * (u * u))) = k + 2 * u := by
    unfold countA088827
    have hdiv4 : 2 * (4 * (u * u)) / 4 = 2 * (u * u) := by omega
    have hdiv2 : 2 * (4 * (u * u)) / 2 = (2 * u) * (2 * u) := by grind
    rw [hdiv4, hdiv2, sqrt_sq_eq]
  rw [hc1, hc2]
  symm
  apply s_eq_of_bounds
  · grind
  · grind

/-- Key Doubling Theorem (Case 2): for `m = 2 * v^2` (`v ≥ 1`),
    `countA088827 (2 * m) = s (countA088827 m)`. -/
theorem countA088827_double_twice_sq {v : Nat} (hv : v ≥ 1) :
    countA088827 (2 * (2 * (v * v))) = s (countA088827 (2 * (v * v))) := by
  let j := Nat.sqrt ((v * v) / 2)
  let w := Nat.sqrt (2 * (v * v))
  have hj_le : 2 * (j * j) ≤ v * v := by
    have h : j * j ≤ (v * v) / 2 := Nat.sqrt_le ((v * v) / 2)
    omega
  have hj_ne : 2 * (j * j) ≠ v * v := by
    by_cases hj0 : j = 0
    · rw [hj0]
      have : v * v ≥ 1 * 1 := Nat.mul_le_mul hv hv; omega
    · exact two_mul_sq_ne_sq j v (by omega)
  have hj_lt : 2 * (j * j) < v * v := by omega
  have hj_hi : v * v < 2 * ((j + 1) * (j + 1)) := by
    have h : (v * v) / 2 < (j + 1) * (j + 1) := lt_succ_sqrt' ((v * v) / 2)
    have hne : 2 * ((j + 1) * (j + 1)) ≠ v * v := two_mul_sq_ne_sq (j + 1) v (by omega)
    omega
  have hw_le : w * w ≤ 2 * (v * v) := Nat.sqrt_le (2 * (v * v))
  have hw_ne : w * w ≠ 2 * (v * v) := fun h => two_mul_sq_ne_sq v w hv h.symm
  have hw_lt : w * w < 2 * (v * v) := by omega
  have hw_hi : 2 * (v * v) < (w + 1) * (w + 1) := lt_succ_sqrt' (2 * (v * v))
  have hw_cases : w = 2 * j ∨ w = 2 * j + 1 := by
    have hlo : (2 * j) * (2 * j) < 2 * (v * v) := by grind
    have hhi : 2 * (v * v) < (2 * j + 2) * (2 * j + 2) := by grind
    have hw_ge : 2 * j ≤ w := by
      apply Classical.byContradiction
      intro hlt
      have hle : w + 1 ≤ 2 * j := by omega
      have := Nat.mul_le_mul hle hle
      omega
    have hw_le' : w ≤ 2 * j + 1 := by
      apply Classical.byContradiction
      intro hgt
      have hge : 2 * j + 2 ≤ w := by omega
      have := Nat.mul_le_mul hge hge
      omega
    omega
  have hc1 : countA088827 (2 * (v * v)) = j + v := by
    unfold countA088827
    have hdiv4 : 2 * (v * v) / 4 = (v * v) / 2 := by omega
    have hdiv2 : 2 * (v * v) / 2 = v * v := by omega
    rw [hdiv4, hdiv2, sqrt_sq_eq]
  have hc2 : countA088827 (2 * (2 * (v * v))) = v + w := by
    unfold countA088827
    have hdiv4 : 2 * (2 * (v * v)) / 4 = v * v := by omega
    have hdiv2 : 2 * (2 * (v * v)) / 2 = 2 * (v * v) := by omega
    rw [hdiv4, hdiv2, sqrt_sq_eq]
  rw [hc1, hc2]
  symm
  rcases hw_cases with hw0 | hw1
  · rw [hw0]
    rw [hw0] at hw_hi
    apply s_eq_of_bounds <;> grind
  · rw [hw1]
    rw [hw1] at hw_lt hw_hi
    apply s_eq_of_bounds <;> grind

/-- Unified Doubling Theorem: for EVERY `m ∈ A088827`,
    `countA088827 (2 * m) = s (countA088827 m)`. -/
theorem countA088827_double {m : Nat} (hm : isA088827 m) :
    countA088827 (2 * m) = s (countA088827 m) := by
  rcases hm with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
  · exact countA088827_double_even_sq hu
  · exact countA088827_double_twice_sq hv

/-! ### Part 5: Dispersion Table `A191432` and Proof of Rascoe's Conjecture -/

/-- The rank array `R(r, c) = countA088827((2*r + 1)^2 * 2^(c + 1))`. -/
def R (r c : Nat) : Nat := countA088827 (valRC r c)

/-- Column-step recurrence for `R`: `R(r, c + 1) = s(R(r, c))`. -/
theorem R_succ_col (r c : Nat) : R r (c + 1) = s (R r c) := by
  unfold R valRC
  have hpow : 2 ^ (c + 1 + 1) = 2 * 2 ^ (c + 1) := by
    rw [Nat.pow_succ]; omega
  have hmul : (2 * r + 1) * (2 * r + 1) * 2 ^ (c + 1 + 1) =
      2 * ((2 * r + 1) * (2 * r + 1) * 2 ^ (c + 1)) := by
    rw [hpow]; grind
  rw [hmul]
  exact countA088827_double (isA088827_valRC r c)

/-- Closed form for column 0 of `R` (matches OEIS A001954: `floor((r + 1/2)*(2 + sqrt(2)))`). -/
theorem R_col0_formula (r : Nat) :
    R r 0 = (2 * r + 1) + Nat.sqrt (((2 * r + 1) * (2 * r + 1)) / 2) := by
  unfold R valRC countA088827
  have hpow : 2 ^ (0 + 1) = 2 := rfl
  rw [hpow]
  have hdiv4 : (2 * r + 1) * (2 * r + 1) * 2 / 4 = ((2 * r + 1) * (2 * r + 1)) / 2 := by omega
  have hdiv2 : (2 * r + 1) * (2 * r + 1) * 2 / 2 = (2 * r + 1) * (2 * r + 1) := by omega
  rw [hdiv4, hdiv2, sqrt_sq_eq]
  omega

/-- `R` is a bijection from `Nat × Nat` onto `N_{≥ 1}`. -/
theorem R_injective {r1 c1 r2 c2 : Nat} (h : R r1 c1 = R r2 c2) : r1 = r2 ∧ c1 = c2 := by
  unfold R at h
  have hv : valRC r1 c1 = valRC r2 c2 := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := countA088827_strict_mono_on_A088827 (isA088827_valRC r2 c2) hlt; omega
    · have := countA088827_strict_mono_on_A088827 (isA088827_valRC r1 c1) hgt; omega
  exact odd_sq_pow2_unique hv

theorem R_surjective {n : Nat} (hn : n ≥ 1) : ∃ r c : Nat, R r c = n := by
  rcases a088827_spec hn with ⟨hmem, hcnt⟩
  rcases (isA088827_iff_odd_sq_pow2 _).1 hmem with ⟨r, c, heq⟩
  refine ⟨r, c, ?_⟩
  unfold R valRC
  rw [← heq, hcnt]

theorem R_pos (r c : Nat) : R r c ≥ 1 :=
  countA088827_pos_of_mem (isA088827_valRC r c)

/-- Column 0 of `R` is strictly increasing. -/
theorem R_col0_strict_mono {r1 r2 : Nat} (hlt : r1 < r2) : R r1 0 < R r2 0 := by
  unfold R
  apply countA088827_strict_mono_on_A088827 (isA088827_valRC r2 0)
  unfold valRC
  have h1 : 2 * r1 + 1 < 2 * r2 + 1 := by omega
  have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 h1
  have hpow : 2 ^ (0 + 1) = 2 := rfl
  rw [hpow]
  omega

/-- Column 0 of `R` is the EXACT complement of `{s(k) : k ≥ 1}` in `N_{≥ 1}`. -/
theorem R_col0_iff_not_in_range_s {n : Nat} (hn : n ≥ 1) :
    (∃ r : Nat, R r 0 = n) ↔ ¬ (∃ k : Nat, k ≥ 1 ∧ s k = n) := by
  constructor
  · rintro ⟨r, rfl⟩ ⟨k, hk, hsk⟩
    rcases R_surjective hk with ⟨r', c', rfl⟩
    rw [← R_succ_col] at hsk
    rcases R_injective hsk with ⟨_, hc⟩
    omega
  · intro hnot
    rcases R_surjective hn with ⟨r, c, rfl⟩
    cases c with
    | zero => exact ⟨r, rfl⟩
    | succ c' =>
      exfalso
      apply hnot
      exact ⟨R r c', R_pos r c', (R_succ_col r c').symm⟩

/-- Clark Kimberling's exact definition of the 0-indexed dispersion table `D`
    of a sequence `f : Nat → Nat` (as stated on OEIS A191432). -/
def isDispersionOf (f : Nat → Nat) (D : Nat → Nat → Nat) : Prop :=
  (∀ r : Nat, D r 0 ≥ 1 ∧ ¬ (∃ k : Nat, k ≥ 1 ∧ f k = D r 0)) ∧
  (∀ r1 r2 : Nat, r1 < r2 → D r1 0 < D r2 0) ∧
  (∀ n : Nat, n ≥ 1 → (¬ ∃ k : Nat, k ≥ 1 ∧ f k = n) → ∃ r : Nat, D r 0 = n) ∧
  (∀ r c : Nat, D r (c + 1) = f (D r c))

/-- Uniqueness of strictly increasing enumerations of the same subset of `Nat`. -/
theorem strict_mono_enum_unique {f g : Nat → Nat}
    (hf : ∀ i j, i < j → f i < f j)
    (hg : ∀ i j, i < j → g i < g j)
    (heq_range : ∀ x, (∃ i, f i = x) ↔ (∃ j, g j = x)) :
    ∀ r : Nat, f r = g r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have hle1 : f r ≤ g r := by
      rcases (heq_range (g r)).2 ⟨r, rfl⟩ with ⟨i, hi⟩
      by_cases hir : i < r
      · exfalso
        have hih := ih i hir
        have hlt := hg i r hir
        omega
      · by_cases hieq : i = r
        · subst hieq; omega
        · have hlt := hf r i (by omega); omega
    have hle2 : g r ≤ f r := by
      rcases (heq_range (f r)).1 ⟨r, rfl⟩ with ⟨j, hj⟩
      by_cases hjr : j < r
      · exfalso
        have hih := ih j hjr
        have hlt := hf j r hjr
        omega
      · by_cases hjeq : j = r
        · subst hjeq; omega
        · have hlt := hg r j (by omega); omega
    omega

/-- Any two dispersion arrays of the same sequence `f` are identical. -/
theorem dispersion_unique {f : Nat → Nat} {D1 D2 : Nat → Nat → Nat}
    (h1 : isDispersionOf f D1) (h2 : isDispersionOf f D2) :
    ∀ r c : Nat, D1 r c = D2 r c := by
  rcases h1 with ⟨h1_comp, h1_mono, h1_surj, h1_step⟩
  rcases h2 with ⟨h2_comp, h2_mono, h2_surj, h2_step⟩
  have hcol0 : ∀ r : Nat, D1 r 0 = D2 r 0 := by
    apply strict_mono_enum_unique h1_mono h2_mono
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact h2_surj (D1 i 0) (h1_comp i).1 (h1_comp i).2
    · rintro ⟨j, rfl⟩
      exact h1_surj (D2 j 0) (h2_comp j).1 (h2_comp j).2
  intro r c
  induction c with
  | zero => exact hcol0 r
  | succ c ih => rw [h1_step, h2_step, ih]

/-- `R` IS the dispersion table of `s(n) = floor(n*sqrt(2) + 1/sqrt(2))` (OEIS A191432). -/
theorem R_is_dispersion_of_s : isDispersionOf s R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨R_pos r 0, ?_⟩
    exact (R_col0_iff_not_in_range_s (R_pos r 0)).1 ⟨r, rfl⟩
  · intro r1 r2 hlt
    exact R_col0_strict_mono hlt
  · intro n hn hnot
    exact (R_col0_iff_not_in_range_s hn).2 hnot
  · intro r c
    exact R_succ_col r c

/-- **Main Theorem (Rascoe's Conjecture on OEIS A088827 & A191432, 2022)**:
    Let `D` be the 0-indexed dispersion table of `s(n) = floor(n*sqrt(2) + 1/sqrt(2))`
    (OEIS A191432). Then:
      (1) For all `r, c : Nat`, `D r c = countA088827 ((2*r + 1)^2 * 2^(c + 1))`.
      (2) Every positive integer `n ≥ 1` occurs at a unique `(r, c)` in `D`.
      (3) Whenever `D r c = n` (for `n ≥ 1`),
            `a088827 n = (2*r + 1)^2 * 2^(c + 1)`. -/
theorem rascoe_a088827_a191432_conjecture {D : Nat → Nat → Nat} (hD : isDispersionOf s D) :
    (∀ r c : Nat, D r c = countA088827 ((2 * r + 1) * (2 * r + 1) * 2 ^ (c + 1))) ∧
    (∀ n : Nat, n ≥ 1 → ∃ r c : Nat, D r c = n ∧
      ∀ r' c' : Nat, D r' c' = n → r' = r ∧ c' = c) ∧
    (∀ n r c : Nat, n ≥ 1 → D r c = n →
      a088827 n = (2 * r + 1) * (2 * r + 1) * 2 ^ (c + 1)) := by
  have hDR : ∀ r c : Nat, D r c = R r c := dispersion_unique hD R_is_dispersion_of_s
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    rw [hDR r c]
    rfl
  · intro n hn
    rcases R_surjective hn with ⟨r, c, hrc⟩
    refine ⟨r, c, ?_, ?_⟩
    · rw [hDR r c]; exact hrc
    · intro r' c' h'
      rw [hDR r' c'] at h'
      exact R_injective (h'.trans hrc.symm)
  · intro n r c _hpos hDrc
    rw [hDR r c] at hDrc
    exact a088827_eq_of_mem_count (isA088827_valRC r c) hDrc

/-! ### Part 6: Concrete Kernel-Verified Sanity Checks (including Rascoe's n = 67 example) -/

theorem check_R_0_0 : R 0 0 = 1 := by
  unfold R valRC countA088827
  have h1 : Nat.sqrt 0 = 0 := sqrt_eq_of_bounds (by omega) (by omega)
  have h2 : Nat.sqrt 1 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  change Nat.sqrt 0 + Nat.sqrt 1 = 1
  omega

theorem check_R_0_1 : R 0 1 = 2 := by
  unfold R valRC countA088827
  have h1 : Nat.sqrt 1 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  have h2 : Nat.sqrt 2 = 1 := sqrt_eq_of_bounds (by omega) (by omega)
  change Nat.sqrt 1 + Nat.sqrt 2 = 2
  omega

theorem check_R_1_0 : R 1 0 = 5 := by
  unfold R valRC countA088827
  have h1 : Nat.sqrt 4 = 2 := sqrt_eq_of_bounds (by omega) (by omega)
  have h2 : Nat.sqrt 9 = 3 := sqrt_eq_of_bounds (by omega) (by omega)
  change Nat.sqrt 4 + Nat.sqrt 9 = 5
  omega

theorem check_R_3_5 : R 3 5 = 67 := by
  unfold R valRC countA088827
  have h1 : Nat.sqrt 784 = 28 := sqrt_eq_of_bounds (by omega) (by omega)
  have h2 : Nat.sqrt 1568 = 39 := sqrt_eq_of_bounds (by omega) (by omega)
  change Nat.sqrt 784 + Nat.sqrt 1568 = 67
  omega

theorem check_a088827_67 : a088827 67 = 3136 := by
  have h := (rascoe_a088827_a191432_conjecture R_is_dispersion_of_s).2.2 67 3 5 (by omega) check_R_3_5
  simpa using h

end OeisA088827A191432

#print axioms OeisA088827A191432.rascoe_a088827_a191432_conjecture
#print axioms OeisA088827A191432.R_is_dispersion_of_s
#print axioms OeisA088827A191432.countA088827_eq_card
#print axioms OeisA088827A191432.countA088827_double
#print axioms OeisA088827A191432.s_spec
#print axioms OeisA088827A191432.check_a088827_67
