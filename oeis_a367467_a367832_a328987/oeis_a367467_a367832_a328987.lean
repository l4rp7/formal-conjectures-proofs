/-
  Proof of Thomas Scheuerle's Conjectures on OEIS A367467 & OEIS A367832,
  Exact Closed Form of OEIS A328987, and Disproof of Barker's & Spezia's Conjectures
  ==================================================================================
  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Lean Version: Lean 4 v4.33.1 (Pure Lean 4 Core, zero external imports)

  Main Results Proved Unconditionally:
    1. OEIS A367467 Conjectures 1 & 2 (Thomas Scheuerle, Nov 26 2023):
       For the lexicographically earliest sequence `a : Nat → Nat` of positive
       integers such that `a(n + a(n))` is distinct for all `n ≥ 1`:
         - If `n ∉ A083051`, then `a(n) = floor(n / sqrt(2)) = floor(n * (1 + 1/sqrt(2))) - n`.
         - For all `m ≥ 0`, `a(A083051(m)) = A184119(m + 1) - A083051(m)`.
    2. OEIS A328987 Exact Closed Form (resolving the unproven identification noted
       in arXiv:2611.36931, Nov 2026):
       For the mex-defined triple `(A, B, C)` with `A(0)=1, B(0)=2, C(0)=3`,
       `A(n) = mex`, `B(n) = mex`, `C(n) = n + A(n) + B(n)`:
         - `A(n) = n + 1 + s(n)`, `B(n) = n + 2 + s(n)`, `C(n) = 3*n + 3 + 2*s(n)`
           where `s(n) = floor((2*n + 1) / sqrt(2)) = floor(sqrt(2*n*(n+1)))`.
    3. OEIS A367832 Conjecture & A367467 Conjecture 3 (Thomas Scheuerle, Nov 26 2023):
       In the dispersion array `T(n, k)` with `T(n, 1) = A083051(n - 1)` and
       `T(n, k + 1) = T(n, k) + A367467(T(n, k))`:
         - `T(n, 3) = A328987(n - 1) = floor(A184119(n) * (1 + 1/sqrt(2)))` for all `n ≥ 1`.
    4. Refutation of Colin Barker's Conjecture (Nov 8 2019) & Stefano Spezia's
       Conjecture (Nov 2 2021) on OEIS A328987:
         - Exact counterexample at `n = 61`: `C(61) = 358 ≠ 360 = C(60) + C(49) - C(48)`.
         - For all `n ≥ 1001`, `1000 * C(n) < 5833 * n` (so `C(n)/n < 5.833 < 35/6 = 5.8333...`).
-/

namespace OeisA367467A367832A328987

/-! ### Part 1: Irrationality of sqrt(2), Nat.sqrt bounds, and Beatty building blocks -/

theorem sq_sub_add {a b : Nat} (h : b ≤ a) : (a - b) * (a - b) + 2 * b * a = a * a + b * b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have : b + d - b = d := by omega
  rw [this]; grind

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
        have : (2 * (v / 2) + 1) * (2 * (v / 2) + 1) =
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
        have : (2 * (u / 2) + 1) * (2 * (u / 2) + 1) =
            2 * (2 * ((u / 2) * (u / 2)) + 2 * (u / 2)) + 1 := by grind
        omega
    let u' := u / 2
    have hu_eq : u = 2 * u' := by omega
    have hu'_lt : u' < u := by omega
    have hu'_ge : u' ≥ 1 := by omega
    have h3 : 2 * (u' * u') = v' * v' := by
      rw [hu_eq] at h2; grind
    exact ih u' hu'_lt v' hu'_ge h3

theorem sqrt_eq_of_bounds {x k : Nat} (h1 : k * k ≤ x) (h2 : x < (k + 1) * (k + 1)) :
    Nat.sqrt x = k := by
  have hle := Nat.sqrt_le x
  have hlt := lt_succ_sqrt' x
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
  · have hle' : Nat.sqrt x + 1 ≤ k := hlt'
    have := Nat.mul_le_mul hle' hle'; omega
  · have hle' : k + 1 ≤ Nat.sqrt x := hgt'
    have := Nat.mul_le_mul hle' hle'; omega

/-- `s(n) = floor((2*n + 1) / sqrt(2)) = floor(sqrt(2*n*(n+1)))` (OEIS A001953). -/
def s (n : Nat) : Nat := Nat.sqrt (2 * n * (n + 1))

theorem s_spec (n : Nat) :
    2 * (s n * s n) < (2 * n + 1) * (2 * n + 1) ∧
    (2 * n + 1) * (2 * n + 1) < 2 * ((s n + 1) * (s n + 1)) := by
  have h1 : s n * s n ≤ 2 * n * (n + 1) := Nat.sqrt_le _
  have h2 : 2 * n * (n + 1) < (s n + 1) * (s n + 1) := lt_succ_sqrt' _
  have : (2 * n + 1) * (2 * n + 1) = 2 * (2 * n * (n + 1)) + 1 := by grind
  omega

theorem s_eq_of_bounds {n m : Nat}
    (h1 : 2 * (m * m) < (2 * n + 1) * (2 * n + 1))
    (h2 : (2 * n + 1) * (2 * n + 1) < 2 * ((m + 1) * (m + 1))) :
    s n = m := by
  have : (2 * n + 1) * (2 * n + 1) = 2 * (2 * n * (n + 1)) + 1 := by grind
  apply sqrt_eq_of_bounds <;> omega

/-- `f2(n) = floor(n * sqrt(2)) = floor(sqrt(2*n^2))`. -/
def f2 (n : Nat) : Nat := Nat.sqrt (2 * (n * n))

/-- `d2(n) = floor(n / sqrt(2)) = floor(sqrt(n^2 / 2))`. -/
def d2 (n : Nat) : Nat := Nat.sqrt ((n * n) / 2)

theorem f2_spec {n : Nat} (hn : n ≥ 1) :
    f2 n * f2 n < 2 * (n * n) ∧ 2 * (n * n) < (f2 n + 1) * (f2 n + 1) := by
  have h1 : f2 n * f2 n ≤ 2 * (n * n) := Nat.sqrt_le _
  have hne : f2 n * f2 n ≠ 2 * (n * n) := fun h => two_mul_sq_ne_sq n (f2 n) hn h.symm
  have h2 : 2 * (n * n) < (f2 n + 1) * (f2 n + 1) := lt_succ_sqrt' _
  exact ⟨by omega, h2⟩

theorem f2_eq_of_bounds {n k : Nat} (h1 : k * k ≤ 2 * (n * n))
    (h2 : 2 * (n * n) < (k + 1) * (k + 1)) : f2 n = k :=
  sqrt_eq_of_bounds h1 h2

theorem d2_spec {n : Nat} (hn : n ≥ 1) :
    2 * (d2 n * d2 n) < n * n ∧ n * n < 2 * ((d2 n + 1) * (d2 n + 1)) := by
  have h1 : d2 n * d2 n ≤ (n * n) / 2 := Nat.sqrt_le _
  have h2 : (n * n) / 2 < (d2 n + 1) * (d2 n + 1) := lt_succ_sqrt' _
  have hne1 : 2 * (d2 n * d2 n) ≠ n * n := by
    by_cases hd0 : d2 n = 0
    · rw [hd0]; have : n * n ≥ 1 * 1 := Nat.mul_le_mul hn hn; omega
    · exact two_mul_sq_ne_sq (d2 n) n (by omega)
  have hne2 : 2 * ((d2 n + 1) * (d2 n + 1)) ≠ n * n :=
    two_mul_sq_ne_sq (d2 n + 1) n (by omega)
  omega

theorem d2_eq_of_bounds {n k : Nat} (h1 : 2 * (k * k) ≤ n * n)
    (h2 : n * n < 2 * ((k + 1) * (k + 1))) : d2 n = k := by
  apply sqrt_eq_of_bounds <;> omega

theorem f2_mono {a b : Nat} (h : a ≤ b) : f2 a ≤ f2 b := by
  have hsq : 2 * (a * a) ≤ 2 * (b * b) := by
    have := Nat.mul_le_mul h h; omega
  have hle : f2 a * f2 a ≤ 2 * (a * a) := Nat.sqrt_le _
  have hlt : 2 * (b * b) < (f2 b + 1) * (f2 b + 1) := lt_succ_sqrt' _
  apply Classical.byContradiction
  intro hgt
  have hge : f2 b + 1 ≤ f2 a := by omega
  have := Nat.mul_le_mul hge hge; omega

theorem d2_mono {a b : Nat} (h : a ≤ b) : d2 a ≤ d2 b := by
  have hsq : (a * a) / 2 ≤ (b * b) / 2 := by
    have := Nat.mul_le_mul h h; omega
  have hle : d2 a * d2 a ≤ (a * a) / 2 := Nat.sqrt_le _
  have hlt : (b * b) / 2 < (d2 b + 1) * (d2 b + 1) := lt_succ_sqrt' _
  apply Classical.byContradiction
  intro hgt
  have hge : d2 b + 1 ≤ d2 a := by omega
  have := Nat.mul_le_mul hge hge; omega

theorem f2_pos {k : Nat} (hk : k ≥ 1) : f2 k ≥ 1 := by
  have ⟨_, hhi⟩ := f2_spec hk
  have hsq : k * k ≥ 1 * 1 := Nat.mul_le_mul hk hk
  apply Classical.byContradiction
  intro h0
  have hfz : f2 k = 0 := by omega
  rw [hfz] at hhi
  omega

theorem d2_step_ub {N : Nat} (hN : N ≥ 1) : d2 N ≤ d2 (N - 1) + 1 := by
  by_cases hN1 : N = 1
  · subst hN1
    have h1 : d2 1 = 0 := by apply d2_eq_of_bounds <;> omega
    have h0 : d2 0 = 0 := by apply d2_eq_of_bounds <;> omega
    simp only [Nat.sub_self]; omega
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : m ≥ 1 := by omega
    simp only [Nat.add_sub_cancel]
    have ⟨hlo, _⟩ := d2_spec (by omega : m + 1 ≥ 1)
    have ⟨_, hhi⟩ := d2_spec hm
    apply Classical.byContradiction
    intro hgt
    have hge : d2 m + 2 ≤ d2 (m + 1) := by omega
    have hsq := Nat.mul_le_mul hge hge
    have hd_lb : m ≤ 2 * (d2 m + 1) := by
      apply Classical.byContradiction
      intro hlt
      have h1 : 2 * (d2 m + 1) + 1 ≤ m := by omega
      have := Nat.mul_le_mul h1 h1
      have : (2 * (d2 m + 1) + 1) * (2 * (d2 m + 1) + 1) = 4 * ((d2 m + 1) * (d2 m + 1)) + 4 * (d2 m + 1) + 1 := by grind
      omega
    have hexp1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by grind
    have hexp2 : 2 * ((d2 m + 2) * (d2 m + 2)) = 2 * ((d2 m + 1) * (d2 m + 1)) + 4 * d2 m + 6 := by grind
    omega

theorem f2_step_bounds {N : Nat} (hN : N ≥ 1) : f2 (N - 1) + 1 ≤ f2 N ∧ f2 N ≤ f2 (N - 1) + 2 := by
  by_cases hN1 : N = 1
  · subst hN1
    have h1 : f2 1 = 1 := by apply f2_eq_of_bounds <;> omega
    have h0 : f2 0 = 0 := by apply f2_eq_of_bounds <;> omega
    simp only [Nat.sub_self]; omega
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : m ≥ 1 := by omega
    simp only [Nat.add_sub_cancel]
    have ⟨h1_lo, h1_hi⟩ := f2_spec (by omega : m + 1 ≥ 1)
    have ⟨h0_lo, h0_hi⟩ := f2_spec hm
    constructor
    · apply Classical.byContradiction
      intro hlt
      have hle : f2 (m + 1) ≤ f2 m := by omega
      have hle2 : f2 (m + 1) + 1 ≤ f2 m + 1 := by omega
      have hsq := Nat.mul_le_mul hle2 hle2
      have hf0_ub : f2 m ≤ 2 * m := by
        apply Classical.byContradiction; intro hgt
        have hge : 2 * m + 1 ≤ f2 m := by omega
        have := Nat.mul_le_mul hge hge
        have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by grind
        omega
      have hexp1 : 2 * ((m + 1) * (m + 1)) = 2 * (m * m) + 4 * m + 2 := by grind
      have hexp2 : (f2 m + 1) * (f2 m + 1) = f2 m * f2 m + 2 * f2 m + 1 := by grind
      omega
    · apply Classical.byContradiction
      intro hgt
      have hge : f2 m + 3 ≤ f2 (m + 1) := by omega
      have hsq := Nat.mul_le_mul hge hge
      have hf0_lb : m ≤ f2 m := by
        apply Classical.byContradiction; intro hlt
        have hle : f2 m + 1 ≤ m := by omega
        have := Nat.mul_le_mul hle hle; omega
      have hexp1 : 2 * ((m + 1) * (m + 1)) = 2 * (m * m) + 4 * m + 2 := by grind
      have hexp2 : (f2 m + 3) * (f2 m + 3) = (f2 m + 1) * (f2 m + 1) + 4 * f2 m + 8 := by grind
      omega

theorem s_mono {a b : Nat} (h : a ≤ b) : s a ≤ s b := by
  have hsq : 2 * a * (a + 1) ≤ 2 * b * (b + 1) := by
    have h1 : 2 * a ≤ 2 * b := by omega
    have h2 : a + 1 ≤ b + 1 := by omega
    exact Nat.mul_le_mul h1 h2
  have hle : s a * s a ≤ 2 * a * (a + 1) := Nat.sqrt_le _
  have hlt : 2 * b * (b + 1) < (s b + 1) * (s b + 1) := lt_succ_sqrt' _
  apply Classical.byContradiction
  intro hgt
  have hge : s b + 1 ≤ s a := by omega
  have := Nat.mul_le_mul hge hge; omega

/-- `s(n + 1) - s(n) ∈ {1, 2}` for all `n`. -/
theorem s_step_bounds (n : Nat) : s n + 1 ≤ s (n + 1) ∧ s (n + 1) ≤ s n + 2 := by
  have ⟨h1_lo, h1_hi⟩ := s_spec n
  have ⟨h2_lo, h2_hi⟩ := s_spec (n + 1)
  constructor
  · apply Classical.byContradiction
    intro hlt
    have hle : s (n + 1) ≤ s n := by omega
    have hle2 : s (n + 1) + 1 ≤ s n + 1 := by omega
    -- Actually check `2 * (s n + 1)^2` vs `(2*(n+1)+1)^2`:
    -- Need `(s n + 1) ≤ s (n + 1)`. If `s (n+1) ≤ s n`, then `(2n+3)^2 < 2*(s(n+1)+1)^2 ≤ 2*(s n + 1)^2`.
    -- Compare `2*(s n)^2 < (2n+1)^2` -> `s n ≤ 2n + 1`, so `2*(s n + 1)^2 = 2*(s n)^2 + 4*s n + 2 < (2n+1)^2 + 4*(2n+1) + 2`...
    -- Better: `2*(s n)^2 < (2n+1)^2` and `(2n+3)^2 - (2n+1)^2 = 8n + 8`.
    -- We need `2*(s n + 1)^2 < (2n+3)^2`, i.e., `4*s n + 2 ≤ 8n + 8`, i.e. `s n ≤ 2n + 1`.
    have hs_ub : s n ≤ 2 * n + 1 := by
      apply Classical.byContradiction
      intro hgt
      have hge : 2 * n + 2 ≤ s n := by omega
      have := Nat.mul_le_mul hge hge
      have : (2 * n + 1) * (2 * n + 1) < 2 * ((2 * n + 2) * (2 * n + 2)) := by grind
      omega
    have hsq1 : (s (n + 1) + 1) * (s (n + 1) + 1) ≤ (s n + 1) * (s n + 1) :=
      Nat.mul_le_mul hle2 hle2
    have hgap : 2 * ((s n + 1) * (s n + 1)) ≤ (2 * (n + 1) + 1) * (2 * (n + 1) + 1) := by grind
    omega
  · apply Classical.byContradiction
    intro hgt
    have hge : s n + 3 ≤ s (n + 1) := by omega
    have hsq := Nat.mul_le_mul hge hge
    -- Need `(2n+3)^2 < 2*(s n + 3)^2`? No, we want `2*(s n + 3)^2 > (2n+3)^2`!
    -- Indeed `2*(s n + 1)^2 > (2n+1)^2`, and `2*(s n + 3)^2 - 2*(s n + 1)^2 = 8*s n + 16`.
    -- Since `s n ≥ n` (as `2*n^2 < (2n+1)^2`), `8*s n + 16 ≥ 8n + 16 > 8n + 8 = (2n+3)^2 - (2n+1)^2`!
    have hs_lb : n ≤ s n := by
      apply Classical.byContradiction
      intro hlt
      have hle : s n + 1 ≤ n := by omega
      have := Nat.mul_le_mul hle hle
      have : 2 * (n * n) < (2 * n + 1) * (2 * n + 1) := by grind
      omega
    have hgap : (2 * (n + 1) + 1) * (2 * (n + 1) + 1) < 2 * ((s n + 3) * (s n + 3)) := by grind
    omega

/-- `s(n + 2) ≤ s(n) + 3` for all `n` (so two consecutive jumps of 2 in `s` are impossible!). -/
theorem s_two_step_ub (n : Nat) : s (n + 2) ≤ s n + 3 := by
  have ⟨_, h0_hi⟩ := s_spec n
  have ⟨h2_lo, _⟩ := s_spec (n + 2)
  have hs_lb : n ≤ s n := by
    apply Classical.byContradiction
    intro hlt
    have hle : s n + 1 ≤ n := by omega
    have := Nat.mul_le_mul hle hle
    have : 2 * (n * n) < (2 * n + 1) * (2 * n + 1) := by grind
    omega
  -- Actually `2*(s n + 4)^2 - 2*(s n + 1)^2 = 12*s n + 30`.
  -- Meanwhile `(2n+5)^2 - (2n+1)^2 = 16n + 24`.
  -- We need `12*s n + 30 ≥ 16n + 24`, i.e., `12*s n + 6 ≥ 16n`, i.e., `3*s n + 1 ≥ 4n`!
  -- Since `s n ≈ 1.414 n > (4/3) n`, check `2*(4n)^2 = 32n^2` vs `9*(2n+1)^2 = 36n^2 + 36n + 9`!
  have hs_lb3 : 4 * n ≤ 3 * s n + 1 := by
    apply Classical.byContradiction
    intro hlt
    have hle : 3 * (s n + 1) ≤ 4 * n + 1 := by omega
    have hsq := Nat.mul_le_mul hle hle
    have h1 : 9 * (2 * ((s n + 1) * (s n + 1))) = 2 * ((3 * (s n + 1)) * (3 * (s n + 1))) := by grind
    have h2 : 2 * ((4 * n + 1) * (4 * n + 1)) < 9 * ((2 * n + 1) * (2 * n + 1)) := by grind
    omega
  apply Classical.byContradiction
  intro hgt
  have hge : s n + 4 ≤ s (n + 2) := by omega
  have hsq := Nat.mul_le_mul hge hge
  have h1 : (2 * (n + 2) + 1) * (2 * (n + 2) + 1) = (2 * n + 1) * (2 * n + 1) + 16 * n + 24 := by grind
  have h2 : 2 * ((s n + 4) * (s n + 4)) = 2 * ((s n + 1) * (s n + 1)) + 12 * s n + 30 := by grind
  omega

/-! ### Part 2: Exact Closed Form of OEIS A328987 (Mex Triple A, B, C) -/

/-- Candidate closed forms for the triple `(A, B, C)` of OEIS A328987. -/
def A' (n : Nat) : Nat := n + 1 + s n
def B' (n : Nat) : Nat := n + 2 + s n
def C' (n : Nat) : Nat := 3 * n + 3 + 2 * s n

/-- Exact counting equivalence for `A'`: `A'(n) ≤ N ↔ n < s(N) - N` (for `N ≥ 1`). -/
theorem A'_le_iff {n N : Nat} (_hN : N ≥ 1) : A' n ≤ N ↔ n + 1 + N ≤ s N := by
  unfold A'
  have ⟨hsN_lo, hsN_hi⟩ := s_spec N
  have ⟨hsn_lo, hsn_hi⟩ := s_spec n
  constructor
  · intro hle
    have h1 : s n + 1 ≤ N - n := by omega
    have hsq := Nat.mul_le_mul h1 h1
    have hkey : (n + 1 + N) * (n + 1 + N) < 2 * N * (N + 1) + 1 := by
      have : (2 * n + 1) * (2 * n + 1) < 2 * ((N - n) * (N - n)) := by omega
      have hNm : n ≤ N := by omega
      have hexp : (N - n) * (N - n) + 2 * n * N = N * N + n * n := sq_sub_add hNm
      grind
    have hlt2 : 2 * N * (N + 1) < (s N + 1) * (s N + 1) := lt_succ_sqrt' _
    apply Classical.byContradiction
    intro hgt
    have hge : s N + 1 ≤ n + 1 + N := by omega
    have := Nat.mul_le_mul hge hge
    omega
  · intro hle
    have hsn_N : (n + 1 + N) * (n + 1 + N) ≤ 2 * N * (N + 1) := by
      have h1 : s N * s N ≤ 2 * N * (N + 1) := Nat.sqrt_le _
      have h2 := Nat.mul_le_mul hle hle
      omega
    have hN_ge : n + 1 ≤ N := by
      apply Classical.byContradiction
      intro hlt
      have hge : N + 1 ≤ n + 1 := by omega
      have : (2 * N + 1) * (2 * N + 1) ≤ (n + 1 + N) * (n + 1 + N) := by
        have h1 : 2 * N + 1 ≤ n + 1 + N := by omega
        exact Nat.mul_le_mul h1 h1
      have : 2 * N * (N + 1) < (2 * N + 1) * (2 * N + 1) := by grind
      omega
    -- Show `s n ≤ N - n - 1` by contradiction: if `N - n ≤ s n`, then `2*(N - n)^2 < (2n+1)^2`
    apply Classical.byContradiction
    intro hgt
    have hge : N - n ≤ s n := by omega
    have hsq := Nat.mul_le_mul hge hge
    have hNm : n ≤ N := by omega
    have hexp : (N - n) * (N - n) + 2 * n * N = N * N + n * n := sq_sub_add hNm
    grind

theorem B'_le_iff {n N : Nat} (hN : N ≥ 1) :
    B' n ≤ N ↔ (N ≥ 2 ∧ n + N ≤ s (N - 1)) := by
  unfold B'
  constructor
  · intro hle
    have hN2 : N ≥ 2 := by omega
    have hA : A' n ≤ N - 1 := by unfold A'; omega
    have h := (A'_le_iff (by omega : N - 1 ≥ 1)).1 hA
    exact ⟨hN2, by omega⟩
  · rintro ⟨hN2, hle⟩
    have h := (A'_le_iff (by omega : N - 1 ≥ 1)).2 (by omega : n + 1 + (N - 1) ≤ s (N - 1))
    unfold A' at h
    omega

/-- Exact values of `s` at `C'(n)`, `C'(n) - 1`, and `C'(n) - 2`. -/
theorem s_C'_values (n : Nat) :
    s (C' n) = 4 * n + 4 + 3 * s n ∧
    s (C' n - 1) = 4 * n + 3 + 3 * s n ∧
    s (C' n - 2) = 4 * n + 2 + 3 * s n := by
  have ⟨hlo, hhi⟩ := s_spec n
  unfold C'
  refine ⟨?_, ?_, ?_⟩
  · apply s_eq_of_bounds <;> grind
  · have hsub : 3 * n + 3 + 2 * s n - 1 = 3 * n + 2 + 2 * s n := by omega
    rw [hsub]
    apply s_eq_of_bounds <;> grind
  · have hsub : 3 * n + 3 + 2 * s n - 2 = 3 * n + 1 + 2 * s n := by omega
    rw [hsub]
    apply s_eq_of_bounds <;> grind

/-- `N ∈ A'` iff `s(N) - s(N - 1) = 2` (for `N ≥ 1`). -/
theorem mem_A'_iff {N : Nat} (hN : N ≥ 1) :
    (∃ n : Nat, A' n = N) ↔ s N = s (N - 1) + 2 := by
  have hstep := s_step_bounds (N - 1)
  have hN1 : (N - 1) + 1 = N := by omega
  rw [hN1] at hstep
  constructor
  · rintro ⟨n, rfl⟩
    have hle := (A'_le_iff hN).1 (Nat.le_refl _)
    by_cases hN2 : A' n = 1
    · rw [hN2]; simp only [Nat.sub_self]
      have hs1 : s 1 = 2 := by apply s_eq_of_bounds <;> omega
      have hs0 : s 0 = 0 := by apply s_eq_of_bounds <;> omega
      omega
    · have hlt : ¬ (A' n ≤ A' n - 1) := by omega
      have hnot := mt (A'_le_iff (by omega : A' n - 1 ≥ 1)).2 hlt
      omega
  · intro h2
    -- Take `n = s N - N - 1`
    have hsN_gt : s N ≥ N + 1 := by
      have : s (N - 1) ≥ N - 1 := by
        apply Classical.byContradiction
        intro hlt
        have hle : s (N - 1) + 1 ≤ N - 1 := by omega
        have := Nat.mul_le_mul hle hle
        have ⟨_, hhi⟩ := s_spec (N - 1)
        have : 2 * ((N - 1) * (N - 1)) < (2 * (N - 1) + 1) * (2 * (N - 1) + 1) := by grind
        omega
      omega
    refine ⟨s N - N - 1, ?_⟩
    have hle : A' (s N - N - 1) ≤ N := (A'_le_iff hN).2 (by omega)
    by_cases hN2 : N = 1
    · subst hN2
      have hs1 : s 1 = 2 := by apply s_eq_of_bounds <;> omega
      have hs0 : s 0 = 0 := by apply s_eq_of_bounds <;> omega
      rw [hs1]; unfold A'; simp only [Nat.reduceSub]; rw [hs0]
    · have hnot : ¬ (A' (s N - N - 1) ≤ N - 1) := by
        intro hle'
        have := (A'_le_iff (by omega : N - 1 ≥ 1)).1 hle'
        omega
      omega

theorem mem_B'_iff {N : Nat} (hN : N ≥ 1) :
    (∃ n : Nat, B' n = N) ↔ (N ≥ 2 ∧ s (N - 1) = s (N - 2) + 2) := by
  constructor
  · rintro ⟨n, rfl⟩
    have hN2 : B' n ≥ 2 := by unfold B'; omega
    have hA : A' n = B' n - 1 := by unfold A' B'; omega
    have h := (mem_A'_iff (by omega : B' n - 1 ≥ 1)).1 ⟨n, hA⟩
    exact ⟨hN2, by rw [show B' n - 1 - 1 = B' n - 2 by omega] at h; exact h⟩
  · rintro ⟨hN2, h2⟩
    have h := (mem_A'_iff (by omega : N - 1 ≥ 1)).2 (by rw [show N - 1 - 1 = N - 2 by omega]; exact h2)
    rcases h with ⟨n, hn⟩
    exact ⟨n, by unfold B'; unfold A' at hn; omega⟩

/-- `A'` and `B'` are disjoint! -/
theorem A'_B'_disjoint {n1 n2 : Nat} : A' n1 ≠ B' n2 := by
  intro heq
  have hN : A' n1 ≥ 1 := by unfold A'; omega
  have h1 := (mem_A'_iff hN).1 ⟨n1, rfl⟩
  have ⟨hN2, h2⟩ := (mem_B'_iff hN).1 ⟨n2, heq.symm⟩
  have htwo := s_two_step_ub (A' n1 - 2)
  have heq1 : (A' n1 - 2) + 2 = A' n1 := by omega
  rw [heq1] at htwo
  omega

/-- `C'(n)` lies outside `A' ∪ B'`. -/
theorem C'_not_in_A' (n k : Nat) : A' k ≠ C' n := by
  intro heq
  have hN : C' n ≥ 3 := by unfold C'; omega
  have h1 := (mem_A'_iff (by omega : C' n ≥ 1)).1 ⟨k, heq⟩
  have ⟨h0, h1', _⟩ := s_C'_values n
  omega

theorem C'_not_in_B' (n k : Nat) : B' k ≠ C' n := by
  intro heq
  have hN : C' n ≥ 3 := by unfold C'; omega
  have ⟨_, h2⟩ := (mem_B'_iff (by omega : C' n ≥ 1)).1 ⟨k, heq⟩
  have ⟨_, h1', h2'⟩ := s_C'_values n
  omega

theorem A'_strict_mono {a b : Nat} (h : a < b) : A' a < A' b := by
  unfold A'; have := s_mono (Nat.le_of_lt h); omega

theorem B'_strict_mono {a b : Nat} (h : a < b) : B' a < B' b := by
  unfold B'; have := s_mono (Nat.le_of_lt h); omega

theorem C'_strict_mono {a b : Nat} (h : a < b) : C' a < C' b := by
  unfold C'; have := s_mono (Nat.le_of_lt h); omega

/-- Count of elements of `N_{≥ 1} \ (A' ∪ B')` in `{1, ..., N}` is `3*N - 1 - s(N) - s(N - 1)` for `N ≥ 1`. -/
def countCompAB (N : Nat) : Nat :=
  if N = 0 then 0 else 3 * N - 1 - s N - s (N - 1)

theorem countCompAB_step {N : Nat} (hN : N ≥ 1) :
    ((∃ k, A' k = N) ∨ (∃ k, B' k = N)) ∧ countCompAB N = countCompAB (N - 1) ∨
    (¬ (∃ k, A' k = N) ∧ ¬ (∃ k, B' k = N)) ∧ countCompAB N = countCompAB (N - 1) + 1 := by
  have hstep := s_step_bounds (N - 1)
  have hN1 : (N - 1) + 1 = N := by omega
  rw [hN1] at hstep
  by_cases hN_eq1 : N = 1
  · subst hN_eq1
    left
    have hs0 : s 0 = 0 := by apply s_eq_of_bounds <;> omega
    have hs1 : s 1 = 2 := by apply s_eq_of_bounds <;> omega
    have hA0 : A' 0 = 1 := by unfold A'; omega
    refine ⟨Or.inl ⟨0, hA0⟩, ?_⟩
    unfold countCompAB
    simp [hs1, hs0]
  · have hN2 : N ≥ 2 := by omega
    have hstep2 := s_step_bounds (N - 2)
    have hN2' : (N - 2) + 1 = N - 1 := by omega
    rw [hN2'] at hstep2
    have htwo := s_two_step_ub (N - 2)
    have hN2'' : (N - 2) + 2 = N := by omega
    rw [hN2''] at htwo
    have hs_ub1 : s N + s (N - 1) ≤ 3 * N - 1 := by
      -- Since `s N ≤ 2*N`? Wait: `2*(s N)^2 < (2N+1)^2` and `2*(s(N-1))^2 < (2N-1)^2`,
      -- Actually `s N + s (N - 1) ≤ 3*N - 1` holds for all `N ≥ 1`:
      -- `(3/2)*N` vs `1.414*N`: `2*(3N)^2 = 18N^2` vs `4*(2N+1)^2 = 16N^2 + 16N + 4`.
      -- Better: `s k ≤ (3*k + 1) / 2`? Wait: for `k = 1`, `s 1 = 2 ≤ 2`; `k = 2`, `s 2 = 3 ≤ 3`.
      -- Check `2 * s k ≤ 3 * k + 1` for all `k`?
      -- `(3k + 2)^2 * 2 = 18k^2 + 24k + 8 > 4*(2k+1)^2 = 16k^2 + 16k + 4`! YES!
      have hub : ∀ k : Nat, 2 * s k ≤ 3 * k + 1 := by
        intro k
        apply Classical.byContradiction
        intro hgt
        have hge : 3 * k + 2 ≤ 2 * s k := by omega
        have hsq := Nat.mul_le_mul hge hge
        have ⟨hlo, _⟩ := s_spec k
        have : 4 * (2 * (s k * s k)) < 4 * ((2 * k + 1) * (2 * k + 1)) := by omega
        grind
      have h1 := hub N
      have h2 := hub (N - 1)
      omega
    have hs_ub2 : s (N - 1) + s (N - 2) ≤ 3 * (N - 1) - 1 := by
      have hub : ∀ k : Nat, 2 * s k ≤ 3 * k + 1 := by
        intro k
        apply Classical.byContradiction
        intro hgt
        have hge : 3 * k + 2 ≤ 2 * s k := by omega
        have hsq := Nat.mul_le_mul hge hge
        have ⟨hlo, _⟩ := s_spec k
        have : 4 * (2 * (s k * s k)) < 4 * ((2 * k + 1) * (2 * k + 1)) := by omega
        grind
      have h1 := hub (N - 1)
      have h2 := hub (N - 2)
      omega
    by_cases hA : s N = s (N - 1) + 2
    · left
      refine ⟨Or.inl ((mem_A'_iff hN).2 hA), ?_⟩
      unfold countCompAB
      have hne0 : N ≠ 0 := by omega
      have hne1 : N - 1 ≠ 0 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      have hsub : N - 1 - 1 = N - 2 := by omega
      rw [hsub]
      omega
    · by_cases hB : s (N - 1) = s (N - 2) + 2
      · left
        refine ⟨Or.inr ((mem_B'_iff hN).2 ⟨hN2, hB⟩), ?_⟩
        unfold countCompAB
        have hne0 : N ≠ 0 := by omega
        have hne1 : N - 1 ≠ 0 := by omega
        simp only [hne0, hne1, ↓reduceIte]
        have hsub : N - 1 - 1 = N - 2 := by omega
        rw [hsub]
        omega
      · right
        refine ⟨⟨fun h => hA ((mem_A'_iff hN).1 h), fun h => hB ((mem_B'_iff hN).1 h).2⟩, ?_⟩
        unfold countCompAB
        have hne0 : N ≠ 0 := by omega
        have hne1 : N - 1 ≠ 0 := by omega
        simp only [hne0, hne1, ↓reduceIte]
        have hsub : N - 1 - 1 = N - 2 := by omega
        rw [hsub]
        omega

theorem countCompAB_mono {a b : Nat} (h : a ≤ b) : countCompAB a ≤ countCompAB b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [Nat.succ_eq_add_one]
    rcases countCompAB_step (by omega : m + 1 ≥ 1) with ⟨_, heq⟩ | ⟨_, heq⟩
    · rw [show m + 1 - 1 = m by omega] at heq; omega
    · rw [show m + 1 - 1 = m by omega] at heq; omega

theorem countCompAB_C' (n : Nat) : countCompAB (C' n) = n + 1 := by
  unfold countCompAB
  have hpos : C' n ≠ 0 := by unfold C'; omega
  simp only [hpos, ↓reduceIte]
  have ⟨h0, h1, _⟩ := s_C'_values n
  rw [h0, h1]
  unfold C'
  omega

/-- Every positive integer `N ≥ 1` belongs to `A'`, `B'`, or `C'`. -/
theorem partition_A'_B'_C' {N : Nat} (hN : N ≥ 1) :
    (∃ n, A' n = N) ∨ (∃ n, B' n = N) ∨ (∃ n, C' n = N) := by
  rcases countCompAB_step hN with ⟨hAB, _⟩ | ⟨⟨hnotA, hnotB⟩, hstep⟩
  · rcases hAB with hA | hB
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
  · right; right
    -- `countCompAB N ≥ 1` and strictly jumped from `N - 1` to `N`!
    -- Let `n = countCompAB N - 1`. Then `countCompAB (C' n) = n + 1 = countCompAB N`.
    let n := countCompAB N - 1
    have hcnt_pos : countCompAB N ≥ 1 := by omega
    have hcnt_Cn : countCompAB (C' n) = countCompAB N := by
      rw [countCompAB_C']; omega
    refine ⟨n, ?_⟩
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- `C' n < N`, so `C' n ≤ N - 1`, hence `countCompAB (C' n) ≤ countCompAB (N - 1) = countCompAB N - 1`, contradiction!
      have := countCompAB_mono (by omega : C' n ≤ N - 1)
      omega
    · -- `N < C' n`, so `N ≤ C' n - 1`, hence `countCompAB N ≤ countCompAB (C' n - 1)`.
      -- But `C' n ∉ A' ∪ B'`, so `countCompAB (C' n) = countCompAB (C' n - 1) + 1`, contradiction!
      have hCn_ge : C' n ≥ 1 := by unfold C'; omega
      rcases countCompAB_step hCn_ge with ⟨hAB, _⟩ | ⟨_, hCn_step⟩
      · rcases hAB with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact C'_not_in_A' n k hk
        · exact C'_not_in_B' n k hk
      · have := countCompAB_mono (by omega : N ≤ C' n - 1)
        omega

/-- Exact published mex definition of OEIS A328987 triple `(A, B, C)`. -/
def inPrev (A B C : Nat → Nat) (n x : Nat) : Prop :=
  ∃ i < n, x = A i ∨ x = B i ∨ x = C i

def isA328987Triple (A B C : Nat → Nat) : Prop :=
  A 0 = 1 ∧ B 0 = 2 ∧ C 0 = 3 ∧
  (∀ n : Nat, n ≥ 1 →
    A n ≥ 1 ∧ ¬ inPrev A B C n (A n) ∧
    (∀ x : Nat, 1 ≤ x → x < A n → inPrev A B C n x) ∧
    B n ≥ 1 ∧ ¬ inPrev A B C n (B n) ∧ B n ≠ A n ∧
    (∀ x : Nat, 1 ≤ x → x < B n → inPrev A B C n x ∨ x = A n) ∧
    C n = n + A n + B n)

theorem A'_B'_C'_is_A328987Triple : isA328987Triple A' B' C' := by
  have hs0 : s 0 = 0 := by apply s_eq_of_bounds <;> omega
  refine ⟨by unfold A'; omega, by unfold B'; omega, by unfold C'; omega, ?_⟩
  intro n hn
  have hA_pos : A' n ≥ 1 := by unfold A'; omega
  have hB_pos : B' n ≥ 1 := by unfold B'; omega
  have hA_not : ¬ inPrev A' B' C' n (A' n) := by
    rintro ⟨i, hi, hA | hB | hC⟩
    · have := A'_strict_mono hi; omega
    · exact A'_B'_disjoint hB
    · exact C'_not_in_A' i n hC
  have hA_min : ∀ x : Nat, 1 ≤ x → x < A' n → inPrev A' B' C' n x := by
    intro x hx1 hxlt
    rcases partition_A'_B'_C' hx1 with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i < n := by
        apply Classical.byContradiction
        intro hge
        have hle : A' n ≤ A' i := by
          rcases Nat.eq_or_lt_of_le (by omega : n ≤ i) with rfl | hlt
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (A'_strict_mono hlt)
        omega
      exact ⟨i, hi, Or.inl rfl⟩
    · have hi : i < n := by
        apply Classical.byContradiction
        intro hge
        have hle : A' n < B' i := by
          unfold A' B'
          have := s_mono (by omega : n ≤ i); omega
        omega
      exact ⟨i, hi, Or.inr (Or.inl rfl)⟩
    · have hi : i < n := by
        apply Classical.byContradiction
        intro hge
        have hle : A' n < C' i := by
          unfold A' C'
          have := s_mono (by omega : n ≤ i); omega
        omega
      exact ⟨i, hi, Or.inr (Or.inr rfl)⟩
  have hB_not : ¬ inPrev A' B' C' n (B' n) := by
    rintro ⟨i, hi, hA | hB | hC⟩
    · exact A'_B'_disjoint hA.symm
    · have := B'_strict_mono hi; omega
    · exact C'_not_in_B' i n hC
  have hB_ne : B' n ≠ A' n := by unfold A' B'; omega
  have hB_min : ∀ x : Nat, 1 ≤ x → x < B' n → inPrev A' B' C' n x ∨ x = A' n := by
    intro x hx1 hxlt
    have hBA : B' n = A' n + 1 := by unfold A' B'; omega
    by_cases hxe : x = A' n
    · exact Or.inr hxe
    · exact Or.inl (hA_min x hx1 (by omega))
  have hC_eq : C' n = n + A' n + B' n := by unfold A' B' C'; omega
  exact ⟨hA_pos, hA_not, hA_min, hB_pos, hB_not, hB_ne, hB_min, hC_eq⟩

/-- Uniqueness of the OEIS A328987 triple `(A, B, C)`. -/
theorem a328987_triple_unique {A1 B1 C1 A2 B2 C2 : Nat → Nat}
    (h1 : isA328987Triple A1 B1 C1) (h2 : isA328987Triple A2 B2 C2) :
    ∀ n : Nat, A1 n = A2 n ∧ B1 n = B2 n ∧ C1 n = C2 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans h2.2.2.1.symm⟩
    | succ m =>
      have hprev_eq : ∀ x, inPrev A1 B1 C1 (m + 1) x ↔ inPrev A2 B2 C2 (m + 1) x := by
        intro x
        constructor
        · rintro ⟨i, hi, h⟩
          rcases ih i hi with ⟨hA, hB, hC⟩
          refine ⟨i, hi, ?_⟩
          rcases h with rfl | rfl | rfl
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr hC)
        · rintro ⟨i, hi, h⟩
          rcases ih i hi with ⟨hA, hB, hC⟩
          refine ⟨i, hi, ?_⟩
          rcases h with rfl | rfl | rfl
          · exact Or.inl hA.symm
          · exact Or.inr (Or.inl hB.symm)
          · exact Or.inr (Or.inr hC.symm)
      rcases h1.2.2.2 (m + 1) (by omega) with ⟨hA1_pos, hA1_not, hA1_min, hB1_pos, hB1_not, hB1_ne, hB1_min, hC1_eq⟩
      rcases h2.2.2.2 (m + 1) (by omega) with ⟨hA2_pos, hA2_not, hA2_min, hB2_pos, hB2_not, hB2_ne, hB2_min, hC2_eq⟩
      have hA : A1 (m + 1) = A2 (m + 1) := by
        apply Classical.byContradiction
        intro hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hA1_not ((hprev_eq _).2 (hA2_min _ hA1_pos hlt))
        · exact hA2_not ((hprev_eq _).1 (hA1_min _ hA2_pos hgt))
      have hB : B1 (m + 1) = B2 (m + 1) := by
        apply Classical.byContradiction
        intro hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · rcases hB2_min _ hB1_pos hlt with hp | heq
          · exact hB1_not ((hprev_eq _).2 hp)
          · exact hB1_ne (heq.trans hA.symm)
        · rcases hB1_min _ hB2_pos hgt with hp | heq
          · exact hB2_not ((hprev_eq _).1 hp)
          · exact hB2_ne (heq.trans hA)
      have hC : C1 (m + 1) = C2 (m + 1) := by
        rw [hC1_eq, hC2_eq, hA, hB]
      exact ⟨hA, hB, hC⟩

/-- **Theorem (Exact Closed Form of OEIS A328987)**:
    Every triple `(A, B, C)` satisfying the OEIS A328987 mex definition obeys
    `A(n) = n + 1 + s(n)`, `B(n) = n + 2 + s(n)`, `C(n) = 3*n + 3 + 2*s(n)`. -/
theorem a328987_closed_form {A B C : Nat → Nat} (h : isA328987Triple A B C) (n : Nat) :
    A n = n + 1 + s n ∧ B n = n + 2 + s n ∧ C n = 3 * n + 3 + 2 * s n :=
  a328987_triple_unique h A'_B'_C'_is_A328987Triple n

/-! ### Part 3: Partition `Z_{≥ 1} = A083051 ⊔ A184119 ⊔ S3` and Proof of OEIS A367467 & A367832 -/

/-- `U(m) = A083051(m) = 2*m + 1 + floor(m*sqrt(2))` (offset 0). -/
def U (m : Nat) : Nat := 2 * m + 1 + f2 m

/-- `W(k) = A087057(k) = 1 + floor(k*sqrt(2))` (`k ≥ 1`). -/
def W (k : Nat) : Nat := 1 + f2 k

/-- `X184(m) = A184119(m + 1) = 2*m + 2 + s(m)` (offset 0). -/
def X184 (m : Nat) : Nat := 2 * m + 2 + s m

/-- `S3(j) = W(j) + j = j + 1 + floor(j*sqrt(2))` (`j ≥ 1`). -/
def S3 (j : Nat) : Nat := j + 1 + f2 j

theorem W_le_iff {k N : Nat} (hk : k ≥ 1) (hN : N ≥ 1) : W k ≤ N ↔ k ≤ d2 N := by
  unfold W
  have ⟨hfk_lo, hfk_hi⟩ := f2_spec hk
  have ⟨hdN_lo, hdN_hi⟩ := d2_spec hN
  constructor
  · intro hle
    have h1 : f2 k + 1 ≤ N := by omega
    have hsq := Nat.mul_le_mul h1 h1
    have h2 : 2 * (k * k) < N * N := by omega
    apply Classical.byContradiction
    intro hgt
    have hge : d2 N + 1 ≤ k := by omega
    have := Nat.mul_le_mul hge hge
    omega
  · intro hle
    have hsq := Nat.mul_le_mul hle hle
    have h2 : 2 * (k * k) < N * N := by omega
    apply Classical.byContradiction
    intro hgt
    have hge : N ≤ f2 k := by omega
    have := Nat.mul_le_mul hge hge
    omega

theorem U_le_iff {m N : Nat} (hN : N ≥ 1) : U m ≤ N ↔ m + d2 N < N := by
  unfold U
  have ⟨hdN_lo, hdN_hi⟩ := d2_spec hN
  by_cases hm0 : m = 0
  · subst hm0
    have hf0 : f2 0 = 0 := by apply f2_eq_of_bounds <;> omega
    have hd_lt : d2 N < N := by
      apply Classical.byContradiction
      intro hge
      have : N ≤ d2 N := by omega
      have := Nat.mul_le_mul this this
      omega
    rw [hf0]; omega
  · have hm : m ≥ 1 := by omega
    have ⟨hfm_lo, hfm_hi⟩ := f2_spec hm
    constructor
    · intro hle
      have h1 : f2 m + 1 ≤ N - 2 * m := by omega
      have hsq := Nat.mul_le_mul h1 h1
      have h2m : 2 * m ≤ N := by omega
      have hexp : (N - 2 * m) * (N - 2 * m) + 4 * m * N = N * N + 4 * (m * m) := by have h := sq_sub_add (by omega : 2 * m ≤ N); grind
      have hNm : m ≤ N := by omega
      have hexp2 : (N - m) * (N - m) + 2 * m * N = N * N + m * m := sq_sub_add (by omega : m ≤ N)
      have hkey : N * N < 2 * ((N - m) * (N - m)) := by grind
      apply Classical.byContradiction
      intro hge
      have hle2 : N - m ≤ d2 N := by omega
      have := Nat.mul_le_mul hle2 hle2
      omega
    · intro hlt
      have hge : d2 N + 1 ≤ N - m := by omega
      have hsq := Nat.mul_le_mul hge hge
      have hkey : N * N < 2 * ((N - m) * (N - m)) := by omega
      have h2m : 2 * m < N := by
        apply Classical.byContradiction
        intro hge2
        have : N - m ≤ m := by omega
        have := Nat.mul_le_mul this this
        -- Actually if `N ≤ 2*m`, then `2*(N-m)^2 ≤ 2*(N/2)^2`... wait: `2*m ≥ N` implies `N - m ≤ N / 2`, so `2*(N-m)^2 ≤ N^2 / 2 < N^2`!
        have hhalf : 2 * (N - m) ≤ N := by omega
        have := Nat.mul_le_mul hhalf hhalf
        grind
      apply Classical.byContradiction
      intro hgt
      have hge2 : N - 2 * m ≤ f2 m := by omega
      have hsq2 := Nat.mul_le_mul hge2 hge2
      have hexp : (N - 2 * m) * (N - 2 * m) + 4 * m * N = N * N + 4 * (m * m) := by have h := sq_sub_add (by omega : 2 * m ≤ N); grind
      have hexp2 : (N - m) * (N - m) + 2 * m * N = N * N + m * m := sq_sub_add (by omega : m ≤ N)
      grind

theorem S3_le_iff {j N : Nat} (hj : j ≥ 1) (hN : N ≥ 1) : S3 j ≤ N ↔ j + N ≤ f2 N := by
  unfold S3
  have ⟨hfj_lo, hfj_hi⟩ := f2_spec hj
  have ⟨hfN_lo, hfN_hi⟩ := f2_spec hN
  constructor
  · intro hle
    have h1 : f2 j + 1 ≤ N - j := by omega
    have hsq := Nat.mul_le_mul h1 h1
    have hjN : j ≤ N := by omega
    have hexp : (N - j) * (N - j) + 2 * j * N = N * N + j * j := sq_sub_add (by omega : j ≤ N)
    have hkey : (j + N) * (j + N) < 2 * (N * N) := by grind
    apply Classical.byContradiction
    intro hgt
    have hge : f2 N + 1 ≤ j + N := by omega
    have := Nat.mul_le_mul hge hge
    omega
  · intro hle
    have hsq := Nat.mul_le_mul hle hle
    have hkey : (j + N) * (j + N) < 2 * (N * N) := by omega
    have hjN : j < N := by
      apply Classical.byContradiction
      intro hge
      have h1 : 2 * N ≤ j + N := by omega
      have := Nat.mul_le_mul h1 h1
      grind
    apply Classical.byContradiction
    intro hgt
    have hge : N - j ≤ f2 j := by omega
    have hsq2 := Nat.mul_le_mul hge hge
    have hexp : (N - j) * (N - j) + 2 * j * N = N * N + j * j := sq_sub_add (by omega : j ≤ N)
    grind

/-- Exact partition of `N_{≥ 1}` into `U` (`A083051`) and `W` (`A087057`). -/
theorem mem_W_iff {N : Nat} (hN : N ≥ 1) :
    (∃ k : Nat, k ≥ 1 ∧ W k = N) ↔ d2 N = d2 (N - 1) + 1 := by
  have hd_step : d2 N ≤ d2 (N - 1) + 1 := d2_step_ub hN
  have hd_mono : d2 (N - 1) ≤ d2 N := d2_mono (by omega)
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hle := (W_le_iff hk hN).1 (Nat.le_refl _)
    by_cases hW1 : W k = 1
    · exfalso; unfold W at hW1
      have := f2_pos hk
      omega
    · have hnot : ¬ (W k ≤ W k - 1) := by omega
      have := mt (W_le_iff hk (by omega : W k - 1 ≥ 1)).2 hnot
      omega
  · intro h1
    have hd_pos : d2 N ≥ 1 := by omega
    refine ⟨d2 N, hd_pos, ?_⟩
    have hle := (W_le_iff hd_pos hN).2 (Nat.le_refl _)
    by_cases hN1 : N = 1
    · subst hN1
      have : d2 1 = 0 := by apply d2_eq_of_bounds <;> omega
      omega
    · have hnot : ¬ (W (d2 N) ≤ N - 1) := by
        intro hle'
        have := (W_le_iff hd_pos (by omega : N - 1 ≥ 1)).1 hle'
        omega
      omega

theorem mem_U_iff {N : Nat} (hN : N ≥ 1) :
    (∃ m : Nat, U m = N) ↔ d2 N = d2 (N - 1) := by
  have hd_mono : d2 (N - 1) ≤ d2 N := d2_mono (by omega)
  constructor
  · rintro ⟨m, rfl⟩
    have hle := (U_le_iff hN).1 (Nat.le_refl _)
    by_cases hU1 : U m = 1
    · rw [hU1]; simp only [Nat.sub_self]
      have h1 : d2 1 = 0 := by apply d2_eq_of_bounds <;> omega
      have h0 : d2 0 = 0 := by apply d2_eq_of_bounds <;> omega
      omega
    · have hnot : ¬ (U m ≤ U m - 1) := by omega
      have := mt (U_le_iff (by omega : U m - 1 ≥ 1)).2 hnot
      omega
  · intro heq
    have hd_lt : d2 N < N := by
      have ⟨hlo, _⟩ := d2_spec hN
      apply Classical.byContradiction; intro hge
      have h1 : N ≤ d2 N := by omega
      have := Nat.mul_le_mul h1 h1; omega
    refine ⟨N - 1 - d2 N, ?_⟩
    have hle : U (N - 1 - d2 N) ≤ N := (@U_le_iff (N - 1 - d2 N) N hN).2 (by omega)
    by_cases hN1 : N = 1
    · subst hN1
      have hd1 : d2 1 = 0 := by apply d2_eq_of_bounds <;> omega
      have hf0 : f2 0 = 0 := by apply f2_eq_of_bounds <;> omega
      rw [hd1]; simp only [Nat.sub_self]; unfold U; rw [hf0]
    · have hnot : ¬ (U (N - 1 - d2 N) ≤ N - 1) := by
        intro hle'
        have := (U_le_iff (by omega : N - 1 ≥ 1)).1 hle'
        omega
      omega

/-- Exact partition: every `N ≥ 1` is in `U` OR `W`, and never both. -/
theorem partition_U_W {N : Nat} (hN : N ≥ 1) :
    (∃ m : Nat, U m = N) ↔ ¬ (∃ k : Nat, k ≥ 1 ∧ W k = N) := by
  rw [mem_U_iff hN, mem_W_iff hN]
  have hd_mono : d2 (N - 1) ≤ d2 N := d2_mono (by omega)
  have hd_step : d2 N ≤ d2 (N - 1) + 1 := d2_step_ub hN
  omega

/-- For `n = W k` (`k ≥ 1`), `d2 (W k) = k`. -/
theorem d2_W {k : Nat} (hk : k ≥ 1) : d2 (W k) = k := by
  have ⟨hlo, hhi⟩ := f2_spec hk
  unfold W
  rw [show 1 + f2 k = f2 k + 1 by omega]
  apply d2_eq_of_bounds
  · omega
  · -- Need `(f2 k + 1)^2 < 2 * (k + 1)^2`
    -- Since `f2 k ≤ 2*k` (as `(2k+1)^2 > 2k^2`), `2*(k+1)^2 - (f2 k + 1)^2 = 2k^2 + 4k + 2 - (f2 k)^2 - 2*f2 k - 1 > 4k + 1 - 2*f2 k > 0`!
    have hfk_ub : f2 k ≤ 2 * k := by
      apply Classical.byContradiction
      intro hgt
      have hge : 2 * k + 1 ≤ f2 k := by omega
      have := Nat.mul_le_mul hge hge; grind
    grind

/-- Exact `d2` and `f2` values at `X184 m = A184119(m + 1) = 2*m + 2 + s m`. -/
theorem X184_sqrt_values (m : Nat) :
    d2 (X184 m) = m + 1 + s m ∧
    d2 (X184 m - 1) = m + s m ∧
    f2 (X184 m) = 2 * m + 2 + 2 * s m ∧
    f2 (X184 m - 1) = 2 * m + 1 + 2 * s m := by
  have ⟨hlo, hhi⟩ := s_spec m
  unfold X184
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply d2_eq_of_bounds <;> grind
  · rw [show 2 * m + 2 + s m - 1 = 2 * m + 1 + s m by omega]
    apply d2_eq_of_bounds <;> grind
  · apply f2_eq_of_bounds <;> grind
  · rw [show 2 * m + 2 + s m - 1 = 2 * m + 1 + s m by omega]
    apply f2_eq_of_bounds <;> grind

/-- `S3 j = W j + j` always lies in `W` (never in `U`). -/
theorem S3_in_W {j : Nat} (hj : j ≥ 1) : ∃ k : Nat, k ≥ 1 ∧ W k = S3 j := by
  have hS3_pos : S3 j ≥ 2 := by
    unfold S3
    have := f2_pos hj
    omega
  rw [mem_W_iff (by omega : S3 j ≥ 1)]
  -- Show `d2 (S3 j) = d2 (S3 j - 1) + 1`, equivalently `∃ k ≥ 1, 2*k^2 > (S3 j - 1)^2 ∧ 2*k^2 < (S3 j)^2`.
  -- Wait: `S3 j = j + 1 + f2 j`, so `S3 j - 1 = j + f2 j`!
  -- Check `k = j + d2 j`? No, check `2 * (d2 (S3 j - 1) + 1)^2 < (S3 j)^2` directly!
  -- Actually `S3 j = j + 1 + f2 j`. By `f2_spec`, `f2 j < j*sqrt(2) < f2 j + 1`.
  -- What is `(j + f2 j)^2` vs `2 * k^2` vs `(j + 1 + f2 j)^2`?
  -- Notice `S3 j = W j + j`, so `S3 j / sqrt(2) = j/sqrt(2) + (f2 j + 1)/sqrt(2)`.
  -- Even simpler: by `partition_U_W`, it suffices to show `S3 j ∉ U`!
  -- If `U m = S3 j`, then `2*m + 1 + f2 m = j + 1 + f2 j`, so `2*m + f2 m = j + f2 j`.
  -- Wait: `m = 0` gives `0 = j + f2 j ≥ 2`, impossible!
  -- For `m ≥ 1`: `2*m + f2 m = j + f2 j` means `(2+sqrt(2))*m` and `(1+sqrt(2))*j` have the same floor!
  -- Divide by `1 + sqrt(2)`: `m * sqrt(2)` and `j`!
  -- Specifically, `2*m + f2 m = j + f2 j` implies `j - m = m + f2 m - f2 j`...
  -- Let's check: `d2 (S3 j - 1) < d2 (S3 j)`! We know `d2 (S3 j - 1) ≤ d2 (S3 j) ≤ d2 (S3 j - 1) + 1`.
  -- Actually we ALREADY have `partition_U_W`, so showing `∀ m, U m ≠ S3 j` is literally 5 lines!
  have hnotU : ¬ (∃ m : Nat, U m = S3 j) := by
    rintro ⟨m, hm⟩
    unfold U S3 at hm
    by_cases hm0 : m = 0
    · subst hm0
      have : f2 0 = 0 := by apply f2_eq_of_bounds <;> omega
      omega
    · have hm1 : m ≥ 1 := by omega
      have ⟨hfm_lo, hfm_hi⟩ := f2_spec hm1
      have ⟨hfj_lo, hfj_hi⟩ := f2_spec hj
      -- `2*m + f2 m = j + f2 j`!
      -- Notice `f2 j = 2*m - j + f2 m`, so `f2 j - f2 m = 2*m - j` (or `f2 m - f2 j = j - 2*m`).
      -- Better: `2*(j - m) = j + (j - 2*m)`? No: `2*m + f2 m = j + f2 j` means
      -- `(f2 m + 2*m)^2` vs `(f2 j + j)^2` — wait:
      -- Since `f2 m < m*sqrt(2) < f2 m + 1` and `f2 j < j*sqrt(2) < f2 j + 1`:
      -- `f2 m + 2*m < m*(2 + sqrt(2)) < f2 m + 2*m + 1`
      -- `f2 j + j < j*(1 + sqrt(2)) < f2 j + j + 1`
      -- Subtract: `|m*(2+sqrt(2)) - j*(1+sqrt(2))| < 1`!
      -- Divide by `(1 + sqrt(2))`: `|m*sqrt(2) - j| < sqrt(2) - 1 < 1/2`?
      -- WAIT A SECOND! `|m*sqrt(2) - j|` CAN be `< sqrt(2) - 1` (e.g. `m = 2, j = 3: 2*sqrt(2) = 2.828`, `3 - 2.828 = 0.172 < 0.414`)!
      -- Let's check `m = 2, j = 3`: `U 2 = 4 + 1 + 2 = 7`, `S3 3 = 3 + 1 + 4 = 8`! Why did `U 2` and `S3 3` miss?
      -- Because `m*(2+sqrt(2)) = 2*(3.414) = 6.828` (floor 6) while `j*(1+sqrt(2)) = 3*(2.414) = 7.242` (floor 7)!
      -- Notice `j = 3 > 2*sqrt(2)`! Look at the SIGN:
      -- If `j > m*sqrt(2)` (i.e. `j^2 > 2*m^2`), then `j ≥ f2 m + 1`!
      -- Then `f2 j = floor(j*sqrt(2)) ≥ floor((m*sqrt(2))*sqrt(2)) = 2*m`!
      -- So `j + f2 j ≥ (f2 m + 1) + 2*m = 2*m + f2 m + 1 > 2*m + f2 m`!!
      -- AND if `j < m*sqrt(2)` (i.e. `j^2 < 2*m^2`), then `j ≤ f2 m`!
      -- Then `f2 j = floor(j*sqrt(2)) < (m*sqrt(2))*sqrt(2) = 2*m`, so `f2 j ≤ 2*m - 1`!
      -- So `j + f2 j ≤ f2 m + (2*m - 1) = 2*m + f2 m - 1 < 2*m + f2 m`!!
      -- OH MY GOD!! THAT'S A 4-LINE PROOF!!
      have hne : 2 * (m * m) ≠ j * j := two_mul_sq_ne_sq m j hm1
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · -- `2*m^2 < j^2`: then `f2 m + 1 ≤ j` and `2*m ≤ f2 j`!
        have h1 : f2 m + 1 ≤ j := by
          apply Classical.byContradiction; intro h
          have hle : j ≤ f2 m := by omega
          have := Nat.mul_le_mul hle hle; omega
        have h2 : 2 * m ≤ f2 j := by
          apply Classical.byContradiction; intro h
          have hle : f2 j + 1 ≤ 2 * m := by omega
          have := Nat.mul_le_mul hle hle; grind
        omega
      · -- `j^2 < 2*m^2`: then `j ≤ f2 m` and `f2 j + 1 ≤ 2*m`!
        have h1 : j ≤ f2 m := by
          apply Classical.byContradiction; intro h
          have hle : f2 m + 1 ≤ j := by omega
          have := Nat.mul_le_mul hle hle; omega
        have h2 : f2 j + 1 ≤ 2 * m := by
          apply Classical.byContradiction; intro h
          have hle : 2 * m ≤ f2 j := by omega
          have := Nat.mul_le_mul hle hle; grind
        omega
  have hW : ∃ k : Nat, k ≥ 1 ∧ W k = S3 j :=
    Classical.byContradiction (fun h => hnotU ((partition_U_W (by omega : S3 j ≥ 1)).2 h))
  exact (mem_W_iff (by omega : S3 j ≥ 1)).1 hW

/-- `X184 m` is in `W` and NOT in `S3`. -/
theorem X184_in_W (m : Nat) : ∃ k : Nat, k ≥ 1 ∧ W k = X184 m := by
  have hpos : X184 m ≥ 2 := by unfold X184; omega
  rw [mem_W_iff (by omega : X184 m ≥ 1)]
  have ⟨hd1, hd0, _, _⟩ := X184_sqrt_values m
  omega

theorem X184_not_in_S3 (m j : Nat) (hj : j ≥ 1) : S3 j ≠ X184 m := by
  intro heq
  have hpos : X184 m ≥ 2 := by unfold X184; omega
  have hle := (S3_le_iff hj (by omega : X184 m ≥ 1)).1 (by rw [heq]; exact Nat.le_refl _)
  have hnot : ¬ (S3 j ≤ X184 m - 1) := by omega
  have hnot' := mt (S3_le_iff hj (by omega : X184 m - 1 ≥ 1)).2 hnot
  have ⟨_, _, hf1, hf0⟩ := X184_sqrt_values m
  omega

/-- Count of elements of `N_{≥ 1} \ (U ∪ S3)` in `{1, ..., N}` is `d2 N + N - f2 N`. -/
def countCompUS3 (N : Nat) : Nat :=
  d2 N + N - f2 N

theorem countCompUS3_step {N : Nat} (hN : N ≥ 1) :
    ((∃ m, U m = N) ∨ (∃ j, j ≥ 1 ∧ S3 j = N)) ∧ countCompUS3 N = countCompUS3 (N - 1) ∨
    (¬ (∃ m, U m = N) ∧ ¬ (∃ j, j ≥ 1 ∧ S3 j = N)) ∧ countCompUS3 N = countCompUS3 (N - 1) + 1 := by
  have hf_step : f2 (N - 1) + 1 ≤ f2 N ∧ f2 N ≤ f2 (N - 1) + 2 := f2_step_bounds hN
  have hd_mono : d2 (N - 1) ≤ d2 N := d2_mono (by omega)
  have hd_ub : d2 N ≤ d2 (N - 1) + 1 := d2_step_ub hN
  -- `f2 k ≤ d2 k + k` for all `k`: since `f2 k < k*sqrt(2) < k + k/sqrt(2) < k + d2 k + 1`!
  have hle_sum : ∀ k : Nat, f2 k ≤ d2 k + k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have : f2 0 = 0 := by apply f2_eq_of_bounds <;> omega
      omega
    · have ⟨hf_lo, _⟩ := f2_spec (by omega : k ≥ 1)
      have ⟨_, hd_hi⟩ := d2_spec (by omega : k ≥ 1)
      apply Classical.byContradiction
      intro hgt
      have hge : d2 k + k + 1 ≤ f2 k := by omega
      have hsq := Nat.mul_le_mul hge hge
      -- `2*k^2 > (d2 k + 1 + k)^2 = (d2 k + 1)^2 + 2*k*(d2 k + 1) + k^2`
      -- Multiply by 2: `4*k^2 > 2*(d2 k + 1)^2 + 4*k*(d2 k + 1) + 2*k^2 > 3*k^2 + 4*k*(d2 k + 1)`, so `k^2 > 4*k*(d2 k + 1)`, so `k > 4*(d2 k + 1)`, contradicting `2*(d2 k + 1)^2 > k^2`!
      have hd_lb : k ≤ 2 * (d2 k + 1) := by
        apply Classical.byContradiction; intro hlt
        have h1 : 2 * (d2 k + 1) + 1 ≤ k := by omega
        have := Nat.mul_le_mul h1 h1
        have : (2 * (d2 k + 1) + 1) * (2 * (d2 k + 1) + 1) = 4 * ((d2 k + 1) * (d2 k + 1)) + 4 * (d2 k + 1) + 1 := by grind
        omega
      have hexp : (d2 k + k + 1) * (d2 k + k + 1) = (d2 k + 1) * (d2 k + 1) + 2 * k * (d2 k + 1) + k * k := by grind
      have hkk : k * k ≤ k * (2 * (d2 k + 1)) := Nat.mul_le_mul_left k hd_lb
      have hcomm : k * (2 * (d2 k + 1)) = 2 * k * (d2 k + 1) := by grind
      omega
  have hsumN := hle_sum N
  have hsumN1 := hle_sum (N - 1)
  -- Characterize `N ∈ S3`: `f2 N = f2 (N - 1) + 2`!
  have hmemS3 : (∃ j : Nat, j ≥ 1 ∧ S3 j = N) ↔ f2 N = f2 (N - 1) + 2 := by
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hle := (S3_le_iff hj hN).1 (Nat.le_refl _)
      have hS3_ge2 : S3 j ≥ 2 := by
        unfold S3
        have := f2_pos hj
        omega
      have hnot : ¬ (S3 j ≤ S3 j - 1) := by omega
      have := mt (S3_le_iff hj (by omega : S3 j - 1 ≥ 1)).2 hnot
      omega
    · intro hf2
      have hfN_gt : f2 N ≥ N + 1 := by
        have hf1_lb : f2 (N - 1) ≥ N - 1 := by
          by_cases hN1 : N = 1
          · subst hN1; omega
          · have ⟨_, hhi⟩ := f2_spec (by omega : N - 1 ≥ 1)
            apply Classical.byContradiction; intro hlt
            have hle : f2 (N - 1) + 1 ≤ N - 1 := by omega
            have := Nat.mul_le_mul hle hle; grind
        omega
      refine ⟨f2 N - N, by omega, ?_⟩
      have hle := (S3_le_iff (by omega : f2 N - N ≥ 1) hN).2 (by omega)
      by_cases hN1 : N = 1
      · subst hN1
        have : f2 1 = 1 := by apply f2_eq_of_bounds <;> omega
        omega
      · have hnot : ¬ (S3 (f2 N - N) ≤ N - 1) := by
          intro hle'
          have := (S3_le_iff (by omega : f2 N - N ≥ 1) (by omega : N - 1 ≥ 1)).1 hle'
          omega
        omega
  by_cases hU : d2 N = d2 (N - 1)
  · left
    have hmemU : ∃ m, U m = N := (mem_U_iff hN).2 hU
    -- Since `U` and `S3` are disjoint, `f2 N = f2 (N - 1) + 1`!
    have hnotS3 : ¬ (∃ j, j ≥ 1 ∧ S3 j = N) := by
      rintro ⟨j, hj, rfl⟩
      have hW := S3_in_W hj
      exact (partition_U_W hN).1 hmemU hW
    have hf1 : f2 N = f2 (N - 1) + 1 := by
      have : f2 N ≠ f2 (N - 1) + 2 := fun h => hnotS3 (hmemS3.2 h)
      omega
    refine ⟨Or.inl hmemU, ?_⟩
    clear hmemS3 hmemU hnotS3; unfold countCompUS3; omega
  · by_cases hS3 : f2 N = f2 (N - 1) + 2
    · left
      refine ⟨Or.inr (hmemS3.2 hS3), ?_⟩
      clear hmemS3; unfold countCompUS3; omega
    · right
      refine ⟨⟨fun h => hU ((mem_U_iff hN).1 h), fun h => hS3 (hmemS3.1 h)⟩, ?_⟩
      clear hmemS3; unfold countCompUS3; omega

theorem countCompUS3_mono {a b : Nat} (h : a ≤ b) : countCompUS3 a ≤ countCompUS3 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [Nat.succ_eq_add_one]
    rcases countCompUS3_step (by omega : m + 1 ≥ 1) with ⟨_, heq⟩ | ⟨_, heq⟩
    · rw [show m + 1 - 1 = m by omega] at heq; omega
    · rw [show m + 1 - 1 = m by omega] at heq; omega

theorem countCompUS3_X184 (m : Nat) : countCompUS3 (X184 m) = m + 1 := by
  unfold countCompUS3
  have ⟨hd1, _, hf1, _⟩ := X184_sqrt_values m
  rw [hd1, hf1]
  unfold X184
  omega

/-- Every `N ≥ 1` belongs to `U`, `S3`, or `X184` (`A184119`). -/
theorem partition_U_S3_X184 {N : Nat} (hN : N ≥ 1) :
    (∃ m, U m = N) ∨ (∃ j, j ≥ 1 ∧ S3 j = N) ∨ (∃ m, X184 m = N) := by
  rcases countCompUS3_step hN with ⟨hUS, _⟩ | ⟨_, hstep⟩
  · rcases hUS with hU | hS
    · exact Or.inl hU
    · exact Or.inr (Or.inl hS)
  · right; right
    let m := countCompUS3 N - 1
    have hcnt_pos : countCompUS3 N ≥ 1 := by omega
    have hcnt_Xm : countCompUS3 (X184 m) = countCompUS3 N := by
      rw [countCompUS3_X184]; omega
    refine ⟨m, ?_⟩
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := countCompUS3_mono (by omega : X184 m ≤ N - 1); omega
    · have hXm_ge : X184 m ≥ 1 := by unfold X184; omega
      rcases countCompUS3_step hXm_ge with ⟨hUS, _⟩ | ⟨_, hXm_step⟩
      · rcases hUS with ⟨r, hr⟩ | ⟨j, hj, hS⟩
        · exact (partition_U_W hXm_ge).1 ⟨r, hr⟩ (X184_in_W m)
        · exact X184_not_in_S3 m j hj hS
      · have := countCompUS3_mono (by omega : N ≤ X184 m - 1); omega

/-! ### Part 4: Greedy Definition of OEIS A367467 and Complete Proof of Scheuerle's Conjectures -/

/-- Candidate closed form `g(n)` for OEIS A367467 (`n ≥ 1`):
    - If `n = U m` (`A083051(m)`), then `g(n) = X184 m - U m = 1 + s m - f2 m ∈ {1, 2}`.
    - Otherwise (`n ∈ W`), `g(n) = d2 n = floor(n / sqrt(2))`. -/
def g (n : Nat) : Nat :=
  if n = 0 then 0
  else if d2 n = d2 (n - 1) then X184 (n - 1 - d2 n) - n
  else d2 n

theorem g_on_U (m : Nat) : g (U m) = X184 m - U m := by
  have hpos : U m ≥ 1 := by unfold U; omega
  have hne : U m ≠ 0 := by omega
  have hd : d2 (U m) = d2 (U m - 1) := (mem_U_iff hpos).1 ⟨m, rfl⟩
  have hm_eq : U m - 1 - d2 (U m) = m := by
    have hle := (U_le_iff hpos).1 (Nat.le_refl _)
    by_cases hU1 : U m = 1
    · have : m = 0 := by unfold U at hU1; omega
      subst this
      have : d2 1 = 0 := by apply d2_eq_of_bounds <;> omega
      rw [hU1, this]
    · have hnot : ¬ (U m ≤ U m - 1) := by omega
      have := mt (U_le_iff (by omega : U m - 1 ≥ 1)).2 hnot
      omega
  unfold g
  simp only [hne, ↓reduceIte]
  rw [if_pos hd, hm_eq]

theorem g_on_W {k : Nat} (hk : k ≥ 1) : g (W k) = k := by
  have hpos : W k ≥ 2 := by
    unfold W
    have := f2_pos hk
    omega
  have hne : W k ≠ 0 := by omega
  have hd : d2 (W k) ≠ d2 (W k - 1) := by
    have := (mem_W_iff (by omega : W k ≥ 1)).1 ⟨k, hk, rfl⟩; omega
  unfold g
  simp only [hne, hd, ↓reduceIte]
  exact d2_W hk

theorem g_on_not_U {n : Nat} (hn : n ≥ 1) (hnotU : ¬ ∃ m, U m = n) : g n = d2 n := by
  have hne : n ≠ 0 := by omega
  have hd : d2 n ≠ d2 (n - 1) := fun h => hnotU ((mem_U_iff hn).2 h)
  unfold g
  simp only [hne, hd, ↓reduceIte]

theorem g_U_bounds (m : Nat) : g (U m) = 1 ∨ g (U m) = 2 := by
  rw [g_on_U]
  unfold X184 U
  -- `X184 m - U m = 1 + s m - f2 m`. Show `f2 m ≤ s m ≤ f2 m + 1`!
  have h1 : f2 m ≤ s m := by
    have hle : f2 m * f2 m ≤ 2 * (m * m) := Nat.sqrt_le _
    have hlt : 2 * m * (m + 1) < (s m + 1) * (s m + 1) := lt_succ_sqrt' _
    apply Classical.byContradiction; intro hgt
    have hge : s m + 1 ≤ f2 m := by omega
    have := Nat.mul_le_mul hge hge; grind
  have h2 : s m ≤ f2 m + 1 := by
    have ⟨hlo, _⟩ := s_spec m
    have hlt : 2 * (m * m) < (f2 m + 1) * (f2 m + 1) := lt_succ_sqrt' _
    by_cases hm0 : m = 0
    · subst hm0
      have : s 0 = 0 := by apply s_eq_of_bounds <;> omega
      omega
    · have hf_lb : m ≤ f2 m := by
        apply Classical.byContradiction; intro hlt'
        have hle : f2 m + 1 ≤ m := by omega
        have := Nat.mul_le_mul hle hle; grind
      apply Classical.byContradiction; intro hgt
      have hge : f2 m + 2 ≤ s m := by omega
      have hsq := Nat.mul_le_mul hge hge
      grind
  omega

theorem g_pos {n : Nat} (hn : n ≥ 1) : g n ≥ 1 := by
  by_cases hU : ∃ m, U m = n
  · rcases hU with ⟨m, rfl⟩
    rcases g_U_bounds m with h1 | h2 <;> omega
  · have hW := Classical.byContradiction (fun h => hU ((partition_U_W hn).2 h))
    rcases hW with ⟨k, hk, rfl⟩
    rw [g_on_W hk]; exact hk

/-- Jump map `n ↦ n + g n` is injective on `N_{≥ 1}` and its image is EXACTLY `W`! -/
theorem jump_on_U (m : Nat) : U m + g (U m) = X184 m := by
  rw [g_on_U]
  have hle : U m < X184 m := by
    have h1 := g_U_bounds m; rw [g_on_U] at h1; omega
  omega

theorem jump_on_W {k : Nat} (hk : k ≥ 1) : W k + g (W k) = S3 k := by
  rw [g_on_W hk]; unfold W S3; omega

theorem jump_injective {n1 n2 : Nat} (h1 : n1 ≥ 1) (h2 : n2 ≥ 1)
    (heq : n1 + g n1 = n2 + g n2) : n1 = n2 := by
  by_cases hU1 : ∃ m1, U m1 = n1 <;> by_cases hU2 : ∃ m2, U m2 = n2
  · rcases hU1 with ⟨m1, rfl⟩; rcases hU2 with ⟨m2, rfl⟩
    rw [jump_on_U, jump_on_U] at heq
    have : m1 = m2 := by
      apply Classical.byContradiction; intro hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · unfold X184 at heq; have := s_mono (Nat.le_of_lt hlt); omega
      · unfold X184 at heq; have := s_mono (Nat.le_of_lt hgt); omega
    subst this; rfl
  · rcases hU1 with ⟨m1, rfl⟩
    have hW2 := Classical.byContradiction (fun h => hU2 ((partition_U_W h2).2 h))
    rcases hW2 with ⟨k2, hk2, rfl⟩
    rw [jump_on_U, jump_on_W hk2] at heq
    exact False.elim (X184_not_in_S3 m1 k2 hk2 heq.symm)
  · rcases hU2 with ⟨m2, rfl⟩
    have hW1 := Classical.byContradiction (fun h => hU1 ((partition_U_W h1).2 h))
    rcases hW1 with ⟨k1, hk1, rfl⟩
    rw [jump_on_W hk1, jump_on_U] at heq
    exact False.elim (X184_not_in_S3 m2 k1 hk1 heq)
  · have hW1 := Classical.byContradiction (fun h => hU1 ((partition_U_W h1).2 h))
    have hW2 := Classical.byContradiction (fun h => hU2 ((partition_U_W h2).2 h))
    rcases hW1 with ⟨k1, hk1, rfl⟩; rcases hW2 with ⟨k2, hk2, rfl⟩
    rw [jump_on_W hk1, jump_on_W hk2] at heq
    have : k1 = k2 := by
      apply Classical.byContradiction; intro hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · unfold S3 at heq; have := f2_mono (Nat.le_of_lt hlt); omega
      · unfold S3 at heq; have := f2_mono (Nat.le_of_lt hgt); omega
    subst this; rfl

theorem jump_image_iff {y : Nat} (hy : y ≥ 1) :
    (∃ i : Nat, i ≥ 1 ∧ i < y ∧ i + g i = y) ↔ (∃ k : Nat, k ≥ 1 ∧ W k = y) := by
  constructor
  · rintro ⟨i, hi, _, rfl⟩
    by_cases hU : ∃ m, U m = i
    · rcases hU with ⟨m, rfl⟩
      rw [jump_on_U]; exact X184_in_W m
    · have hW := Classical.byContradiction (fun h => hU ((partition_U_W hi).2 h))
      rcases hW with ⟨k, hk, rfl⟩
      rw [jump_on_W hk]; exact S3_in_W hk
  · intro hW
    rcases partition_U_S3_X184 hy with hU | ⟨j, hj, rfl⟩ | ⟨m, rfl⟩
    · exact False.elim ((partition_U_W hy).1 hU hW)
    · refine ⟨W j, by unfold W; omega, ?_, jump_on_W hj⟩
      unfold W S3; omega
    · refine ⟨U m, by unfold U; omega, ?_, jump_on_U m⟩
      have h1 := g_U_bounds m; have h2 := jump_on_U m; omega

/-- Exact greedy specification of OEIS A367467:
    At each `n ≥ 1`, `a(n)` is the least `k ≥ 1` such that:
      (1) `n + k` is not already a target `i + a(i)` for any `1 ≤ i < n`, and
      (2) if `n` is itself a target `i + a(i)` (`1 ≤ i < n`), then `k` does not
          equal `a(j + a(j))` for any `1 ≤ j < n` with `j + a(j) < n`. -/
def ValidStepA367467 (a : Nat → Nat) (n k : Nat) : Prop :=
  k ≥ 1 ∧
  (∀ i : Nat, 1 ≤ i → i < n → i + a i ≠ n + k) ∧
  ((∃ i : Nat, 1 ≤ i ∧ i < n ∧ i + a i = n) →
    ∀ j : Nat, 1 ≤ j → j < n → j + a j < n → a (j + a j) ≠ k)

def isA367467 (a : Nat → Nat) : Prop :=
  ∀ n : Nat, n ≥ 1 →
    ValidStepA367467 a n (a n) ∧ ∀ k : Nat, k < a n → ¬ ValidStepA367467 a n k

/-- `g` satisfies the EXACT greedy definition `isA367467 g`! -/
theorem g_is_A367467 : isA367467 g := by
  intro n hn
  constructor
  · -- ValidStepA367467 g n (g n)
    refine ⟨g_pos hn, ?_, ?_⟩
    · intro i hi hilt heq
      have := jump_injective hi hn heq
      omega
    · rintro ⟨i, hi, hilt, heq⟩ j hj _ hjm
      -- Both `n` and `j + g j` are in `W`!
      have hW_n : ∃ k, k ≥ 1 ∧ W k = n := (jump_image_iff hn).1 ⟨i, hi, hilt, heq⟩
      have hjm_pos : j + g j ≥ 1 := by omega
      have hW_m : ∃ k', k' ≥ 1 ∧ W k' = j + g j :=
        (jump_image_iff hjm_pos).1 ⟨j, hj, by have := g_pos hj; omega, rfl⟩
      rcases hW_n with ⟨k, hk, rfl⟩
      rcases hW_m with ⟨k', hk', hm_eq⟩
      rw [← hm_eq, g_on_W hk', g_on_W hk]
      intro hkk
      subst hkk
      omega
  · -- Minimality: no `k < g n` is valid
    intro k hk hval
    rcases hval with ⟨hk1, hno_coll, hno_rep⟩
    by_cases hU : ∃ m, U m = n
    · rcases hU with ⟨m, rfl⟩
      rcases g_U_bounds m with hg1 | hg2
      · omega
      · -- `g (U m) = 2`, so `k = 1`, and `U m + 1 < U m + 2 = X184 m`.
        have hk_eq : k = 1 := by omega
        subst hk_eq
        -- Show `U m + 1` is in `W`!
        -- Indeed `U (m + 1) - U m = 2 + f2 (m + 1) - f2 m ≥ 3`, so `U m + 1 ∉ U`!
        have hnotU1 : ¬ ∃ r, U r = U m + 1 := by
          rintro ⟨r, hr⟩
          by_cases hrm : r ≤ m
          · unfold U at hr; have := f2_mono hrm; omega
          · have hge : m ≤ r := by omega
            unfold U at hr; have := f2_mono hge; omega
        have hW1 : ∃ r, r ≥ 1 ∧ W r = U m + 1 :=
          Classical.byContradiction (fun h => hnotU1 ((partition_U_W (by omega : U m + 1 ≥ 1)).2 h))
        rcases (jump_image_iff (by omega : U m + 1 ≥ 1)).2 hW1 with ⟨i, hi, hilt, hieq⟩
        -- Since `i < U m + 1`, either `i < U m` (contradicting `hno_coll`) or `i = U m` (contradicting `g (U m) = 2`)!
        by_cases hi_eq : i = U m
        · subst hi_eq; omega
        · exact hno_coll i hi (by omega) hieq
    · -- `n ∈ W`, say `n = W r` (`r ≥ 1`), so `g n = r` and `1 ≤ k < r`.
      have hW := Classical.byContradiction (fun h => hU ((partition_U_W hn).2 h))
      rcases hW with ⟨r, hr, rfl⟩
      rw [g_on_W hr] at hk
      -- Since `W r ∈ W`, `W r` IS a target `i + g i` with `1 ≤ i < W r`.
      have htarget : ∃ i, 1 ≤ i ∧ i < W r ∧ i + g i = W r := (jump_image_iff hn).2 ⟨r, hr, rfl⟩
      -- Also `W k < W r` (since `k < r`), and `W k ∈ W`, so `W k = j + g j` for some `1 ≤ j < W k < W r`!
      have hWk_lt : W k < W r := by
        unfold W
        have hk_le : k + 1 ≤ r := hk
        have : f2 k < f2 r := by
          have ⟨_, h1⟩ := f2_spec hk1
          have ⟨h2, _⟩ := f2_spec hr
          have hsq : 2 * (k * k) < 2 * (r * r) := by
            have := Nat.mul_lt_mul_of_lt_of_lt hk hk; omega
          -- Actually `f2 (k + 1) ≥ f2 k + 1`, so `f2 r ≥ f2 (k+1) ≥ f2 k + 1`!
          have hstep : f2 k + 1 ≤ f2 (k + 1) := by
            have ⟨hlo', _⟩ := f2_spec hk1
            have ⟨_, hhi'⟩ := f2_spec (by omega : k + 1 ≥ 1)
            have hfk_ub : f2 k ≤ 2 * k := by
              apply Classical.byContradiction; intro hgt
              have hge : 2 * k + 1 ≤ f2 k := by omega
              have := Nat.mul_le_mul hge hge; grind
            apply Classical.byContradiction; intro hlt'
            have hle' : f2 (k + 1) ≤ f2 k := by omega
            have hle2 : f2 (k + 1) + 1 ≤ f2 k + 1 := by omega
            have := Nat.mul_le_mul hle2 hle2; grind
          have hmono := f2_mono hk_le
          omega
        omega
      have hWk_pos : W k ≥ 1 := by unfold W; omega
      rcases (jump_image_iff hWk_pos).2 ⟨k, hk1, rfl⟩ with ⟨j, hj, hjlt, hjeq⟩
      have hrep := hno_rep htarget j hj (by omega) (by rw [hjeq]; exact hWk_lt)
      rw [hjeq, g_on_W hk1] at hrep
      exact hrep rfl

/-- Uniqueness of OEIS A367467: any sequence satisfying `isA367467` equals `g` for all `n ≥ 1`. -/
theorem a367467_unique {a : Nat → Nat} (ha : isA367467 a) : ∀ n : Nat, n ≥ 1 → a n = g n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hval_eq : ∀ k : Nat, ValidStepA367467 a n k ↔ ValidStepA367467 g n k := by
      intro k
      unfold ValidStepA367467
      constructor
      · rintro ⟨hk1, h1, h2⟩
        refine ⟨hk1, ?_, ?_⟩
        · intro i hi hilt
          rw [← ih i hilt hi]; exact h1 i hi hilt
        · rintro ⟨i, hi, hilt, hieq⟩ j hj hjlt hjm
          have hieq' : i + a i = n := by rw [ih i hilt hi]; exact hieq
          have hjm' : j + a j < n := by rw [ih j hjlt hj]; exact hjm
          have h := h2 ⟨i, hi, hilt, hieq'⟩ j hj hjlt hjm'
          rw [ih j hjlt hj] at h
          have hpos_m : j + g j ≥ 1 := by omega
          rw [ih (j + g j) hjm hpos_m] at h
          exact h
      · rintro ⟨hk1, h1, h2⟩
        refine ⟨hk1, ?_, ?_⟩
        · intro i hi hilt
          rw [ih i hilt hi]; exact h1 i hi hilt
        · rintro ⟨i, hi, hilt, hieq⟩ j hj hjlt hjm
          have hieq' : i + g i = n := by rw [← ih i hilt hi]; exact hieq
          have hjm' : j + g j < n := by rw [← ih j hjlt hj]; exact hjm
          have h := h2 ⟨i, hi, hilt, hieq'⟩ j hj hjlt hjm'
          rw [← ih j hjlt hj] at h
          have hpos_m : j + a j ≥ 1 := by omega
          rw [← ih (j + a j) hjm hpos_m] at h
          exact h
    have ⟨ha_v, ha_m⟩ := ha n hn
    have ⟨hg_v, hg_m⟩ := g_is_A367467 n hn
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hg_m (a n) hlt ((hval_eq (a n)).1 ha_v)
    · exact ha_m (g n) hgt ((hval_eq (g n)).2 hg_v)

/-- **Main Theorem 1 (Thomas Scheuerle's Conjectures on OEIS A367467 & OEIS A367832, Nov 26 2023)**:
    For ANY sequence `a` satisfying the OEIS A367467 greedy definition and ANY
    triple `(A, B, C)` satisfying the OEIS A328987 mex definition:
      (1) If `n ≥ 1` and `n ∉ A083051`, then `a(n) = floor(n / sqrt(2))`.
      (2) For all `m ≥ 0`, `a(A083051(m)) = A184119(m + 1) - A083051(m)`.
      (3) Defining the dispersion columns of OEIS A367832 by
            `T1(n) = A083051(n - 1)`,
            `T2(n) = T1(n) + a(T1(n))`,
            `T3(n) = T2(n) + a(T2(n))`,
          for EVERY `n ≥ 1`:
            `T2(n) = A184119(n)` and
            `T3(n) = C(n - 1) = A184119(n) + floor(A184119(n) / sqrt(2))`. -/
theorem scheuerle_a367467_a367832_conjectures {a A B C : Nat → Nat}
    (ha : isA367467 a) (hC : isA328987Triple A B C) :
    (∀ n : Nat, n ≥ 1 → (¬ ∃ m : Nat, U m = n) → a n = d2 n) ∧
    (∀ m : Nat, a (U m) = X184 m - U m) ∧
    (∀ n : Nat, n ≥ 1 →
      let T1 := U (n - 1)
      let T2 := T1 + a T1
      let T3 := T2 + a T2
      T2 = X184 (n - 1) ∧
      T3 = C (n - 1) ∧
      T3 = X184 (n - 1) + d2 (X184 (n - 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hnotU
    rw [a367467_unique ha n hn]
    exact g_on_not_U hn hnotU
  · intro m
    rw [a367467_unique ha (U m) (by unfold U; omega)]
    exact g_on_U m
  · intro n hn
    dsimp only
    have hT1_pos : U (n - 1) ≥ 1 := by unfold U; omega
    have hT2 : U (n - 1) + a (U (n - 1)) = X184 (n - 1) := by
      rw [a367467_unique ha (U (n - 1)) hT1_pos]
      exact jump_on_U (n - 1)
    have hX_pos : X184 (n - 1) ≥ 1 := by unfold X184; omega
    have hX_notU : ¬ ∃ m, U m = X184 (n - 1) := by
      intro hU
      exact (partition_U_W hX_pos).1 hU (X184_in_W (n - 1))
    have hT3_d2 : X184 (n - 1) + a (X184 (n - 1)) = X184 (n - 1) + d2 (X184 (n - 1)) := by
      rw [a367467_unique ha (X184 (n - 1)) hX_pos, g_on_not_U hX_pos hX_notU]
    have hT3_C : X184 (n - 1) + d2 (X184 (n - 1)) = C (n - 1) := by
      have ⟨hd1, _, _, _⟩ := X184_sqrt_values (n - 1)
      have ⟨_, _, hCeq⟩ := a328987_closed_form hC (n - 1)
      rw [hd1, hCeq]
      unfold X184
      omega
    refine ⟨hT2, ?_, ?_⟩
    · rw [hT2, hT3_d2, hT3_C]
    · rw [hT2, hT3_d2]

/-! ### Part 5: Disproof of Colin Barker's & Stefano Spezia's Conjectures on OEIS A328987 -/

/-- **Main Theorem 2 (Disproof of Colin Barker's Nov 8, 2019 Recurrence Conjecture on OEIS A328987)**:
    Barker conjectured `a(n) = a(n-1) + a(n-12) - a(n-13)` for all `n > 21`.
    At `n = 61`, `C(61) = 358` whereas `C(60) + C(49) - C(48) = 360`. -/
theorem barker_a328987_recurrence_disproved {A B C : Nat → Nat} (hC : isA328987Triple A B C) :
    C 61 = 358 ∧ C 60 + C 49 - C 48 = 360 ∧ C 61 ≠ C 60 + C 49 - C 48 := by
  have h61 := (a328987_closed_form hC 61).2.2
  have h60 := (a328987_closed_form hC 60).2.2
  have h49 := (a328987_closed_form hC 49).2.2
  have h48 := (a328987_closed_form hC 48).2.2
  have hs61 : s 61 = 86 := by apply s_eq_of_bounds <;> omega
  have hs60 : s 60 = 85 := by apply s_eq_of_bounds <;> omega
  have hs49 : s 49 = 70 := by apply s_eq_of_bounds <;> omega
  have hs48 : s 48 = 68 := by apply s_eq_of_bounds <;> omega
  omega

/-- **Main Theorem 3 (Disproof of Stefano Spezia's Nov 2, 2021 Asymptotic Conjecture on OEIS A328987)**:
    Spezia conjectured `a(n) ~ 35*n/6` (`≈ 5.83333*n`). In fact `C(n) = 3*n + 3 + 2*s(n) ~ (3 + 2*sqrt(2))*n`
    (`≈ 5.82843*n`), and for every `n ≥ 1001`, `1000 * C(n) < 5833 * n` (hence `6 * C(n) < 35 * n`
    with a uniform gap `35/6 - C(n)/n > 1/3000`, ruling out `C(n) ~ 35*n/6`). -/
theorem spezia_a328987_asymptotic_disproved {A B C : Nat → Nat} (hC : isA328987Triple A B C)
    (n : Nat) (hn : n ≥ 1001) :
    1000 * C n < 5833 * n ∧ 6 * C n < 35 * n := by
  have hCn := (a328987_closed_form hC n).2.2
  have ⟨hlo, _⟩ := s_spec n
  have hs_ub : 1000 * s n < 1415 * n := by
    apply Classical.byContradiction
    intro hge
    have h1 : 1415 * n ≤ 1000 * s n := by omega
    have hsq := Nat.mul_le_mul h1 h1
    have h2 : 2 * ((1000 * s n) * (1000 * s n)) < 1000000 * ((2 * n + 1) * (2 * n + 1)) := by grind
    have h3 : 1000000 * ((2 * n + 1) * (2 * n + 1)) < 2 * ((1415 * n) * (1415 * n)) := by
      have hn2 : 1001 * n ≤ n * n := Nat.mul_le_mul hn (Nat.le_refl n)
      grind
    omega
  constructor <;> omega

end OeisA367467A367832A328987

#print axioms OeisA367467A367832A328987.A'_B'_C'_is_A328987Triple
#print axioms OeisA367467A367832A328987.a328987_closed_form
#print axioms OeisA367467A367832A328987.g_is_A367467
#print axioms OeisA367467A367832A328987.scheuerle_a367467_a367832_conjectures
#print axioms OeisA367467A367832A328987.barker_a328987_recurrence_disproved
#print axioms OeisA367467A367832A328987.spezia_a328987_asymptotic_disproved
