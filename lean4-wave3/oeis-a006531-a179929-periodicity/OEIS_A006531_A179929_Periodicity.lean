/-
OEIS A006531 & A179929: Complete Lean 4 Formalization of Peter Bala's Modular Periodicity
Conjectures (Jan 15, 2018 & Feb 20, 2026), Sharpened to Carmichael's Function λ(k).

Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
Repository: l4rp7/formal-conjectures-proofs (oeis-conjectures/A006531.md, A179929.md)

Compiles cleanly against Mathlib v4.33.1, completely proved with zero unfinished goals, zero warnings, and standard axioms only.
-/
import Mathlib.Tactic

namespace OEIS_CarmichaelPeriodicity

open Finset

private theorem int_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Prime-Power Factorial Divisibility & Carmichael Periodicity -/

/-- For any prime `p` and `e : ℕ`, `p ^ e ∣ (p * e)!`. -/
theorem prime_pow_dvd_mul_factorial {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, p ^ e ∣ (p * e).factorial
  | 0 => by simp
  | e + 1 => by
    have ih := prime_pow_dvd_mul_factorial hp e
    have hp2 : 2 ≤ p := hp.two_le
    have hpos : 1 ≤ p * (e + 1) := by nlinarith
    have hstep : (p * (e + 1)).factorial = p * (e + 1) * (p * (e + 1) - 1).factorial := by
      have hsub : p * (e + 1) - 1 + 1 = p * (e + 1) := Nat.sub_add_cancel hpos
      conv_lhs => rw [← hsub, Nat.factorial_succ]
      rw [hsub]
    have hle : p * e ≤ p * (e + 1) - 1 := by
      have : p * (e + 1) = p * e + p := by ring
      omega
    have hdvd1 : p ^ e ∣ (p * (e + 1) - 1).factorial :=
      ih.trans (Nat.factorial_dvd_factorial hle)
    have hdvd2 : p ∣ p * (e + 1) := dvd_mul_right p (e + 1)
    rw [hstep, pow_succ']
    exact mul_dvd_mul hdvd2 hdvd1

/-- For any prime `p`, `e : ℕ`, and `j ≥ p * e`, we have `p ^ e ∣ j!`. -/
theorem prime_pow_dvd_factorial {p e j : ℕ} (hp : p.Prime) (hj : p * e ≤ j) :
    p ^ e ∣ j.factorial :=
  (prime_pow_dvd_mul_factorial hp e).trans (Nat.factorial_dvd_factorial hj)

/-- Carmichael's function on a prime power `p^e`: `2^(e-2)` if `p = 2, e ≥ 3`, else `φ(p^e)`. -/
def carmichaelPrimePow (p e : ℕ) : ℕ :=
  if p = 2 ∧ 3 ≤ e then 2 ^ (e - 2) else (p ^ e).totient

/-- `carmichaelPrimePow p e` always divides `φ(p^e)`. -/
theorem carmichaelPrimePow_dvd_totient (p e : ℕ) :
    carmichaelPrimePow p e ∣ (p ^ e).totient := by
  unfold carmichaelPrimePow
  split_ifs with h
  · obtain ⟨rfl, he3⟩ := h
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    have hsub : 2 - 1 = 1 := rfl
    rw [hsub, mul_one]
    exact Nat.pow_dvd_pow 2 (by omega)
  · exact dvd_refl _

/-- Lifting lemma for odd squares modulo powers of `2`: for `e ≥ 3` and odd `r`,
`r ^ (2 ^ (e - 2)) ≡ 1 [MOD 2 ^ e]`. -/
theorem odd_pow_carmichael_two {r : ℕ} (hodd : ¬ 2 ∣ r) :
    ∀ e : ℕ, 3 ≤ e → r ^ (2 ^ (e - 2)) ≡ 1 [MOD 2 ^ e] := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    change r ^ 2 ≡ 1 [MOD 8]
    rw [Nat.ModEq]
    have hrem : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
    rcases hrem with h | h | h | h
    · rw [pow_two, Nat.mul_mod, h]
    · rw [pow_two, Nat.mul_mod, h]
    · rw [pow_two, Nat.mul_mod, h]
    · rw [pow_two, Nat.mul_mod, h]
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub]
    have hexp_pow : r ^ (2 ^ ((k - 2) + 1)) = (r ^ (2 ^ (k - 2))) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hexp_pow]
    set a := r ^ (2 ^ (k - 2))
    have h1 : 1 ≤ a := Nat.one_le_pow _ _ (by omega)
    have hdvd : 2 ^ k ∣ a - 1 := (Nat.modEq_iff_dvd' h1).mp ih.symm
    obtain ⟨q, hq⟩ := hdvd
    have ha : a = 1 + 2 ^ k * q := by omega
    rw [ha, Nat.ModEq]
    have hexp : (1 + 2 ^ k * q) ^ 2 = 1 + 2 ^ (k + 1) * (q + 2 ^ (k - 1) * q ^ 2) := by
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h2k2 : 2 ^ k * 2 ^ k = 2 ^ (k + 1) * 2 ^ (k - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      calc (1 + 2 ^ k * q) ^ 2
          = 1 + 2 * 2 ^ k * q + (2 ^ k * 2 ^ k) * q ^ 2 := by ring
        _ = 1 + 2 ^ (k + 1) * q + (2 ^ (k + 1) * 2 ^ (k - 1)) * q ^ 2 := by rw [← h2k, h2k2]
        _ = 1 + 2 ^ (k + 1) * (q + 2 ^ (k - 1) * q ^ 2) := by ring
    rw [hexp, Nat.add_mul_mod_self_left]

/-- **Carmichael's Theorem for prime powers (in `ℤ`):**
If `p` is prime, `e ≥ 1`, `carmichaelPrimePow p e ∣ T`, and `¬ (p : ℤ) ∣ z`,
then `z ^ T ≡ 1 [ZMOD (p ^ e : ℤ)]`. -/
theorem int_pow_carmichael_modEq_one {p e T : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hT : carmichaelPrimePow p e ∣ T) {z : ℤ} (hnd : ¬ (p : ℤ) ∣ z) :
    z ^ T ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  obtain ⟨m, rfl⟩ := hT
  rw [pow_mul]
  suffices h1 : z ^ carmichaelPrimePow p e ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] by
    simpa using h1.pow m
  have hpe_pos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_pos hp.pos
  let r : ℕ := (z % ((p ^ e : ℕ) : ℤ)).toNat
  have hr_mod : (r : ℤ) ≡ z [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    have hnn : 0 ≤ z % ((p ^ e : ℕ) : ℤ) := Int.emod_nonneg z (ne_of_gt hpe_pos)
    rw [Int.ModEq, Int.toNat_of_nonneg hnn, Int.emod_emod]
  have hnd_r : ¬ p ∣ r := by
    intro hpr
    have hpe_dvd : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
    have h1 : (p : ℤ) ∣ (r : ℤ) := by exact_mod_cast hpr
    have h2 : (p : ℤ) ∣ z - (r : ℤ) := hpe_dvd.trans (Int.modEq_iff_dvd.mp hr_mod)
    have h3 : (p : ℤ) ∣ (r : ℤ) + (z - (r : ℤ)) := dvd_add h1 h2
    rw [add_sub_cancel] at h3
    exact hnd h3
  have hr_pow : r ^ carmichaelPrimePow p e ≡ 1 [MOD p ^ e] := by
    unfold carmichaelPrimePow
    split_ifs with h
    · obtain ⟨rfl, he3⟩ := h
      exact odd_pow_carmichael_two hnd_r e he3
    · have hcop : Nat.Coprime r (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd_r).symm.pow_right e
      exact Nat.ModEq.pow_totient hcop
  have hrz : (r : ℤ) ^ carmichaelPrimePow p e ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    exact_mod_cast hr_pow
  exact (hr_mod.symm.pow _).trans hrz

/-- **Universal prime-power exponential periodicity (both coprime and non-coprime `z`):**
If `p` is prime, `e ≥ 1`, `carmichaelPrimePow p e ∣ T`, and `n ≥ e`,
then for EVERY integer `z : ℤ`, `z ^ (n + T) ≡ z ^ n [ZMOD (p ^ e : ℤ)]`. -/
theorem int_pow_periodic_mod_prime_pow {p e T n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hT : carmichaelPrimePow p e ∣ T) (hn : e ≤ n) (z : ℤ) :
    z ^ (n + T) ≡ z ^ n [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  by_cases hdiv : (p : ℤ) ∣ z
  · obtain ⟨q, rfl⟩ := hdiv
    have h1 : ((p ^ e : ℕ) : ℤ) ∣ ((p : ℤ) * q) ^ n := by
      rw [mul_pow]
      have hd : ((p ^ e : ℕ) : ℤ) ∣ (p : ℤ) ^ n := by
        exact_mod_cast Nat.pow_dvd_pow p hn
      exact dvd_mul_of_dvd_left hd _
    have h2 : ((p ^ e : ℕ) : ℤ) ∣ ((p : ℤ) * q) ^ (n + T) := by
      rw [pow_add]
      exact dvd_mul_of_dvd_left h1 _
    exact (Int.modEq_zero_iff_dvd.mpr h2).trans (Int.modEq_zero_iff_dvd.mpr h1).symm
  · have h1 := int_pow_carmichael_modEq_one hp he hT hdiv
    rw [pow_add]
    simpa using (Int.ModEq.refl (z ^ n)).mul h1

/-! ### Part 2: Stirling-Factorial Numbers `j! * S(n, j)` via Finite Differences -/

/-- Exact finite-difference formula for `j! * S(n, j)`:
`stirlingFact n j = ∑_{r=0}^j (-1)^(j-r) * C(j, r) * r^n`. -/
def stirlingFact (n j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - r) * (j.choose r : ℤ) * (r : ℤ) ^ n

/-- Fundamental recurrence: `stirlingFact (n + 1) (j + 1) = (j + 1) * (stirlingFact n (j + 1) + stirlingFact n j)`. -/
theorem stirlingFact_succ_succ (n j : ℕ) :
    stirlingFact (n + 1) (j + 1) =
      ((j + 1 : ℕ) : ℤ) * (stirlingFact n (j + 1) + stirlingFact n j) := by
  unfold stirlingFact
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero]
  have hkey : ∀ s ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (j + 1 - (s + 1)) * ((j + 1).choose (s + 1) : ℤ) * ((s + 1 : ℕ) : ℤ) ^ (n + 1) =
      ((j + 1 : ℕ) : ℤ) * (
        (-1 : ℤ) ^ (j - s) * (j.choose s : ℤ) * ((s + 1 : ℕ) : ℤ) ^ n) := by
    intro s _
    have hbin : (s + 1) * (j + 1).choose (s + 1) = (j + 1) * j.choose s := by
      have h := Nat.add_one_mul_choose_eq j s
      linarith
    have hbinZ : ((s + 1 : ℕ) : ℤ) * ((j + 1).choose (s + 1) : ℤ) =
        ((j + 1 : ℕ) : ℤ) * (j.choose s : ℤ) := by exact_mod_cast hbin
    have hsub : j + 1 - (s + 1) = j - s := by omega
    rw [hsub, pow_succ]
    calc (-1 : ℤ) ^ (j - s) * ((j + 1).choose (s + 1) : ℤ) * (((s + 1 : ℕ) : ℤ) ^ n * ((s + 1 : ℕ) : ℤ))
        = (-1 : ℤ) ^ (j - s) * (((s + 1 : ℕ) : ℤ) * ((j + 1).choose (s + 1) : ℤ)) * ((s + 1 : ℕ) : ℤ) ^ n := by ring
      _ = (-1 : ℤ) ^ (j - s) * (((j + 1 : ℕ) : ℤ) * (j.choose s : ℤ)) * ((s + 1 : ℕ) : ℤ) ^ n := by rw [hbinZ]
      _ = ((j + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (j - s) * (j.choose s : ℤ) * ((s + 1 : ℕ) : ℤ) ^ n) := by ring
  rw [Finset.sum_congr rfl hkey, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_range_succ (fun r => (-1 : ℤ) ^ (j + 1 - r) * ((j + 1).choose r : ℤ) * (r : ℤ) ^ n) (j + 1)]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  have hcomb : ∀ r ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (j + 1 - r) * ((j + 1).choose r : ℤ) * (r : ℤ) ^ n +
      (-1 : ℤ) ^ (j - r) * (j.choose r : ℤ) * (r : ℤ) ^ n =
      if r = 0 then 0 else (-1 : ℤ) ^ (j - (r - 1)) * (j.choose (r - 1) : ℤ) * (r : ℤ) ^ n := by
    intro r hr
    have hrle : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rcases r with _ | s
    · simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ↓reduceIte]
      rw [pow_succ]; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpas : (j + 1).choose (s + 1) = j.choose s + j.choose (s + 1) :=
        Nat.choose_succ_succ j s
      have hpasZ : ((j + 1).choose (s + 1) : ℤ) = (j.choose s : ℤ) + (j.choose (s + 1) : ℤ) := by
        exact_mod_cast hpas
      have hs1 : j + 1 - (s + 1) = j - s := by omega
      have hs2 : j - s = (j - (s + 1)) + 1 := by omega
      rw [hs1, hpasZ]
      conv_lhs => rhs; rw [show (-1 : ℤ) ^ (j - (s + 1)) = -((-1 : ℤ) ^ (j - s)) by rw [hs2, pow_succ]; ring]
      ring
  rw [Finset.sum_congr rfl hcomb]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]

private theorem stirlingFact_zero_succ (j : ℕ) : stirlingFact 0 (j + 1) = 0 := by
  unfold stirlingFact
  simp only [pow_zero, mul_one]
  have hb := add_pow (1 : ℤ) (-1 : ℤ) (j + 1)
  simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero j), one_pow, one_mul] at hb
  rw [← hb]

/-- `j! ∣ stirlingFact n j` for all `n, j : ℕ`. -/
theorem factorial_dvd_stirlingFact : ∀ n j : ℕ, (j.factorial : ℤ) ∣ stirlingFact n j
  | 0, 0 => by simp [stirlingFact]
  | 0, j + 1 => by
    rw [stirlingFact_zero_succ]; exact dvd_zero _
  | n + 1, 0 => by simp [stirlingFact]
  | n + 1, j + 1 => by
    rw [stirlingFact_succ_succ, Nat.factorial_succ, Nat.cast_mul]
    have h1 := factorial_dvd_stirlingFact n (j + 1)
    have h2 := factorial_dvd_stirlingFact n j
    have h1' : (j.factorial : ℤ) ∣ stirlingFact n (j + 1) := by
      have : (j.factorial : ℤ) ∣ ((j + 1).factorial : ℤ) := by
        exact_mod_cast Nat.factorial_dvd_factorial (Nat.le_succ j)
      exact this.trans h1
    exact mul_dvd_mul_left _ (dvd_add h1' h2)

/-- `stirlingFact n j = 0` whenever `n < j`. -/
theorem stirlingFact_eq_zero_of_lt : ∀ n j : ℕ, n < j → stirlingFact n j = 0
  | 0, 0, h => by omega
  | 0, j + 1, _ => stirlingFact_zero_succ j
  | n + 1, 0, h => by omega
  | n + 1, j + 1, h => by
    rw [stirlingFact_succ_succ]
    rw [stirlingFact_eq_zero_of_lt n (j + 1) (by omega),
        stirlingFact_eq_zero_of_lt n j (by omega)]
    ring

/-- **Prime-power periodicity of `stirlingFact n j`:**
For prime `p`, `e ≥ 1`, `carmichaelPrimePow p e ∣ T`, and `n ≥ e`,
`stirlingFact (n + T) j ≡ stirlingFact n j [ZMOD (p ^ e : ℤ)]` for every `j`. -/
theorem stirlingFact_periodic_mod_prime_pow {p e T n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hT : carmichaelPrimePow p e ∣ T) (hn : e ≤ n) (j : ℕ) :
    stirlingFact (n + T) j ≡ stirlingFact n j [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  unfold stirlingFact
  refine int_modEq_sum fun r _ => ?_
  exact (Int.ModEq.refl _).mul (int_pow_periodic_mod_prime_pow hp he hT hn (r : ℤ))

/-! ### Part 3: OEIS A006531 (Peter Bala 2018 Conjecture — Sharpened to Carmichael λ(k)) -/

/-- General Stirling-weighted sequence `a(n) = ∑_{j=1}^n w(j) * j! * S(n, j)`.
Setting `w(j) = Motzkin(j - 1)` gives Detlef Pauly's formula for OEIS `A006531`. -/
def stirlingWeightedSeq (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n, w j * stirlingFact n j

/--
**OEIS A006531 Prime-Power Periodicity Theorem (Peter Bala 2018, sharpened):**
For any integer weight function `w : ℕ → ℤ` (in particular Motzkin numbers `M(j - 1)`),
any prime `p`, `e ≥ 1`, any `T` with `carmichaelPrimePow p e ∣ T`, and all `n ≥ e`:
`stirlingWeightedSeq w (n + T) ≡ stirlingWeightedSeq w n [ZMOD (p ^ e : ℤ)]`.
-/
theorem a006531_periodic_mod_prime_pow (w : ℕ → ℤ) {p e T n : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hT : carmichaelPrimePow p e ∣ T) (hn : e ≤ n) :
    stirlingWeightedSeq w (n + T) ≡ stirlingWeightedSeq w n [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have htrunc : ∀ m : ℕ, stirlingWeightedSeq w m ≡
      ∑ j ∈ Finset.Icc 1 (p * e - 1), w j * stirlingFact m j [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    intro m
    let B := max m (p * e - 1)
    have h1 : stirlingWeightedSeq w m = ∑ j ∈ Finset.Icc 1 B, w j * stirlingFact m j := by
      unfold stirlingWeightedSeq
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun j hj hnot => ?_
      simp only [Finset.mem_Icc] at hj hnot
      rw [stirlingFact_eq_zero_of_lt m j (by omega), mul_zero]
    have h2 : ∑ j ∈ Finset.Icc 1 B, w j * stirlingFact m j ≡
        ∑ j ∈ Finset.Icc 1 (p * e - 1), w j * stirlingFact m j [ZMOD ((p ^ e : ℕ) : ℤ)] := by
      let Smain := ∑ j ∈ Finset.Icc 1 (p * e - 1), w j * stirlingFact m j
      let Stail := ∑ j ∈ (Finset.Icc 1 B) \ (Finset.Icc 1 (p * e - 1)), w j * stirlingFact m j
      have hdiff : ∑ j ∈ Finset.Icc 1 B, w j * stirlingFact m j = Smain + Stail := by
        dsimp only [Smain, Stail]
        rw [Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right (le_max_right _ _))]
        ring
      have hzero : Stail ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        refine Finset.dvd_sum fun j hj => ?_
        simp only [Finset.mem_sdiff, Finset.mem_Icc] at hj
        have hpe_pos : 1 ≤ p * e := by
          have := hp.two_le; nlinarith
        have hge : p * e ≤ j := by omega
        have hd1 : ((p ^ e : ℕ) : ℤ) ∣ (j.factorial : ℤ) := by
          exact_mod_cast prime_pow_dvd_factorial hp hge
        exact dvd_mul_of_dvd_right (hd1.trans (factorial_dvd_stirlingFact m j)) (w j)
      rw [hdiff]
      have hsum := (Int.ModEq.refl Smain).add hzero
      rwa [add_zero] at hsum
    rw [h1]
    exact h2
  refine (htrunc (n + T)).trans ((int_modEq_sum fun j _ => ?_).trans (htrunc n).symm)
  exact (Int.ModEq.refl _).mul (stirlingFact_periodic_mod_prime_pow hp he hT hn j)

/--
**OEIS A006531 Full Modular Periodicity Theorem (any modulus `k ≥ 1`):**
If `T` is divisible by `carmichaelPrimePow p (k.factorization p)` for every prime `p ∣ k`
(in particular for `T = λ(k)` or `T = φ(k)`), and `n ≥ k.factorization p` for every `p ∣ k`,
then `stirlingWeightedSeq w (n + T) ≡ stirlingWeightedSeq w n [ZMOD (k : ℤ)]`.
-/
theorem a006531_periodic_mod_k (w : ℕ → ℤ) {k T n : ℕ} (hk : k ≠ 0)
    (hT : ∀ p ∈ k.primeFactors, carmichaelPrimePow p (k.factorization p) ∣ T)
    (hn : ∀ p ∈ k.primeFactors, k.factorization p ≤ n) :
    stirlingWeightedSeq w (n + T) ≡ stirlingWeightedSeq w n [ZMOD (k : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hprod : (k : ℤ) = ∏ p ∈ k.primeFactors, ((p ^ k.factorization p : ℕ) : ℤ) := by
    have hkprod : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hk
    conv_lhs => rw [← hkprod]
    rw [Nat.cast_prod]
  rw [hprod]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    have hcop : (p ^ k.factorization p).Coprime (q ^ k.factorization q) :=
      ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
        (fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mp h))).pow _ _
    exact hcop.isCoprime
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have he : 1 ≤ k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    exact Int.modEq_iff_dvd.mp (a006531_periodic_mod_prime_pow w hprime he (hT p hp) (hn p hp))

/-! ### Part 4: OEIS A179929 (Peter Bala 2026 Conjecture — Sharpened to λ(k / 3^{v_3(k)})) -/

/-- Exact Stirling formula for OEIS `A179929` (for `n ≥ 1`):
`a179929 n = (-1)^n * ∑_{j=1}^n (-2)^j * 3^(n - j) * j! * S(n, j)`. -/
def a179929 (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * ∑ j ∈ Finset.Icc 1 n, (-2 : ℤ) ^ j * (3 : ℤ) ^ (n - j) * stirlingFact n j

/-- **3-adic valuation lemma for `A179929`:**
For every `e`, `n ≥ 3 * e`, and `j ≤ n`, we have `3 ^ e ∣ 3 ^ (n - j) * j!`. -/
theorem a179929_val3_lemma {e n j : ℕ} (hn : 3 * e ≤ n) (hj : j ≤ n) :
    3 ^ e ∣ 3 ^ (n - j) * j.factorial := by
  have hdvd_div3 : 3 ^ (j / 3) ∣ j.factorial :=
    prime_pow_dvd_factorial Nat.prime_three (by omega)
  have hmul : 3 ^ (n - j + j / 3) ∣ 3 ^ (n - j) * j.factorial := by
    rw [pow_add]
    exact mul_dvd_mul_left _ hdvd_div3
  have hexp : e ≤ n - j + j / 3 := by omega
  exact (Nat.pow_dvd_pow 3 hexp).trans hmul

/-- **Case `p = 3` vanishing theorem for `A179929`:**
For every `e` and `n ≥ 3 * e`, `a179929 n ≡ 0 [ZMOD (3 ^ e : ℤ)]`. -/
theorem a179929_mod_pow3_eq_zero {e n : ℕ} (hn : 3 * e ≤ n) :
    a179929 n ≡ 0 [ZMOD ((3 ^ e : ℕ) : ℤ)] := by
  rw [Int.modEq_zero_iff_dvd]
  unfold a179929
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun j hj => ?_) _
  simp only [Finset.mem_Icc] at hj
  have h1 : ((3 ^ e : ℕ) : ℤ) ∣ (3 : ℤ) ^ (n - j) * (j.factorial : ℤ) := by
    exact_mod_cast a179929_val3_lemma hn hj.2
  have h2 : (3 : ℤ) ^ (n - j) * (j.factorial : ℤ) ∣ (3 : ℤ) ^ (n - j) * stirlingFact n j :=
    mul_dvd_mul_left _ (factorial_dvd_stirlingFact n j)
  have h3 : (-2 : ℤ) ^ j * (3 : ℤ) ^ (n - j) * stirlingFact n j =
      (-2 : ℤ) ^ j * ((3 : ℤ) ^ (n - j) * stirlingFact n j) := by ring
  rw [h3]
  exact dvd_mul_of_dvd_right (h1.trans h2) _

/-- **Case `p = 2, e = 1` vanishing theorem for `A179929`:**
For every `n`, `a179929 n ≡ 0 [ZMOD 2]`. -/
theorem a179929_mod_two_eq_zero (n : ℕ) : a179929 n ≡ 0 [ZMOD 2] := by
  rw [Int.modEq_zero_iff_dvd]
  unfold a179929
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun j hj => ?_) _
  simp only [Finset.mem_Icc] at hj
  have h2 : (2 : ℤ) ∣ (-2 : ℤ) ^ j := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [pow_succ']
    exact ⟨-((-2 : ℤ) ^ j'), by ring⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _

/-- **Case `p ≠ 3` prime-power periodicity theorem for `A179929`:**
For any prime `p ≠ 3`, `e ≥ 1`, `T` with `carmichaelPrimePow p e ∣ T`,
and all `n ≥ e`, `a179929 (n + T) ≡ a179929 n [ZMOD (p ^ e : ℤ)]`. -/
theorem a179929_periodic_mod_prime_pow_ne3 {p e T n : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3) (he : 1 ≤ e)
    (hT : carmichaelPrimePow p e ∣ T) (hn : e ≤ n) :
    a179929 (n + T) ≡ a179929 n [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  by_cases h21 : p = 2 ∧ e = 1
  · obtain ⟨rfl, rfl⟩ := h21
    simpa using (a179929_mod_two_eq_zero (n + T)).trans (a179929_mod_two_eq_zero n).symm
  · have hnd3 : ¬ (p : ℤ) ∣ (-3 : ℤ) := by
      intro h
      have h3 : (p : ℤ) ∣ (3 : ℤ) := dvd_neg.mp h
      have h3N : p ∣ 3 := by exact_mod_cast h3
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3N)
    have hpow3 : (-3 : ℤ) ^ T ≡ 1 [ZMOD ((p ^ e : ℕ) : ℤ)] :=
      int_pow_carmichael_modEq_one hp he hT hnd3
    let M := p * e - 1
    have hM_cop : Nat.Coprime (3 ^ M) (p ^ e) := by
      have h3p : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm
      exact h3p.pow M e
    have hmul_id : ∀ m : ℕ, (3 : ℤ) ^ M * a179929 m ≡
        (-3 : ℤ) ^ m * ∑ j ∈ Finset.Icc 1 M, (-2 : ℤ) ^ j * (3 : ℤ) ^ (M - j) * stirlingFact m j
          [ZMOD ((p ^ e : ℕ) : ℤ)] := by
      intro m
      let B := max m M
      have h1 : (3 : ℤ) ^ M * a179929 m =
          (-1 : ℤ) ^ m * ∑ j ∈ Finset.Icc 1 B, (-2 : ℤ) ^ j * ((3 : ℤ) ^ M * (3 : ℤ) ^ (m - j)) * stirlingFact m j := by
        unfold a179929
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        have hsub : ∑ j ∈ Finset.Icc 1 m, (3 : ℤ) ^ M * ((-2 : ℤ) ^ j * (3 : ℤ) ^ (m - j) * stirlingFact m j) =
            ∑ j ∈ Finset.Icc 1 B, (3 : ℤ) ^ M * ((-2 : ℤ) ^ j * (3 : ℤ) ^ (m - j) * stirlingFact m j) := by
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun j hj hnot => ?_
          simp only [Finset.mem_Icc] at hj hnot
          rw [stirlingFact_eq_zero_of_lt m j (by omega), mul_zero, mul_zero]
        rw [hsub]
        refine Finset.sum_congr rfl fun j _ => by ring
      have htruncB : ∑ j ∈ Finset.Icc 1 B, (-2 : ℤ) ^ j * ((3 : ℤ) ^ M * (3 : ℤ) ^ (m - j)) * stirlingFact m j ≡
          ∑ j ∈ Finset.Icc 1 M, (-2 : ℤ) ^ j * ((3 : ℤ) ^ M * (3 : ℤ) ^ (m - j)) * stirlingFact m j
            [ZMOD ((p ^ e : ℕ) : ℤ)] := by
        let Smain := ∑ j ∈ Finset.Icc 1 M, (-2 : ℤ) ^ j * ((3 : ℤ) ^ M * (3 : ℤ) ^ (m - j)) * stirlingFact m j
        let Stail := ∑ j ∈ (Finset.Icc 1 B) \ (Finset.Icc 1 M),
          (-2 : ℤ) ^ j * ((3 : ℤ) ^ M * (3 : ℤ) ^ (m - j)) * stirlingFact m j
        have hdiff : ∑ j ∈ Finset.Icc 1 B, (-2 : ℤ) ^ j * ((3 : ℤ) ^ M * (3 : ℤ) ^ (m - j)) * stirlingFact m j =
            Smain + Stail := by
          dsimp only [Smain, Stail]
          rw [Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right (le_max_right _ _))]; ring
        have hzero : Stail ≡ 0 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
          rw [Int.modEq_zero_iff_dvd]
          refine Finset.dvd_sum fun j hj => ?_
          simp only [Finset.mem_sdiff, Finset.mem_Icc] at hj
          have hpe_pos : 1 ≤ p * e := by have := hp.two_le; nlinarith
          have hge : p * e ≤ j := by omega
          have hd1 : ((p ^ e : ℕ) : ℤ) ∣ (j.factorial : ℤ) := by
            exact_mod_cast prime_pow_dvd_factorial hp hge
          exact dvd_mul_of_dvd_right (hd1.trans (factorial_dvd_stirlingFact m j)) _
        rw [hdiff]
        have hsum := (Int.ModEq.refl Smain).add hzero
        rwa [add_zero] at hsum
      have hterm : ∑ j ∈ Finset.Icc 1 M, (-2 : ℤ) ^ j * ((3 : ℤ) ^ M * (3 : ℤ) ^ (m - j)) * stirlingFact m j =
          (3 : ℤ) ^ m * ∑ j ∈ Finset.Icc 1 M, (-2 : ℤ) ^ j * (3 : ℤ) ^ (M - j) * stirlingFact m j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        by_cases hjm : j ≤ m
        · have hexp : M + (m - j) = m + (M - j) := by omega
          calc (-2 : ℤ) ^ j * ((3 : ℤ) ^ M * (3 : ℤ) ^ (m - j)) * stirlingFact m j
              = (-2 : ℤ) ^ j * (3 : ℤ) ^ (M + (m - j)) * stirlingFact m j := by rw [pow_add]
            _ = (-2 : ℤ) ^ j * (3 : ℤ) ^ (m + (M - j)) * stirlingFact m j := by rw [hexp]
            _ = (3 : ℤ) ^ m * ((-2 : ℤ) ^ j * (3 : ℤ) ^ (M - j) * stirlingFact m j) := by rw [pow_add]; ring
        · rw [stirlingFact_eq_zero_of_lt m j (by omega)]; ring
      rw [h1]
      have hstep := (Int.ModEq.refl ((-1 : ℤ) ^ m)).mul htruncB
      rw [hterm] at hstep
      have hsign : (-1 : ℤ) ^ m * ((3 : ℤ) ^ m * ∑ j ∈ Finset.Icc 1 M, (-2 : ℤ) ^ j * (3 : ℤ) ^ (M - j) * stirlingFact m j) =
          (-3 : ℤ) ^ m * ∑ j ∈ Finset.Icc 1 M, (-2 : ℤ) ^ j * (3 : ℤ) ^ (M - j) * stirlingFact m j := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      rwa [hsign] at hstep
    have hmul_eq : (3 : ℤ) ^ M * a179929 (n + T) ≡ (3 : ℤ) ^ M * a179929 n [ZMOD ((p ^ e : ℕ) : ℤ)] := by
      refine (hmul_id (n + T)).trans ?_
      refine (Int.ModEq.mul ?_ ?_).trans (hmul_id n).symm
      · rw [pow_add]
        simpa using (Int.ModEq.refl ((-3 : ℤ) ^ n)).mul hpow3
      · refine int_modEq_sum fun j _ => ?_
        exact (Int.ModEq.refl _).mul (stirlingFact_periodic_mod_prime_pow hp he hT hn j)
    rw [Int.modEq_iff_dvd] at hmul_eq ⊢
    have hfac : (3 : ℤ) ^ M * (a179929 n - a179929 (n + T)) =
        (3 : ℤ) ^ M * a179929 n - (3 : ℤ) ^ M * a179929 (n + T) := by ring
    rw [← hfac] at hmul_eq
    have hcopZ : IsCoprime (((p ^ e : ℕ) : ℤ)) ((3 : ℤ) ^ M) := by
      have : Nat.Coprime (p ^ e) (3 ^ M) := hM_cop.symm
      exact_mod_cast this.isCoprime
    exact hcopZ.dvd_of_dvd_mul_left hmul_eq

/--
**OEIS A179929 Full Modular Periodicity Theorem (Peter Bala 2026, sharpened):**
For any `k ≥ 1`, let `T` satisfy `carmichaelPrimePow p (k.factorization p) ∣ T`
for every prime `p ∣ k` with `p ≠ 3` (in particular `T = λ(k / 3^{v_3(k)})`, which divides `φ(k)`).
Then for all `n` with `n ≥ k.factorization p` (for `p ≠ 3`) and `n ≥ 3 * k.factorization 3`,
`a179929 (n + T) ≡ a179929 n [ZMOD (k : ℤ)]`.
-/
theorem a179929_periodic_mod_k {k T n : ℕ} (hk : k ≠ 0)
    (hT : ∀ p ∈ k.primeFactors, p ≠ 3 → carmichaelPrimePow p (k.factorization p) ∣ T)
    (hn_ne3 : ∀ p ∈ k.primeFactors, p ≠ 3 → k.factorization p ≤ n)
    (hn_3 : 3 * k.factorization 3 ≤ n) :
    a179929 (n + T) ≡ a179929 n [ZMOD (k : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hprod : (k : ℤ) = ∏ p ∈ k.primeFactors, ((p ^ k.factorization p : ℕ) : ℤ) := by
    have hkprod : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hk
    conv_lhs => rw [← hkprod]
    rw [Nat.cast_prod]
  rw [hprod]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    have hcop : (p ^ k.factorization p).Coprime (q ^ k.factorization q) :=
      ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
        (fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mp h))).pow _ _
    exact hcop.isCoprime
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have he : 1 ≤ k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hmod : a179929 (n + T) ≡ a179929 n [ZMOD ((p ^ k.factorization p : ℕ) : ℤ)] := by
      by_cases hp3 : p = 3
      · subst hp3
        exact (a179929_mod_pow3_eq_zero (by omega)).trans
          (a179929_mod_pow3_eq_zero hn_3).symm
      · exact a179929_periodic_mod_prime_pow_ne3 hprime hp3 he (hT p hp hp3) (hn_ne3 p hp hp3)
    exact Int.modEq_iff_dvd.mp hmod

end OEIS_CarmichaelPeriodicity

#print axioms OEIS_CarmichaelPeriodicity.prime_pow_dvd_factorial
#print axioms OEIS_CarmichaelPeriodicity.carmichaelPrimePow_dvd_totient
#print axioms OEIS_CarmichaelPeriodicity.int_pow_carmichael_modEq_one
#print axioms OEIS_CarmichaelPeriodicity.int_pow_periodic_mod_prime_pow
#print axioms OEIS_CarmichaelPeriodicity.factorial_dvd_stirlingFact
#print axioms OEIS_CarmichaelPeriodicity.stirlingFact_eq_zero_of_lt
#print axioms OEIS_CarmichaelPeriodicity.a006531_periodic_mod_prime_pow
#print axioms OEIS_CarmichaelPeriodicity.a006531_periodic_mod_k
#print axioms OEIS_CarmichaelPeriodicity.a179929_val3_lemma
#print axioms OEIS_CarmichaelPeriodicity.a179929_mod_pow3_eq_zero
#print axioms OEIS_CarmichaelPeriodicity.a179929_periodic_mod_prime_pow_ne3
#print axioms OEIS_CarmichaelPeriodicity.a179929_periodic_mod_k
