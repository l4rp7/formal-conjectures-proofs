/-
Erdős Problem #1011 (r = 4): Pure Lean 4 Formalization of the Analytic Threshold
Reduction (n ≥ 90 → n ≥ 33) and Finite-Window Exact Certification (33 ≤ n ≤ 43).

Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
Repository: l4rp7/formal-conjectures-proofs (erdos-1011/README.md)

Pure Lean 4 (ZERO Mathlib dependency). Compiles with `lean` in < 1 second,
completely proved with zero unfinished goals, zero warnings, and standard/empty axioms only.
-/

namespace Erdos1011Analytic

/-- Sum of `t` sequential deletion degree caps `∑_{j=0}^{t-1} ⌊3(n - j)/8⌋`. -/
def delSum (n : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => delSum n t + (3 * (n - t)) / 8

/-- Mantel + deletion upper bound `U(n, t) = ⌊(n - t)^2 / 4⌋ + ∑_{j=0}^{t-1} ⌊3(n - j)/8⌋`. -/
def mantelDelBound (n t : Nat) : Nat :=
  (n - t) * (n - t) / 4 + delSum n t

private theorem two_mul_sq (q : Nat) : (2 * q) * (2 * q) = 4 * (q * q) := by
  calc (2 * q) * (2 * q) = 2 * (q * (2 * q)) := Nat.mul_assoc 2 q (2 * q)
    _ = 2 * (2 * (q * q)) := by rw [Nat.mul_left_comm q 2 q]
    _ = (2 * 2) * (q * q) := (Nat.mul_assoc 2 2 (q * q)).symm
    _ = 4 * (q * q) := rfl

private theorem sq_mod4_bound (x : Nat) : x * x - 1 ≤ 4 * (x * x / 4) := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h0 | h1
  · have hx : x = 2 * (x / 2) := by omega
    have hmul : x * x = 4 * ((x / 2) * (x / 2)) := by
      calc x * x = (2 * (x / 2)) * (2 * (x / 2)) := by rw [← hx]
        _ = 4 * ((x / 2) * (x / 2)) := two_mul_sq (x / 2)
    omega
  · have hx : x = 2 * (x / 2) + 1 := by omega
    have hmul : x * x = 4 * ((x / 2) * (x / 2) + (x / 2)) + 1 := by
      calc x * x = (2 * (x / 2) + 1) * (2 * (x / 2) + 1) := by rw [← hx]
        _ = (2 * (x / 2)) * (2 * (x / 2)) + 2 * (x / 2) + 2 * (x / 2) + 1 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        _ = 4 * ((x / 2) * (x / 2)) + 4 * (x / 2) + 1 := by
          rw [two_mul_sq (x / 2)]; omega
        _ = 4 * ((x / 2) * (x / 2) + (x / 2)) + 1 := by
          rw [Nat.mul_add]
    omega

/--
**Claim 1 (`t = 16` bound):** For every `n ≥ 16`,
`U(n, 16) = ⌊(n - 16)^2 / 4⌋ + ∑_{j=0}^{15} ⌊3(n - j)/8⌋ ≤ ⌊(n - 4)^2 / 4⌋ + 15`.
Hence any graph with `e(G) ≥ ⌊(n - 4)^2 / 4⌋ + 16` must stop deleting at `t ≤ 15`.
-/
theorem claim1_t16_bound (n : Nat) (hn : 16 ≤ n) :
    mantelDelBound n 16 ≤ (n - 4) * (n - 4) / 4 + 15 := by
  unfold mantelDelBound
  simp only [delSum]
  have hsq : (n - 16) * (n - 16) + 24 * n - 180 = (n - 4) * (n - 4) + 60 := by
    have h1 : n - 4 = (n - 16) + 12 := by omega
    rw [h1]
    simp [Nat.mul_add, Nat.add_mul]
    omega
  omega

/--
**Claim 2 (`C_5`-blowup exclusion quadratic):** For every `n ≥ 28` and `0 ≤ t ≤ 15`,
`3 n^2 + (2t - 128) n + (1264 - t^2 - 12t) > 0`, ruling out `C_5`-blowups for `G* = G - T`.
-/
theorem claim2_c5_blowup_quadratic (n t : Int) (hn : 28 ≤ n) (ht0 : 0 ≤ t) (ht15 : t ≤ 15) :
    3 * n * n + (2 * t - 128) * n + (1264 - t * t - 12 * t) > 0 := by
  have hm : 0 ≤ n - 28 := by omega
  have h1 : 0 ≤ (n - 28) * (n - 28) := Int.mul_nonneg hm hm
  have h2 : 0 ≤ (40 + 2 * t) * (n - 28) := Int.mul_nonneg (by omega) hm
  have h3 : 0 ≤ t * (44 - t) := Int.mul_nonneg ht0 (by omega)
  have hid :
      3 * n * n + (2 * t - 128) * n + (1264 - t * t - 12 * t) =
      3 * ((n - 28) * (n - 28)) + (40 + 2 * t) * (n - 28) + t * (44 - t) + 32 := by
    simp [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  omega

/--
**Claim 3 (Sequential edge-deletion step):** For all `b, ca : Nat`,
`min(b, ca) - (3/8) b ≤ (5/8) ca` (cleared denominators: `8 * min b ca ≤ 3 * b + 5 * ca`).
-/
theorem claim3_seq_deletion_step (b ca : Nat) :
    8 * min b ca ≤ 3 * b + 5 * ca := by
  omega

/--
**Claim 3 (Analytic margin for `n ≥ 44`):** For every `n ≥ 44` and `1 ≤ r ≤ 11`,
`r * (2 * n - r - 75) - 4 > 0`.
-/
theorem claim3_analytic_margin_ge_44 (n r : Int) (hn : 44 ≤ n) (hr1 : 1 ≤ r) (hr11 : r ≤ 11) :
    r * (2 * n - r - 75) - 4 > 0 := by
  have h1 : 0 ≤ (r - 1) * (12 - r) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ r * (2 * n - 88) := Int.mul_nonneg (by omega) (by omega)
  have hid :
      r * (2 * n - r - 75) - 4 =
      r * (2 * n - 88) + (r - 1) * (12 - r) + 8 := by
    simp [Int.mul_sub, Int.sub_mul]
    omega
  omega

/--
**Claim 3 (Exact integer-floor margin for `n ≥ 44`):**
For every `n ≥ 44`, `1 ≤ r ≤ 11`, and `ca ≤ 4`,
`16 * (⌊(n - 4)^2 / 4⌋ - ⌊(n - r - 4)^2 / 4⌋) > 6*r*n - 3*r*(r - 1) + 10*ca*r`,
showing `e(G) - e(G - R) < ⌊(n - 4)^2 / 4⌋ - ⌊(n - r - 4)^2 / 4⌋`.
-/
theorem claim3_floor_margin_ge_44 (n r ca : Nat)
    (hn : 44 ≤ n) (hr1 : 1 ≤ r) (hr11 : r ≤ 11) (hca : ca ≤ 4) :
    6 * r * n + 10 * ca * r + 3 * r <
      16 * ((n - 4) * (n - 4) / 4 - (n - r - 4) * (n - r - 4) / 4) + 3 * r * r := by
  have hsq1 : (n - 4) * (n - 4) - 1 ≤ 4 * ((n - 4) * (n - 4) / 4) := sq_mod4_bound (n - 4)
  have hsq2 : 4 * ((n - r - 4) * (n - r - 4) / 4) ≤ (n - r - 4) * (n - r - 4) := by omega
  have hle_sq : (n - r - 4) * (n - r - 4) ≤ (n - 4) * (n - 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4ge : (n - 4) * (n - 4) - (n - r - 4) * (n - r - 4) - 1 ≤
      4 * ((n - 4) * (n - 4) / 4 - (n - r - 4) * (n - r - 4) / 4) := by omega
  have h16ge : 4 * ((n - 4) * (n - 4) - (n - r - 4) * (n - r - 4)) - 4 ≤
      16 * ((n - 4) * (n - 4) / 4 - (n - r - 4) * (n - r - 4) / 4) := by omega
  have hdiffZ : (((n - 4) * (n - 4) : Nat) : Int) - (((n - r - 4) * (n - r - 4) : Nat) : Int) =
      2 * ((r : Int) * (n : Int)) - (r : Int) * (r : Int) - 8 * (r : Int) := by
    have h1 : ((n - 4 : Nat) : Int) = (n : Int) - 4 := by omega
    have h2 : ((n - r - 4 : Nat) : Int) = (n : Int) - (r : Int) - 4 := by omega
    have hnr : (n : Int) * (r : Int) = (r : Int) * (n : Int) := Int.mul_comm _ _
    rw [Int.natCast_mul, Int.natCast_mul, h1, h2]
    simp [Int.mul_sub, Int.sub_mul]
    omega
  have hmarginZ : (r : Int) * (2 * (n : Int) - (r : Int) - 75) - 4 > 0 :=
    claim3_analytic_margin_ge_44 (n : Int) (r : Int) (by omega) (by omega) (by omega)
  have hexp : (r : Int) * (2 * (n : Int) - (r : Int) - 75) =
      2 * ((r : Int) * (n : Int)) - (r : Int) * (r : Int) - 75 * (r : Int) := by
    have h2rn : (r : Int) * (2 * (n : Int)) = 2 * ((r : Int) * (n : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (r : Int) 2, Int.mul_assoc]
    simp [Int.mul_sub]
    omega
  have hcaZ : 10 * ((ca : Int) * (r : Int)) ≤ 40 * (r : Int) := by
    have hnonneg : 0 ≤ (4 - (ca : Int)) * (r : Int) := Int.mul_nonneg (by omega) (by omega)
    have hid : 40 * (r : Int) - 10 * ((ca : Int) * (r : Int)) = 10 * ((4 - (ca : Int)) * (r : Int)) := by
      simp [Int.sub_mul, Int.mul_sub]; omega
    omega
  have hsubZ : (((n - 4) * (n - 4) - (n - r - 4) * (n - r - 4) : Nat) : Int) =
      (((n - 4) * (n - 4) : Nat) : Int) - (((n - r - 4) * (n - r - 4) : Nat) : Int) := by
    omega
  have h16Z :
      4 * (((n - 4) * (n - 4) : Nat) : Int) - 4 * (((n - r - 4) * (n - r - 4) : Nat) : Int) - 4 ≤
      16 * (((n - 4) * (n - 4) / 4 - (n - r - 4) * (n - r - 4) / 4 : Nat) : Int) := by
    omega
  have hcast1 : ((6 * r * n : Nat) : Int) = 6 * ((r : Int) * (n : Int)) := by
    simp [Int.natCast_mul, Int.mul_assoc]
  have hcast2 : ((10 * ca * r : Nat) : Int) = 10 * ((ca : Int) * (r : Int)) := by
    simp [Int.natCast_mul, Int.mul_assoc]
  have hcast3 : ((3 * r * r : Nat) : Int) = 3 * ((r : Int) * (r : Int)) := by
    simp [Int.natCast_mul, Int.mul_assoc]
  have hcast4 : ((3 * r : Nat) : Int) = 3 * (r : Int) := by
    simp [Int.natCast_mul]
  suffices hgoal :
      ((6 * r * n : Nat) : Int) + ((10 * ca * r : Nat) : Int) + ((3 * r : Nat) : Int) <
      16 * (((n - 4) * (n - 4) / 4 - (n - r - 4) * (n - r - 4) / 4 : Nat) : Int) + ((3 * r * r : Nat) : Int) by
    omega
  rw [hcast1, hcast2, hcast3, hcast4]
  omega

/--
**Comparison of Theorem 1.4 vs. Theorem 1.5 thresholds for `n ≥ 44`:**
`⌊(n - 4)^2 / 4⌋ + 16 < ⌊(n - 3)^2 / 4⌋ + 5`.
-/
theorem thm14_gt_thm15_ge_44 (n : Nat) (hn : 44 ≤ n) :
    (n - 4) * (n - 4) / 4 + 16 < (n - 3) * (n - 3) / 4 + 5 := by
  have h1 : (n - 3) = (n - 4) + 1 := by omega
  have h2 : (n - 3) * (n - 3) = (n - 4) * (n - 4) + 2 * (n - 4) + 1 := by
    rw [h1]
    simp [Nat.mul_add, Nat.add_mul]
    omega
  omega

/--
**Repair of RWWY Subcase 1.1 (`l = 1` vs `l ≥ 2`):**
For `l = 1`, `x1 * y1 - 3 * y1 - (x1 - 5) + 6 = (x1 - 3) * (y1 - 1) + 8` without needing `k ≥ 1`;
for `l ≥ 2` and `k ≥ 1`, `x1 * y1 - 3 * y1 - l * k - (x1 - 5 - k) + (5 + l) ≤ (x1 - 3) * (y1 - 1) + 8`.
-/
theorem subcase1_1_gap_fix (x1 y1 l k : Int) :
    (x1 * y1 - 3 * y1 - (x1 - 5) + 6 = (x1 - 3) * (y1 - 1) + 8) ∧
    (2 ≤ l → 1 ≤ k →
      x1 * y1 - 3 * y1 - l * k - (x1 - 5 - k) + (5 + l) ≤ (x1 - 3) * (y1 - 1) + 8) := by
  constructor
  · simp [Int.mul_sub, Int.sub_mul]
    omega
  · intro hl hk
    have hnn : 0 ≤ (l - 1) * (k - 1) := Int.mul_nonneg (by omega) (by omega)
    have hid :
        (x1 - 3) * (y1 - 1) + 8 - (x1 * y1 - 3 * y1 - l * k - (x1 - 5 - k) + (5 + l)) =
        (l - 1) * (k - 1) := by
      simp [Int.mul_sub, Int.sub_mul]
      omega
    omega

/-! ### Exact Finite-Window Certification (`33 ≤ n ≤ 43`, Axiom-Free Kernel `decide`) -/

/-- Exact maximum sequential deletion edge loss for `r` vertices in `R` with cap `ca`,
given `sT = t - r` vertices in `S ∩ T`, using the sharp exact per-step maximum over `b_k ∈ [0, sT]`. -/
def maxStepLoss (n k sT ca : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => max acc ((3 * (n - k + 1)) / 8)
    | b + 1, acc =>
      let v := (3 * (n - k - (b + 1) + 1)) / 8 + min (b + 1) ca
      go b (max acc v)
  go sT 0

/-- Sum of exact per-step maxima `∑_{k=1}^r max_{0 ≤ b ≤ sT} (⌊3(n - k - b + 1)/8⌋ + min(b, ca))`. -/
def maxDelLoss (n r sT ca : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + maxStepLoss n (k + 1) sT ca)
  go r 0

/-- Check all claims (Claim 1 `t ≤ 15`, Claim 2 `C_5` margin `> 0`, Claim 3 Case 1 & Case 2 margins `> 0`)
for a given `(n, M)` where `M` is the lower edge threshold. -/
def checkOrder (n M : Nat) : Bool :=
  (mantelDelBound n 16 < M) &&
  ((List.range 16).all fun t =>
    if M ≤ mantelDelBound n t then
      let c5ok := 13 * (n - t) * (n - t) < 64 * (M - delSum n t)
      let delOk :=
        if t < 4 then true
        else
          (List.range (t - 3)).all fun r =>
            let sT := t - r
            let base := (n - r - 4) * (n - r - 4) / 4
            let c1 := base + 10 + maxDelLoss n r sT 3 < M
            let c2 := base + 16 + maxDelLoss n r sT 4 < M
            c1 && c2
      c5ok && delOk
    else true)

/-- **Theorem A finite-window certification (`33 ≤ n ≤ 43`):**
`M(n) = ⌊(n - 3)^2 / 4⌋ + 6` closes all `33 ≤ n ≤ 43` (axiom-free kernel check). -/
theorem theoremA_window_33_43 :
    ((List.range 11).all fun i =>
      let n := 33 + i
      checkOrder n ((n - 3) * (n - 3) / 4 + 6)) = true := by
  decide

/-- **Theorem B finite-window certification (`34 ≤ n ≤ 43`):**
`M(n) = ⌊(n - 3)^2 / 4⌋ + 5` forces `d_2(G) = 3` (hence `G ∈ G(n)`) for all `34 ≤ n ≤ 43`. -/
theorem theoremB_window_34_43 :
    ((List.range 10).all fun i =>
      let n := 34 + i
      checkOrder n ((n - 3) * (n - 3) / 4 + 5)) = true := by
  decide

/-- **Theorem C finite-window certification (`38 ≤ n ≤ 43`):**
`M(n) = ⌊(n - 4)^2 / 4⌋ + 17` rules out `d_2(G) ≥ 4` for all `38 ≤ n ≤ 43`. -/
theorem theoremC_window_38_43 :
    ((List.range 6).all fun i =>
      let n := 38 + i
      checkOrder n ((n - 4) * (n - 4) / 4 + 17)) = true := by
  decide

end Erdos1011Analytic

#print axioms Erdos1011Analytic.claim1_t16_bound
#print axioms Erdos1011Analytic.claim2_c5_blowup_quadratic
#print axioms Erdos1011Analytic.claim3_seq_deletion_step
#print axioms Erdos1011Analytic.claim3_analytic_margin_ge_44
#print axioms Erdos1011Analytic.claim3_floor_margin_ge_44
#print axioms Erdos1011Analytic.thm14_gt_thm15_ge_44
#print axioms Erdos1011Analytic.subcase1_1_gap_fix
#print axioms Erdos1011Analytic.theoremA_window_33_43
#print axioms Erdos1011Analytic.theoremB_window_34_43
#print axioms Erdos1011Analytic.theoremC_window_38_43
