/-!
# Ouyang's All-Prime One-Sided Restricted Sumset Conjecture (Conjecture 1.13, Mathematika 2025)
## Pure Lean 4 (v4.33.1, Zero External Dependencies) Breakthrough Formalization

Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
Target: Minghui Ouyang, "On restricted sumsets with bounded degree relations",
        Mathematika 71 (2025), no. 4, e70045 (doi:10.1112/mtk.70045, arXiv:2503.09121),
        Conjecture 1.13 (all-prime statement; tracked OPEN on Left to Solve).

### Conjecture 1.13 (Ouyang, 2025):
For every prime p, all nonempty A, B ⊆ F_p with |B| ≤ |A| and |A| + 2|B| ≤ p,
and every function f : B → A:
    |A +_f B| := |{ a + b : a ∈ A, b ∈ B, a ≠ f(b) }| ≥ |A| + |B| - 3.

### Verified Theorems in this File (Zero Mathlib, Standard Axioms Only):
1. `pollard_theorem_subcritical`: Full zero-Mathlib proof of Pollard's Theorem (1974)
   in F_p for |A| + |B| ≤ p via Dyson's (A₁, B₁) + (A₂, B₂) representation split.
2. `ouyang_pollard_all_primes` & `ouyang_card_B_le_three`:
   Unconditional all-prime bound t * (|A| + |B| - t) ≤ t * |A +_f B| + |B| for all
   1 ≤ t ≤ |B|, and complete all-prime resolution of Conjecture 1.13 for all |B| ≤ 3.
3. `cauchy_davenport` & `ouyang_small_image_le_two`:
   Full zero-Mathlib Cauchy–Davenport theorem in F_p, and complete all-prime resolution
   of Conjecture 1.13 for arbitrary |B| whenever |im(f)| ≤ 2.
4. `ouyang_two_element_rigidity` & `ouyang_sidon_all_primes`:
   Exact difference-set rigidity dichotomy for all primes p: either Conjecture 1.13 holds,
   or (|B - B| - 1) * (|A| + 2 - |B|) ≤ |A| * (|A| - 1). Yields an unconditional all-prime
   resolution for all Sidon sets B satisfying |B|(|B|-1)(|A|+2-|B|) > |A|(|A|-1).
5. `two_element_obstruction_family`:
   Exact infinite punctured-AP family (for every b ≥ 5 and every prime p ≥ 4b - 4)
   satisfying |B| ≤ |A| and |A| + 2|B| ≤ p yet max_{b₁,b₂ ∈ B} |A + {b₁, b₂}| ≤ |A| + |B| - 2,
   proving that the two-element subset strategy fails for all |B| ≥ 5.
-/

namespace OuyangRestrictedSumsets

/-! ## Section 1: Primality, Euclid's Lemma, and Modular Arithmetic on `Fin p` -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1

private theorem dvd_sub_of_dvd_add_right {p x y : Nat} (h1 : p ∣ x + y) (h2 : p ∣ y) : p ∣ x := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 - k2, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem prime_not_dvd_mul_lt {p b : Nat} (hp : IsPrime p) (hnb : ¬ p ∣ b) :
    ∀ a : Nat, 0 < a → a < p → ¬ p ∣ a * b := by
  intro a
  refine Nat.strongRecOn a ?_
  intro a ih ha0 hap hdiv
  let r := p % a
  let q := p / a
  have hqr : r + a * q = p := by
    have h := Nat.mod_add_div p a
    simpa [r, q] using h
  by_cases hr0 : r = 0
  · have hadvd : a ∣ p := ⟨q, by omega⟩
    rcases hp.2 a hadvd with ha1 | hap_eq
    · rw [ha1] at hdiv
      simp at hdiv
      exact hnb hdiv
    · rw [hap_eq] at hap
      exact Nat.lt_irrefl p hap
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hrlt : r < a := Nat.mod_lt p ha0
    have hrp : r < p := Nat.lt_trans hrlt hap
    have hpb : p ∣ r * b + q * (a * b) := by
      have heq : r * b + q * (a * b) = p * b := by
        calc r * b + q * (a * b)
            = r * b + (a * q) * b := by
              rw [← Nat.mul_assoc, Nat.mul_comm q a]
          _ = (r + a * q) * b := (Nat.add_mul r (a * q) b).symm
          _ = p * b := by rw [hqr]
      rw [heq]
      exact ⟨b, rfl⟩
    have hqab : p ∣ q * (a * b) := Nat.dvd_trans hdiv (Nat.dvd_mul_left (a * b) q)
    have hrb : p ∣ r * b := dvd_sub_of_dvd_add_right hpb hqab
    exact ih r hrlt hrpos hrp hrb

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · by_cases hb : p ∣ b
    · exact Or.inr hb
    · exfalso
      let r := a % p
      have hrlt : r < p := Nat.mod_lt a hp.pos
      have hr0 : 0 < r := by
        by_cases h0 : r = 0
        · exact False.elim (ha (Nat.dvd_of_mod_eq_zero h0))
        · exact Nat.pos_of_ne_zero h0
      have hq : r + p * (a / p) = a := Nat.mod_add_div a p
      have hrb : p ∣ r * b := by
        have hsum : p ∣ r * b + p * ((a / p) * b) := by
          have heq : r * b + p * ((a / p) * b) = a * b := by
            calc r * b + p * ((a / p) * b)
                = r * b + (p * (a / p)) * b := by rw [Nat.mul_assoc]
              _ = (r + p * (a / p)) * b := (Nat.add_mul r (p * (a / p)) b).symm
              _ = a * b := by rw [hq]
          rw [heq]
          exact h
        exact dvd_sub_of_dvd_add_right hsum (Nat.dvd_mul_right p ((a / p) * b))
      exact prime_not_dvd_mul_lt hp hb r hr0 hrlt hrb

def addMod {p : Nat} (x y : Fin p) : Fin p :=
  ⟨(x.val + y.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

def subMod {p : Nat} (x y : Fin p) : Fin p :=
  ⟨(x.val + (p - y.val)) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

theorem addMod_comm {p : Nat} (x y : Fin p) : addMod x y = addMod y x := by
  apply Fin.ext
  simp [addMod, Nat.add_comm]

theorem addMod_assoc {p : Nat} (x y z : Fin p) :
    addMod (addMod x y) z = addMod x (addMod y z) := by
  apply Fin.ext
  simp only [addMod]
  rw [Nat.add_mod ((x.val + y.val) % p) z.val, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod x.val ((y.val + z.val) % p), Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]

theorem subMod_addMod_cancel {p : Nat} (x y : Fin p) :
    addMod (subMod x y) y = x := by
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [addMod, subMod]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : x.val + (p - y.val) + y.val = x.val + p := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem addMod_subMod_cancel {p : Nat} (x y : Fin p) :
    subMod (addMod x y) y = x := by
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [addMod, subMod]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : x.val + y.val + (p - y.val) = x.val + p := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem subMod_addMod_right {p : Nat} (s a b : Fin p) :
    addMod (subMod s a) b = subMod (addMod s b) a := by
  apply Fin.ext
  simp only [addMod, subMod]
  rw [Nat.add_mod ((s.val + (p - a.val)) % p), Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod ((s.val + b.val) % p), Nat.mod_mod, ← Nat.add_mod]
  have h : s.val + (p - a.val) + b.val = s.val + b.val + (p - a.val) := by omega
  rw [h]

theorem addMod_subMod_eq {p : Nat} (a b c : Fin p) :
    addMod a (subMod b c) = subMod (addMod a b) c := by
  rw [addMod_comm a (subMod b c), subMod_addMod_right, addMod_comm b a]

theorem subMod_subMod_cancel {p : Nat} (s a : Fin p) :
    subMod s (subMod s a) = a := by
  have h : addMod (subMod s (subMod s a)) (subMod s a) = addMod a (subMod s a) := by
    rw [subMod_addMod_cancel, addMod_comm, subMod_addMod_cancel]
  have h2 := congrArg (fun z => subMod z (subMod s a)) h
  simpa [addMod_subMod_cancel] using h2

theorem addMod_left_inj {p : Nat} {a b c : Fin p} (h : addMod a c = addMod b c) : a = b := by
  have h2 := congrArg (fun z => subMod z c) h
  simpa [addMod_subMod_cancel] using h2

theorem addMod_right_inj {p : Nat} {a b c : Fin p} (h : addMod c a = addMod c b) : a = b := by
  rw [addMod_comm c a, addMod_comm c b] at h
  exact addMod_left_inj h

theorem subMod_eq_zero_iff {p : Nat} (x y : Fin p) :
    (subMod x y).val = 0 ↔ x = y := by
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · intro h
    have h0 : subMod x y = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hx⟩ := Fin.ext h
    have h1 := congrArg (fun z => addMod z y) h0
    rw [subMod_addMod_cancel] at h1
    apply Fin.ext
    have := congrArg Fin.val h1
    simpa [addMod, Nat.mod_eq_of_lt hy] using this
  · rintro rfl
    simp only [subMod]
    have h : x.val + (p - x.val) = p := by omega
    rw [h, Nat.mod_self]

theorem inv_flip_e {p : Nat} (s e a : Fin p) :
    addMod (subMod s (addMod (subMod s a) e)) e = a := by
  have h1 : addMod (subMod s (addMod (subMod s a) e)) (addMod (subMod s a) e) = s :=
    subMod_addMod_cancel s _
  have h2 : addMod (addMod (subMod s (addMod (subMod s a) e)) e) (subMod s a) =
      addMod a (subMod s a) := by
    calc addMod (addMod (subMod s (addMod (subMod s a) e)) e) (subMod s a)
        = addMod (subMod s (addMod (subMod s a) e)) (addMod e (subMod s a)) := addMod_assoc _ _ _
      _ = addMod (subMod s (addMod (subMod s a) e)) (addMod (subMod s a) e) := by rw [addMod_comm e]
      _ = s := h1
      _ = addMod (subMod s a) a := (subMod_addMod_cancel s a).symm
      _ = addMod a (subMod s a) := addMod_comm _ _
  exact addMod_left_inj h2

theorem inv_flip_e_sum {p : Nat} (s e a : Fin p) :
    subMod s (addMod (subMod s a) e) = subMod a e := by
  have h := inv_flip_e s e a
  have h2 := congrArg (fun z => subMod z e) h
  simpa [addMod_subMod_cancel] using h2

/-! ## Section 2: Finite Sums `sumFin`, Subsets `Fin p → Bool`, and Counting Primitives -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    rw [Nat.succ_mul]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    rw [Nat.mul_add]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero n
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_single {n : Nat} (x : Fin n) (c : Nat) :
    sumFin n (fun i => if i = x then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp only [sumFin]
    by_cases hx : x = Fin.last n
    · subst hx
      have h0 : sumFin n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq
            have := congrArg Fin.val heq
            simp [Fin.castSucc, Fin.last] at this
            omega
          simp [hne]
      simp [h0]
    · have hlt : x.val < n := by
        have := x.isLt
        have hne : x.val ≠ n := fun hv => hx (Fin.ext hv)
        omega
      let x' : Fin n := ⟨x.val, hlt⟩
      have hx' : x'.castSucc = x := Fin.ext rfl
      have hlast : Fin.last n ≠ x := fun h => hx h.symm
      have hsub : sumFin n (fun i : Fin n => if i.castSucc = x then c else 0) = c := by
        rw [sumFin_congr (g := fun i : Fin n => if i = x' then c else 0)]
        · exact ih x'
        · intro i
          by_cases hi : i = x'
          · subst hi; simp [hx']
          · have hne : i.castSucc ≠ x := by
              intro h
              exact hi (Fin.ext (by simpa [x'] using congrArg Fin.val h))
            simp [hi, hne]
      simp [hsub, hlast]

theorem sumFin_split_at {n : Nat} (f : Fin n → Nat) (x : Fin n) :
    sumFin n f = f x + sumFin n (fun i => if i = x then 0 else f i) := by
  have h : ∀ i : Fin n, f i = (if i = x then f x else 0) + (if i = x then 0 else f i) := by
    intro i
    by_cases hi : i = x
    · subst hi; simp
    · simp [hi]
  calc sumFin n f
      = sumFin n (fun i => (if i = x then f x else 0) + (if i = x then 0 else f i)) :=
        sumFin_congr h
    _ = sumFin n (fun i => if i = x then f x else 0) +
        sumFin n (fun i => if i = x then 0 else f i) := sumFin_add _ _
    _ = f x + sumFin n (fun i => if i = x then 0 else f i) := by rw [sumFin_single]

theorem sumFin_eq_zero_iff {n : Nat} {f : Fin n → Nat} :
    sumFin n f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    have hsplit := sumFin_split_at f i
    omega
  · intro h
    rw [sumFin_congr h]
    exact sumFin_zero n

theorem sumFin_pos_iff {n : Nat} {f : Fin n → Nat} :
    0 < sumFin n f ↔ ∃ i, 0 < f i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have hall : ∀ i, f i = 0 := by
      intro i
      by_cases hi : f i = 0
      · exact hi
      · exact False.elim (hne ⟨i, Nat.pos_of_ne_zero hi⟩)
    have := sumFin_eq_zero_iff.mpr hall
    omega
  · rintro ⟨i, hi⟩
    have hsplit := sumFin_split_at f i
    omega

theorem sumFin_le_of_eq_or_zero {n : Nat} (f : Fin n → Nat) (x : Fin n) :
    f x ≤ sumFin n f := by
  have h := sumFin_split_at f x
  omega

private def nnz {n : Nat} (f : Fin n → Nat) : Nat :=
  sumFin n (fun i => if f i = 0 then 0 else 1)

private theorem sumFin_bijective_aux {n : Nat} (e eInv : Fin n → Fin n)
    (hl : ∀ x, eInv (e x) = x) (hr : ∀ y, e (eInv y) = y) :
    ∀ k : Nat, ∀ f : Fin n → Nat, nnz f = k →
      sumFin n (fun x => f (e x)) = sumFin n f := by
  intro k
  induction k with
  | zero =>
    intro f h0
    have hall : ∀ y, f y = 0 := by
      intro y
      have hy : (if f y = 0 then 0 else 1) = 0 := sumFin_eq_zero_iff.mp h0 y
      by_cases hfy : f y = 0
      · exact hfy
      · simp [hfy] at hy
    rw [sumFin_congr (fun x => hall (e x)), sumFin_congr hall]
  | succ k ih =>
    intro f hk
    have hpos : 0 < nnz f := by omega
    obtain ⟨y0, hy0⟩ := sumFin_pos_iff.mp hpos
    have hfy0 : f y0 ≠ 0 := by
      intro h0
      simp [h0] at hy0
    let f' : Fin n → Nat := fun y => if y = y0 then 0 else f y
    have hnnz_f' : nnz f' = k := by
      have hsplit := sumFin_split_at (fun y => if f y = 0 then 0 else 1) y0
      have h1 : (if f y0 = 0 then 0 else 1) = 1 := by simp [hfy0]
      have h2 : sumFin n (fun y => if y = y0 then 0 else if f y = 0 then 0 else 1) = nnz f' := by
        apply sumFin_congr
        intro y
        by_cases hy : y = y0
        · simp [f', hy]
        · simp [f', hy]
      dsimp [nnz] at hk
      omega
    have hsplit_rhs := sumFin_split_at f y0
    have hsplit_lhs := sumFin_split_at (fun x => f (e x)) (eInv y0)
    have heq_f' : sumFin n (fun x => if x = eInv y0 then 0 else f (e x)) =
        sumFin n (fun x => f' (e x)) := by
      apply sumFin_congr
      intro x
      by_cases hx : x = eInv y0
      · subst hx; simp [f', hr y0]
      · have hne : e x ≠ y0 := fun h => hx (by rw [← hl x, h])
        simp [f', hx, hne]
    rw [hsplit_lhs, hr y0, heq_f', ih f' hnnz_f', hsplit_rhs]

theorem sumFin_bijective {n : Nat} (e eInv : Fin n → Fin n)
    (hl : ∀ x, eInv (e x) = x) (hr : ∀ y, e (eInv y) = y) (f : Fin n → Nat) :
    sumFin n (fun x => f (e x)) = sumFin n f :=
  sumFin_bijective_aux e eInv hl hr (nnz f) f rfl

def card {p : Nat} (A : Fin p → Bool) : Nat :=
  sumFin p (fun x => if A x then 1 else 0)

theorem card_le_p {p : Nat} (A : Fin p → Bool) : card A ≤ p := by
  calc card A
      ≤ sumFin p (fun _ => 1) := sumFin_le_sumFin (fun x => by cases A x <;> decide)
    _ = p := by rw [sumFin_const, Nat.mul_one]

theorem card_eq_p_iff {p : Nat} (A : Fin p → Bool) :
    card A = p ↔ ∀ x, A x = true := by
  constructor
  · intro h x
    cases hAx : A x
    · exfalso
      have hsplit := sumFin_split_at (fun i => if A i then 1 else 0) x
      have hrest : sumFin p (fun i => if i = x then 0 else if A i then 1 else 0) ≤
          sumFin p (fun i => if i = x then 0 else 1) :=
        sumFin_le_sumFin (fun i => by by_cases hi : i = x <;> cases A i <;> simp [hi])
      have hp1 : 1 + sumFin p (fun i => if i = x then 0 else 1) = p := by
        have := sumFin_split_at (fun _ : Fin p => 1) x
        rw [sumFin_const, Nat.mul_one] at this
        exact this.symm
      dsimp [card] at h
      simp [hAx] at hsplit
      omega
    · rfl
  · intro h
    dsimp [card]
    rw [sumFin_congr (g := fun _ => 1) (fun x => by simp [h x]), sumFin_const, Nat.mul_one]

theorem card_mono {p : Nat} {A B : Fin p → Bool} (h : ∀ x, A x = true → B x = true) :
    card A ≤ card B := by
  apply sumFin_le_sumFin
  intro x
  cases hA : A x
  · simp
  · simp [h x hA]

theorem card_pos_iff {p : Nat} (A : Fin p → Bool) :
    0 < card A ↔ ∃ x, A x = true := by
  rw [card, sumFin_pos_iff]
  constructor
  · rintro ⟨x, hx⟩
    cases hA : A x
    · simp [hA] at hx
    · exact ⟨x, hA⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by simp [hx]⟩

theorem card_ge_two_iff {p : Nat} (A : Fin p → Bool) :
    2 ≤ card A ↔ ∃ x y, x ≠ y ∧ A x = true ∧ A y = true := by
  constructor
  · intro h2
    obtain ⟨x, hx⟩ := (card_pos_iff A).mp (by omega)
    have hsplit := sumFin_split_at (fun i => if A i then 1 else 0) x
    dsimp [card] at h2
    simp [hx] at hsplit
    have hpos : 0 < sumFin p (fun i => if i = x then 0 else if A i then 1 else 0) := by omega
    obtain ⟨y, hy⟩ := sumFin_pos_iff.mp hpos
    by_cases hyx : y = x
    · simp [hyx] at hy
    · cases hAy : A y
      · simp [hyx, hAy] at hy
      · exact ⟨x, y, fun h => hyx h.symm, hx, hAy⟩
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hsplit := sumFin_split_at (fun i => if A i then 1 else 0) x
    have hle := sumFin_le_of_eq_or_zero (fun i => if i = x then 0 else if A i then 1 else 0) y
    have hyx : y ≠ x := fun h => hxy h.symm
    dsimp [card]
    simp [hx, hy, hyx] at hsplit hle
    omega

theorem card_union_inter {p : Nat} (A B : Fin p → Bool) :
    card (fun x => A x || B x) + card (fun x => A x && B x) = card A + card B := by
  dsimp [card]
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro x
  have h : ∀ b1 b2 : Bool,
      (if (b1 || b2) then 1 else 0) + (if (b1 && b2) then 1 else 0) =
      (if b1 then 1 else 0) + (if b2 then 1 else 0) := by decide
  exact h (A x) (B x)

theorem card_compl_inter {p : Nat} (A B : Fin p → Bool) :
    card (fun x => A x && !(B x)) + card (fun x => A x && B x) = card A := by
  dsimp [card]
  rw [← sumFin_add]
  apply sumFin_congr
  intro x
  have h : ∀ b1 b2 : Bool,
      (if (b1 && !b2) then 1 else 0) + (if (b1 && b2) then 1 else 0) =
      (if b1 then 1 else 0) := by decide
  exact h (A x) (B x)

theorem card_translate_add {p : Nat} (A : Fin p → Bool) (t : Fin p) :
    card (fun x => A (addMod x t)) = card A := by
  exact sumFin_bijective (fun x => addMod x t) (fun y => subMod y t)
    (fun x => addMod_subMod_cancel x t) (fun y => subMod_addMod_cancel y t)
    (fun x => if A x then 1 else 0)

theorem card_translate_sub {p : Nat} (A : Fin p → Bool) (t : Fin p) :
    card (fun x => A (subMod x t)) = card A := by
  exact sumFin_bijective (fun x => subMod x t) (fun y => addMod y t)
    (fun x => subMod_addMod_cancel x t) (fun y => addMod_subMod_cancel y t)
    (fun x => if A x then 1 else 0)

theorem card_sub_from {p : Nat} (A : Fin p → Bool) (s : Fin p) :
    card (fun x => A (subMod s x)) = card A := by
  exact sumFin_bijective (fun x => subMod s x) (fun y => subMod s y)
    (fun x => subMod_subMod_cancel s x) (fun y => subMod_subMod_cancel s y)
    (fun x => if A x then 1 else 0)

/-! ## Section 3: Sumsets, Representation Counts, and Ouyang's Conjecture Statement -/

def repCount {p : Nat} (A B : Fin p → Bool) (s : Fin p) : Nat :=
  sumFin p (fun a => if A a && B (subMod s a) then 1 else 0)

def sumset {p : Nat} (A B : Fin p → Bool) (s : Fin p) : Bool :=
  decide (0 < repCount A B s)

def restrictedSumset {p : Nat} (A B : Fin p → Bool) (f : Fin p → Fin p) (s : Fin p) : Bool :=
  decide (0 < sumFin p (fun b => if B b && A (subMod s b) && decide (subMod s b ≠ f b) then 1 else 0))

def diffSet {p : Nat} (B : Fin p → Bool) (d : Fin p) : Bool :=
  decide (0 < sumFin p (fun b => if B b && B (addMod b d) then 1 else 0))

/-- Exact statement of Ouyang's Conjecture 1.13 bound: |A| + |B| ≤ |A +_f B| + 3. -/
def OuyangBound {p : Nat} (A B : Fin p → Bool) (f : Fin p → Fin p) : Prop :=
  card A + card B ≤ card (restrictedSumset A B f) + 3

theorem mem_sumset_iff {p : Nat} (A B : Fin p → Bool) (s : Fin p) :
    sumset A B s = true ↔ ∃ a b, A a = true ∧ B b = true ∧ addMod a b = s := by
  simp only [sumset, decide_eq_true_eq, repCount, sumFin_pos_iff]
  constructor
  · rintro ⟨a, ha⟩
    cases hAa : A a
    · simp [hAa] at ha
    · cases hBs : B (subMod s a)
      · simp [hAa, hBs] at ha
      · exact ⟨a, subMod s a, hAa, hBs, by rw [addMod_comm, subMod_addMod_cancel]⟩
  · rintro ⟨a, b, hAa, hBb, hab⟩
    have hb : subMod s a = b := by
      rw [← hab, addMod_comm, addMod_subMod_cancel]
    exact ⟨a, by simp [hAa, hb, hBb]⟩

theorem mem_restrictedSumset_iff {p : Nat} (A B : Fin p → Bool) (f : Fin p → Fin p) (s : Fin p) :
    restrictedSumset A B f s = true ↔
      ∃ a b, A a = true ∧ B b = true ∧ a ≠ f b ∧ addMod a b = s := by
  simp only [restrictedSumset, decide_eq_true_eq, sumFin_pos_iff]
  constructor
  · rintro ⟨b, hb⟩
    cases hBb : B b
    · simp [hBb] at hb
    · cases hAs : A (subMod s b)
      · simp [hBb, hAs] at hb
      · by_cases hneq : subMod s b ≠ f b
        · exact ⟨subMod s b, b, hAs, hBb, hneq, subMod_addMod_cancel s b⟩
        · simp [hBb, hAs, hneq] at hb
  · rintro ⟨a, b, hAa, hBb, hneq, hab⟩
    have ha : subMod s b = a := by
      rw [← hab, addMod_subMod_cancel]
    exact ⟨b, by simp [hBb, ha, hAa, hneq]⟩

theorem mem_diffSet_iff {p : Nat} (B : Fin p → Bool) (d : Fin p) :
    diffSet B d = true ↔ ∃ b1 b2, B b1 = true ∧ B b2 = true ∧ subMod b2 b1 = d := by
  simp only [diffSet, decide_eq_true_eq, sumFin_pos_iff]
  constructor
  · rintro ⟨b1, hb1⟩
    cases hB1 : B b1
    · simp [hB1] at hb1
    · cases hB2 : B (addMod b1 d)
      · simp [hB1, hB2] at hb1
      · exact ⟨b1, addMod b1 d, hB1, hB2, by rw [addMod_comm, addMod_subMod_cancel]⟩
  · rintro ⟨b1, b2, hB1, hB2, hsub⟩
    have hb2 : addMod b1 d = b2 := by
      rw [← hsub, addMod_comm, subMod_addMod_cancel]
    exact ⟨b1, by simp [hB1, hb2, hB2]⟩

/-! ## Section 4: Theorem 1 — Full Zero-Mathlib Pollard's Theorem (1974) & All-Prime |B| ≤ 3 -/

def pollardSum {p : Nat} (A B : Fin p → Bool) (t : Nat) : Nat :=
  sumFin p (fun s => Nat.min (repCount A B s) t)

private def shiftStep {p : Nat} (hp : 0 < p) (a d : Fin p) (k : Nat) : Fin p :=
  ⟨(a.val + k * d.val) % p, Nat.mod_lt _ hp⟩

private theorem shiftStep_add_one {p : Nat} (hp : 0 < p) (a d : Fin p) (k : Nat) :
    addMod (shiftStep hp a d k) d = shiftStep hp a d (k + 1) := by
  apply Fin.ext
  simp only [addMod, shiftStep]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : a.val + k * d.val + d.val = a.val + (k + 1) * d.val := by
    rw [Nat.succ_mul, Nat.add_assoc]
  rw [h]

private theorem shiftStep_inj {p : Nat} (hp : IsPrime p) (a d : Fin p) (hd : d.val ≠ 0) :
    ∀ k1 k2 : Fin p, shiftStep hp.pos a d k1.val = shiftStep hp.pos a d k2.val → k1 = k2 := by
  intro k1 k2 heq
  have hmod : (a.val + k1.val * d.val) % p = (a.val + k2.val * d.val) % p :=
    congrArg Fin.val heq
  suffices h : k1.val = k2.val from Fin.ext h
  apply Classical.byContradiction
  intro hne
  have hd_not_dvd : ¬ p ∣ d.val := by
    intro hdvd
    have hlt := d.isLt
    rcases hdvd with ⟨q, hq⟩
    cases q with
    | zero => simp at hq; exact hd hq
    | succ q =>
      have : p ≤ d.val := by rw [hq, Nat.mul_succ]; omega
      omega
  have hdiff_dvd : ∀ u v : Nat, u < v → v < p →
      (a.val + u * d.val) % p = (a.val + v * d.val) % p → False := by
    intro u v huv hvp hmv
    have hsub : p ∣ (v - u) * d.val := by
      have h1 : (a.val + v * d.val) = (a.val + u * d.val) + (v - u) * d.val := by
        rw [Nat.sub_mul]
        have : u * d.val ≤ v * d.val := Nat.mul_le_mul_right d.val (Nat.le_of_lt huv)
        omega
      have h2 : ((a.val + u * d.val) + (v - u) * d.val) % p = (a.val + u * d.val) % p := by
        rw [← h1, hmv]
      have hmod0 : ((v - u) * d.val) % p = 0 := by
        have h3 := Nat.add_mod (a.val + u * d.val) ((v - u) * d.val) p
        rw [h2] at h3
        have hx := Nat.mod_lt (a.val + u * d.val) hp.pos
        have hy := Nat.mod_lt ((v - u) * d.val) hp.pos
        by_cases hsum : (a.val + u * d.val) % p + ((v - u) * d.val) % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h3; omega
        · have hlt2 : (a.val + u * d.val) % p + ((v - u) * d.val) % p - p < p := by omega
          have hsub_mod : ((a.val + u * d.val) % p + ((v - u) * d.val) % p) % p =
              (a.val + u * d.val) % p + ((v - u) * d.val) % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
          rw [hsub_mod] at h3; omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    rcases hp.dvd_mul hsub with hvu | hdd
    · rcases hvu with ⟨q, hq⟩
      cases q with
      | zero => simp at hq; omega
      | succ q =>
        have : p ≤ v - u := by rw [hq, Nat.mul_succ]; omega
        omega
    · exact hd_not_dvd hdd
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hdiff_dvd k1.val k2.val hlt k2.isLt hmod
  · exact hdiff_dvd k2.val k1.val hgt k1.isLt hmod.symm

private theorem exists_not_mem_shift {p : Nat} (hp : IsPrime p) (A : Fin p → Bool)
    (hAp : card A < p) (a d : Fin p) (hd : d.val ≠ 0) :
    ∃ k : Nat, k < p ∧ A (shiftStep hp.pos a d k) = false := by
  apply Classical.byContradiction
  intro hall
  have htrue : ∀ k : Fin p, A (shiftStep hp.pos a d k.val) = true := by
    intro k
    cases hA : A (shiftStep hp.pos a d k.val)
    · exact False.elim (hall ⟨k.val, k.isLt, hA⟩)
    · rfl
  have hle : ∀ m : Nat, m ≤ p →
      m ≤ sumFin p (fun x => if ∃ k : Nat, k < m ∧ shiftStep hp.pos a d k = x then
        (if A x then 1 else 0) else 0) := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hmp
      let xm := shiftStep hp.pos a d m
      have hxm_true : A xm = true := htrue ⟨m, hmp⟩
      have hxm_new : ¬ ∃ k : Nat, k < m ∧ shiftStep hp.pos a d k = xm := by
        rintro ⟨k, hkm, hkeq⟩
        have heq := shiftStep_inj hp a d hd ⟨k, Nat.lt_trans hkm hmp⟩ ⟨m, hmp⟩ hkeq
        have hval : k = m := congrArg Fin.val heq
        omega
      have hsplit_new := sumFin_split_at
        (fun x => if ∃ k : Nat, k < m + 1 ∧ shiftStep hp.pos a d k = x then
          (if A x then 1 else 0) else 0) xm
      have hsplit_old := sumFin_split_at
        (fun x => if ∃ k : Nat, k < m ∧ shiftStep hp.pos a d k = x then
          (if A x then 1 else 0) else 0) xm
      have hxm_in : ∃ k : Nat, k < m + 1 ∧ shiftStep hp.pos a d k = xm :=
        ⟨m, Nat.lt_succ_self m, rfl⟩
      have hrest :
          sumFin p (fun x => if x = xm then 0 else
            if ∃ k : Nat, k < m ∧ shiftStep hp.pos a d k = x then
              (if A x then 1 else 0) else 0) ≤
          sumFin p (fun x => if x = xm then 0 else
            if ∃ k : Nat, k < m + 1 ∧ shiftStep hp.pos a d k = x then
              (if A x then 1 else 0) else 0) := by
        apply sumFin_le_sumFin
        intro x
        by_cases hx : x = xm
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          split
          · rename_i hex
            rcases hex with ⟨k, hkm, hkeq⟩
            have hex' : ∃ k : Nat, k < m + 1 ∧ shiftStep hp.pos a d k = x :=
              ⟨k, Nat.lt_succ_of_lt hkm, hkeq⟩
            simp [hex']
          · exact Nat.zero_le _
      have hih := ih (Nat.le_of_succ_le hmp)
      simp only [hxm_in, hxm_true, hxm_new, ↓reduceIte] at hsplit_new hsplit_old
      omega
  have hp_le := hle p (Nat.le_refl p)
  have hle_card :
      sumFin p (fun x => if ∃ k : Nat, k < p ∧ shiftStep hp.pos a d k = x then
        (if A x then 1 else 0) else 0) ≤ card A := by
    apply sumFin_le_sumFin
    intro x
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  omega

/-- Prime cyclic transitivity: for nonempty `A` with `|A| < p` and `|B| ≥ 2`,
    there exists `e : Fin p` such that `1 ≤ |B ∩ (A - e)| < |B|`. -/
theorem exists_dyson_shift {p : Nat} (hp : IsPrime p) (A B : Fin p → Bool)
    (hA0 : 0 < card A) (hAp : card A < p) (hB2 : 2 ≤ card B) :
    ∃ e : Fin p, 1 ≤ card (fun y => B y && A (addMod y e)) ∧
                 card (fun y => B y && A (addMod y e)) < card B := by
  obtain ⟨a0, ha0⟩ := (card_pos_iff A).mp hA0
  obtain ⟨b1, b2, hb12, hb1, hb2⟩ := (card_ge_two_iff B).mp hB2
  let d := subMod b2 b1
  have hd : d.val ≠ 0 := by
    intro h0
    have := (subMod_eq_zero_iff b2 b1).mp h0
    exact hb12 this.symm
  obtain ⟨k0, _, hk0⟩ := exists_not_mem_shift hp A hAp a0 d hd
  have hex : ∀ m : Nat, A (shiftStep hp.pos a0 d m) = false →
      ∃ k : Nat, A (shiftStep hp.pos a0 d k) = true ∧ A (shiftStep hp.pos a0 d (k + 1)) = false := by
    intro m
    induction m with
    | zero =>
      intro hf
      have h0 : shiftStep hp.pos a0 d 0 = a0 := by
        apply Fin.ext
        simp [shiftStep, Nat.mod_eq_of_lt a0.isLt]
      rw [h0, ha0] at hf
      contradiction
    | succ m ih =>
      intro hf
      cases hm : A (shiftStep hp.pos a0 d m)
      · exact ih hm
      · exact ⟨m, hm, hf⟩
  obtain ⟨k, hkt, hkf⟩ := hex k0 hk0
  let x := shiftStep hp.pos a0 d k
  let e := subMod x b1
  refine ⟨e, ?_, ?_⟩
  · have hmem : (B b1 && A (addMod b1 e)) = true := by
      have h1 : addMod b1 e = x := by
        rw [addMod_comm, subMod_addMod_cancel]
      rw [hb1, h1]
      exact hkt
    exact (card_pos_iff _).mpr ⟨b1, hmem⟩
  · have h2 : addMod b2 e = shiftStep hp.pos a0 d (k + 1) := by
      rw [← shiftStep_add_one hp.pos a0 d k]
      show addMod b2 (subMod x b1) = addMod x (subMod b2 b1)
      rw [addMod_subMod_eq, addMod_subMod_eq, addMod_comm b2 x]
    have hnot : (B b2 && A (addMod b2 e)) = false := by
      rw [h2, hkf, Bool.and_false]
    have hsplit1 := sumFin_split_at (fun y => if B y && A (addMod y e) then 1 else 0) b2
    have hsplit2 := sumFin_split_at (fun y => if B y then 1 else 0) b2
    have hrest :
        sumFin p (fun y => if y = b2 then 0 else if B y && A (addMod y e) then 1 else 0) ≤
        sumFin p (fun y => if y = b2 then 0 else if B y then 1 else 0) := by
      apply sumFin_le_sumFin
      intro y
      by_cases hy : y = b2
      · simp [hy]
      · cases hBy : B y <;> cases hAy : A (addMod y e) <;> simp [hy]
    dsimp [card]
    rw [hnot] at hsplit1
    rw [hb2] at hsplit2
    simp only [Bool.false_eq_true, ↓reduceIte] at hsplit1 hsplit2
    omega

/-- Dyson representation-count inequality:
    for `A₁ = A ∪ (B + e)`, `B₁ = B ∩ (A - e)`, `A₂ = A \ (B + e)`, `B₂ = B \ (A - e)`,
    we have `r_{A₁, B₁}(s) + r_{A₂, B₂}(s) ≤ r_{A, B}(s)` for every `s ∈ F_p`. -/
theorem dyson_repCount_le {p : Nat} (A B : Fin p → Bool) (e s : Fin p) :
    repCount (fun x => A x || B (subMod x e)) (fun y => B y && A (addMod y e)) s +
    repCount (fun x => A x && !(B (subMod x e))) (fun y => B y && !(A (addMod y e))) s ≤
    repCount A B s := by
  let t1 : Fin p → Nat := fun a =>
    if A a && (B (subMod s a) && A (addMod (subMod s a) e)) then 1 else 0
  let t2 : Fin p → Nat := fun a =>
    if !(A a) && B (subMod a e) && (B (subMod s a) && A (addMod (subMod s a) e)) then 1 else 0
  let t3 : Fin p → Nat := fun a =>
    if (A a && !(B (subMod a e))) && (B (subMod s a) && !(A (addMod (subMod s a) e))) then 1 else 0
  have hsplit1 : repCount (fun x => A x || B (subMod x e))
      (fun y => B y && A (addMod y e)) s = sumFin p t1 + sumFin p t2 := by
    dsimp [repCount]
    rw [← sumFin_add]
    apply sumFin_congr
    intro a
    dsimp [t1, t2]
    have h : ∀ b1 b2 b3 b4 : Bool,
        (if ((b1 || b2) && (b3 && b4)) then 1 else 0) =
        (if (b1 && (b3 && b4)) then 1 else 0) +
        (if ((!b1 && b2) && (b3 && b4)) then 1 else 0) := by decide
    exact h (A a) (B (subMod a e)) (B (subMod s a)) (A (addMod (subMod s a) e))
  let phi : Fin p → Fin p := fun a => addMod (subMod s a) e
  have hphi_inv : ∀ a, phi (phi a) = a := fun a => inv_flip_e s e a
  let t2' : Fin p → Nat := fun a =>
    if !(A (phi a)) && B (subMod (phi a) e) && (B (subMod s (phi a)) && A (phi (phi a))) then 1 else 0
  have ht2_eq : sumFin p t2 = sumFin p t2' := by
    symm
    exact sumFin_bijective phi phi hphi_inv hphi_inv t2
  have ht2'_simp : sumFin p t2' =
      sumFin p (fun a => if A a && B (subMod s a) && B (subMod a e) && !(A (addMod (subMod s a) e))
        then 1 else 0) := by
    apply sumFin_congr
    intro a
    dsimp [t2']
    have h0 : phi (phi a) = a := hphi_inv a
    have h1 : subMod (phi a) e = subMod s a := addMod_subMod_cancel (subMod s a) e
    have h2 : subMod s (phi a) = subMod a e := inv_flip_e_sum s e a
    simp only [h0, h1, h2]
    have h : ∀ b1 b2 b3 b4 : Bool,
        (if ((!b4 && b2) && (b3 && b1)) then 1 else 0) =
        (if (((b1 && b2) && b3) && !b4) then 1 else 0) := by decide
    exact h (A a) (B (subMod s a)) (B (subMod a e)) (A (addMod (subMod s a) e))
  rw [hsplit1, ht2_eq, ht2'_simp]
  change (sumFin p t1 +
      sumFin p (fun a => if A a && B (subMod s a) && B (subMod a e) && !(A (addMod (subMod s a) e))
        then 1 else 0)) + sumFin p t3 ≤ repCount A B s
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_le_sumFin
  intro a
  dsimp [t1, t3]
  have h : ∀ b1 b2 b3 b4 : Bool,
      ((if (b1 && (b2 && b4)) then 1 else 0) +
       (if (((b1 && b2) && b3) && !b4) then 1 else 0)) +
       (if ((b1 && !b3) && (b2 && !b4)) then 1 else 0) ≤
      (if (b1 && b2) then 1 else 0) := by decide
  exact h (A a) (B (subMod s a)) (B (subMod a e)) (A (addMod (subMod s a) e))

private theorem min_add_min_le_min_add (r1 r2 s1 s2 : Nat) :
    Nat.min r1 s1 + Nat.min r2 s2 ≤ Nat.min (r1 + r2) (s1 + s2) := by
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

/-- **Theorem 1A (Pollard's Theorem, 1974 — Subcritical Regime `|A| + |B| ≤ p`)**:
    For every prime `p`, subsets `A, B ⊆ F_p` with `|A| + |B| ≤ p`, and `1 ≤ t ≤ min(|A|, |B|)`:
    `t * (|A| + |B| - t) ≤ ∑_{s ∈ F_p} min(r_{A,B}(s), t)`. -/
theorem pollard_theorem_subcritical {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, ∀ A B : Fin p → Bool, ∀ t : Nat,
      card B = k →
      1 ≤ t → t ≤ card A → t ≤ card B → card A + card B ≤ p →
      t * (card A + card B - t) ≤ pollardSum A B t := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih A B t hBk ht1 htA htB hABp
  by_cases hB1 : k = 1
  · subst hB1
    have ht_eq : t = 1 := by omega
    subst ht_eq
    obtain ⟨b0, hb0⟩ := (card_pos_iff B).mp (by omega)
    have hB_only : ∀ y, B y = true ↔ y = b0 := by
      intro y
      constructor
      · intro hy
        by_cases hne : y = b0
        · exact hne
        · exfalso
          have hge2 := (card_ge_two_iff B).mpr ⟨b0, y, fun h => hne h.symm, hb0, hy⟩
          omega
      · rintro rfl; exact hb0
    have hrep : ∀ s, repCount A B s = if A (subMod s b0) then 1 else 0 := by
      intro s
      dsimp [repCount]
      have hcongr : ∀ a, (if A a && B (subMod s a) then 1 else 0) =
          if a = subMod s b0 then (if A (subMod s b0) then 1 else 0) else 0 := by
        intro a
        by_cases ha : a = subMod s b0
        · subst ha
          have hsub : subMod s (subMod s b0) = b0 := subMod_subMod_cancel s b0
          simp [hsub, hb0]
        · have hnb : B (subMod s a) = false := by
            cases hBy : B (subMod s a)
            · rfl
            · have heq := (hB_only _).mp hBy
              have : a = subMod s b0 := by
                rw [← heq, subMod_subMod_cancel]
              exact absurd this ha
          simp [ha, hnb]
      rw [sumFin_congr hcongr, sumFin_single]
    have hps : pollardSum A B 1 = card A := by
      dsimp [pollardSum]
      rw [sumFin_congr (g := fun s => if A (subMod s b0) then 1 else 0) (fun s => by
        rw [hrep s]
        have h : ∀ b : Bool, Nat.min (if b then 1 else 0) 1 = if b then 1 else 0 := by decide
        exact h (A (subMod s b0)))]
      exact card_translate_sub A b0
    rw [hps, hBk]
    omega
  · have hB2 : 2 ≤ card B := by omega
    have hA0 : 0 < card A := by omega
    have hAp : card A < p := by omega
    obtain ⟨e, he1, he2⟩ := exists_dyson_shift hp A B hA0 hAp hB2
    let A1 : Fin p → Bool := fun x => A x || B (subMod x e)
    let B1 : Fin p → Bool := fun y => B y && A (addMod y e)
    let A2 : Fin p → Bool := fun x => A x && !(B (subMod x e))
    let B2 : Fin p → Bool := fun y => B y && !(A (addMod y e))
    have hBe_card : card (fun x => B (subMod x e)) = card B := card_translate_sub B e
    have hAB1_card : card (fun x => A x && B (subMod x e)) = card B1 := by
      have := card_translate_sub (fun y => B y && A (addMod y e)) e
      rw [← this]
      apply sumFin_congr
      intro x
      simp only [subMod_addMod_cancel]
      have h : ∀ b1 b2 : Bool, (if (b1 && b2) then 1 else 0) = (if (b2 && b1) then 1 else 0) := by decide
      exact h (A x) (B (subMod x e))
    have hsum1 : card A1 + card B1 = card A + card B := by
      have hu := card_union_inter A (fun x => B (subMod x e))
      rw [hBe_card, hAB1_card] at hu
      exact hu
    have hA2_sum : card A2 + card B1 = card A := by
      have hc := card_compl_inter A (fun x => B (subMod x e))
      rw [hAB1_card] at hc
      exact hc
    have hB2_sum : card B2 + card B1 = card B :=
      card_compl_inter B (fun y => A (addMod y e))
    have hB1_lt_k : card B1 < k := by
      change card (fun y => B y && A (addMod y e)) < k
      omega
    by_cases htB1 : t ≤ card B1
    · have hA1_ge : t ≤ card A1 := by
        have : card A ≤ card A1 := card_mono (fun x hx => by simp [A1, hx])
        omega
      have hih1 := ih (card B1) hB1_lt_k A1 B1 t rfl ht1 hA1_ge htB1 (by omega)
      have hmono : pollardSum A1 B1 t ≤ pollardSum A B t := by
        apply sumFin_le_sumFin
        intro s
        have hd : repCount A1 B1 s + repCount A2 B2 s ≤ repCount A B s := dyson_repCount_le A B e s
        simp only [Nat.min_def]
        split <;> split <;> omega
      rw [hsum1] at hih1
      exact Nat.le_trans hih1 hmono
    · let s1 := card B1
      let t2 := t - s1
      have hs1_pos : 1 ≤ s1 := he1
      have hs1_le_A1 : s1 ≤ card A1 := by
        have : card A ≤ card A1 := card_mono (fun x hx => by simp [A1, hx])
        omega
      have ht2_pos : 1 ≤ t2 := by omega
      have ht2_le_A2 : t2 ≤ card A2 := by omega
      have ht2_le_B2 : t2 ≤ card B2 := by omega
      have hB2_lt_k : card B2 < k := by omega
      have hih1 := ih s1 hB1_lt_k A1 B1 s1 rfl hs1_pos hs1_le_A1 (Nat.le_refl s1) (by omega)
      have hih2 := ih (card B2) hB2_lt_k A2 B2 t2 rfl ht2_pos ht2_le_A2 ht2_le_B2 (by omega)
      have hcomb : pollardSum A1 B1 s1 + pollardSum A2 B2 t2 ≤ pollardSum A B t := by
        dsimp [pollardSum]
        rw [← sumFin_add]
        apply sumFin_le_sumFin
        intro s
        have h1 := min_add_min_le_min_add (repCount A1 B1 s) (repCount A2 B2 s) s1 t2
        have h2 : repCount A1 B1 s + repCount A2 B2 s ≤ repCount A B s := dyson_repCount_le A B e s
        have h3 : s1 + t2 = t := by omega
        rw [h3] at h1
        have h4 : Nat.min (repCount A1 B1 s + repCount A2 B2 s) t ≤ Nat.min (repCount A B s) t := by
          simp only [Nat.min_def]; split <;> split <;> omega
        exact Nat.le_trans h1 h4
      have hM : card A2 + card B2 - t2 = card A + card B - s1 - t := by omega
      have halg : s1 * (card A + card B - s1) + t2 * (card A + card B - s1 - t) =
          t * (card A + card B - t) := by
        let M := card A + card B
        let K := M - s1 - t
        have ht_eq : t = s1 + t2 := by omega
        have h1 : M - s1 = K + t := by omega
        have h2 : M - t = K + s1 := by omega
        change s1 * (M - s1) + t2 * K = t * (M - t)
        rw [h1, h2]
        calc s1 * (K + t) + t2 * K
            = s1 * K + s1 * t + t2 * K := by rw [Nat.mul_add]
          _ = (s1 + t2) * K + s1 * t := by rw [Nat.add_mul]; omega
          _ = t * K + t * s1 := by rw [← ht_eq, Nat.mul_comm s1 t]
          _ = t * (K + s1) := (Nat.mul_add t K s1).symm
      rw [hsum1] at hih1
      rw [hM] at hih2
      omega

/-- **Theorem 1B (Unconditional All-Prime Ouyang–Pollard Bound)**:
    For every prime `p`, subsets `A, B ⊆ F_p` with `|A| + |B| ≤ p`, every `1 ≤ t ≤ min(|A|, |B|)`,
    and every `f : F_p → F_p`:
    `t * (|A| + |B| - t) ≤ t * |A +_f B| + |B|`. -/
theorem ouyang_pollard_all_primes {p : Nat} (hp : IsPrime p)
    (A B : Fin p → Bool) (f : Fin p → Fin p) (t : Nat)
    (ht1 : 1 ≤ t) (htA : t ≤ card A) (htB : t ≤ card B) (hABp : card A + card B ≤ p) :
    t * (card A + card B - t) ≤ t * card (restrictedSumset A B f) + card B := by
  have hpoll := pollard_theorem_subcritical hp (card B) A B t rfl ht1 htA htB hABp
  have hpoint : ∀ s : Fin p,
      Nat.min (repCount A B s) t ≤
        (if restrictedSumset A B f s then t else 0) +
        sumFin p (fun b => if B b && decide (addMod (f b) b = s) then 1 else 0) := by
    intro s
    cases hrs : restrictedSumset A B f s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hrep_le : repCount A B s ≤
          sumFin p (fun b => if B b && decide (addMod (f b) b = s) then 1 else 0) := by
        have hre : repCount A B s = sumFin p (fun b => if A (subMod s b) && B b then 1 else 0) := by
          dsimp [repCount]
          rw [← sumFin_bijective (fun b => subMod s b) (fun a => subMod s a)
            (fun b => subMod_subMod_cancel s b) (fun a => subMod_subMod_cancel s a)
            (fun a => if A a && B (subMod s a) then 1 else 0)]
          apply sumFin_congr
          intro b
          simp only [subMod_subMod_cancel]
        rw [hre]
        apply sumFin_le_sumFin
        intro b
        cases hBb : B b
        · simp
        · cases hAs : A (subMod s b)
          · simp
          · have heq : subMod s b = f b := by
              by_cases hneq : subMod s b = f b
              · exact hneq
              · exfalso
                have hmem : restrictedSumset A B f s = true :=
                  (mem_restrictedSumset_iff A B f s).mpr
                    ⟨subMod s b, b, hAs, hBb, hneq, subMod_addMod_cancel s b⟩
                rw [hrs] at hmem
                contradiction
            have hsum : addMod (f b) b = s := by
              rw [← heq, subMod_addMod_cancel]
            simp [hsum]
      exact Nat.le_trans (Nat.min_le_left _ _) hrep_le
    · simp only [↓reduceIte]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_right _ _)
  have hsum_le : pollardSum A B t ≤
      sumFin p (fun s => if restrictedSumset A B f s then t else 0) +
      sumFin p (fun s => sumFin p (fun b => if B b && decide (addMod (f b) b = s) then 1 else 0)) := by
    rw [← sumFin_add]
    exact sumFin_le_sumFin hpoint
  have hterm1 : sumFin p (fun s => if restrictedSumset A B f s then t else 0) =
      t * card (restrictedSumset A B f) := by
    dsimp [card]
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro s
    cases restrictedSumset A B f s <;> simp
  have hterm2 :
      sumFin p (fun s => sumFin p (fun b => if B b && decide (addMod (f b) b = s) then 1 else 0)) =
      card B := by
    rw [sumFin_comm]
    dsimp [card]
    apply sumFin_congr
    intro b
    cases hBb : B b
    · simp [sumFin_zero]
    · simp only [Bool.true_and, ↓reduceIte]
      have hcongr : ∀ s : Fin p, (if decide (addMod (f b) b = s) then 1 else 0) =
          if s = addMod (f b) b then 1 else 0 := by
        intro s
        by_cases h : s = addMod (f b) b
        · simp [h]
        · have h' : addMod (f b) b ≠ s := fun he => h he.symm
          simp [h, h']
      rw [sumFin_congr hcongr, sumFin_single]
  rw [hterm1, hterm2] at hsum_le
  exact Nat.le_trans hpoll hsum_le

/-- **Theorem 1C (Complete All-Prime Resolution of Ouyang Conjecture 1.13 for `|B| ≤ 3`)**:
    For every prime `p`, nonempty `A, B ⊆ F_p` with `|B| ≤ |A|`, `|A| + 2|B| ≤ p`, `|B| ≤ 3`,
    and every function `f : F_p → F_p`: `|A| + |B| ≤ |A +_f B| + 3`. -/
theorem ouyang_card_B_le_three {p : Nat} (hp : IsPrime p)
    (A B : Fin p → Bool) (f : Fin p → Fin p)
    (hBpos : 1 ≤ card B) (hBA : card B ≤ card A) (hABp : card A + 2 * card B ≤ p)
    (hB3 : card B ≤ 3) :
    OuyangBound A B f := by
  dsimp [OuyangBound]
  by_cases hB1 : card B = 1
  · have h := ouyang_pollard_all_primes hp A B f 1 (Nat.le_refl 1) (by omega) (by omega) (by omega)
    omega
  · have h := ouyang_pollard_all_primes hp A B f 2 (by decide) (by omega) (by omega) (by omega)
    omega

/-! ## Section 5: Theorem 2 — Full Zero-Mathlib Cauchy–Davenport & All-Prime `|im(f)| ≤ 2` -/

/-- **Theorem 2A (Cauchy–Davenport Theorem in `F_p`, Zero Mathlib)**:
    For every prime `p` and nonempty `A, B ⊆ F_p`: `min(p, |A| + |B| - 1) ≤ |A + B|`. -/
theorem cauchy_davenport {p : Nat} (hp : IsPrime p) (A B : Fin p → Bool)
    (hA : 1 ≤ card A) (hB : 1 ≤ card B) :
    Nat.min p (card A + card B - 1) ≤ card (sumset A B) := by
  by_cases hABp : card A + card B ≤ p
  · have hpoll := pollard_theorem_subcritical hp (card B) A B 1 rfl (Nat.le_refl 1) hA hB hABp
    have hps_eq : pollardSum A B 1 = card (sumset A B) := by
      dsimp [pollardSum, card, sumset]
      apply sumFin_congr
      intro s
      have hmin : Nat.min (repCount A B s) 1 = if decide (0 < repCount A B s) then 1 else 0 := by
        cases repCount A B s with
        | zero => decide
        | succ m =>
          simp only [Nat.min_def]
          split <;> simp <;> omega
      exact hmin
    rw [hps_eq, Nat.one_mul] at hpoll
    simp only [Nat.min_def]
    split <;> omega
  · have hall : ∀ s : Fin p, sumset A B s = true := by
      intro s
      have hcard_sB : card (fun a => B (subMod s a)) = card B := card_sub_from B s
      have hu := card_union_inter A (fun a => B (subMod s a))
      have hule : card (fun a => A a || B (subMod s a)) ≤ p := card_le_p _
      have hinter_pos : 0 < card (fun a => A a && B (subMod s a)) := by omega
      simp only [sumset, decide_eq_true_eq]
      exact hinter_pos
    have hcardp : card (sumset A B) = p := (card_eq_p_iff _).mpr hall
    rw [hcardp]
    exact Nat.min_le_left _ _

/-- Image of `f` restricted to `B` as a decidable subset of `F_p`. -/
def imageOn {p : Nat} (B : Fin p → Bool) (f : Fin p → Fin p) (a : Fin p) : Bool :=
  decide (0 < sumFin p (fun b => if B b && decide (f b = a) then 1 else 0))

theorem mem_imageOn_iff {p : Nat} (B : Fin p → Bool) (f : Fin p → Fin p) (a : Fin p) :
    imageOn B f a = true ↔ ∃ b, B b = true ∧ f b = a := by
  simp only [imageOn, decide_eq_true_eq, sumFin_pos_iff]
  constructor
  · rintro ⟨b, hb⟩
    cases hBb : B b
    · simp [hBb] at hb
    · by_cases hfb : f b = a
      · exact ⟨b, hBb, hfb⟩
      · simp [hBb, hfb] at hb
  · rintro ⟨b, hBb, hfb⟩
    exact ⟨b, by simp [hBb, hfb]⟩

/-- **Theorem 2B (Complete All-Prime Resolution of Ouyang Conjecture 1.13 for `|im(f)| ≤ 2`)**:
    For every prime `p`, nonempty `A, B ⊆ F_p` with `|B| ≤ |A|` and `|A| + 2|B| ≤ p`,
    and every `f : F_p → F_p` whose image on `B` has cardinality at most `2`:
    `|A| + |B| ≤ |A +_f B| + 3` (for arbitrary `|B|`). -/
theorem ouyang_small_image_le_two {p : Nat} (hp : IsPrime p)
    (A B : Fin p → Bool) (f : Fin p → Fin p)
    (hBpos : 1 ≤ card B) (hBA : card B ≤ card A) (hABp : card A + 2 * card B ≤ p)
    (him : card (imageOn B f) ≤ 2) :
    OuyangBound A B f := by
  by_cases hA2 : card A ≤ 2
  · exact ouyang_card_B_le_three hp A B f hBpos hBA hABp (by omega)
  · let A0 : Fin p → Bool := fun a => A a && !(imageOn B f a)
    have hA0_add : card A0 + card (fun a => A a && imageOn B f a) = card A :=
      card_compl_inter A (imageOn B f)
    have hinter_le : card (fun a => A a && imageOn B f a) ≤ card (imageOn B f) := by
      apply card_mono
      intro a ha
      cases h1 : A a <;> cases h2 : imageOn B f a <;> simp [h1, h2] at ha ⊢
    have hA0_ge : card A ≤ card A0 + 2 := by omega
    have hA0_pos : 1 ≤ card A0 := by omega
    have hA0_le_A : card A0 ≤ card A := by
      apply card_mono
      intro a ha
      cases h1 : A a <;> cases h2 : imageOn B f a <;> simp [A0, h1, h2] at ha ⊢
    have hcd := cauchy_davenport hp A0 B hA0_pos hBpos
    have hmin_eq : Nat.min p (card A0 + card B - 1) = card A0 + card B - 1 := by
      simp only [Nat.min_def]
      split <;> omega
    rw [hmin_eq] at hcd
    have hsub : card (sumset A0 B) ≤ card (restrictedSumset A B f) := by
      apply card_mono
      intro s hs
      obtain ⟨a, b, hAa0, hBb, hab⟩ := (mem_sumset_iff A0 B s).mp hs
      have hAa : A a = true := by
        cases h1 : A a <;> simp [A0, h1] at hAa0; rfl
      have hnim : imageOn B f a = false := by
        cases h2 : imageOn B f a <;> simp [A0, hAa, h2] at hAa0; rfl
      have hneq : a ≠ f b := by
        intro heq
        have := (mem_imageOn_iff B f a).mpr ⟨b, hBb, heq.symm⟩
        rw [hnim] at this
        contradiction
      exact (mem_restrictedSumset_iff A B f s).mpr ⟨a, b, hAa, hBb, hneq, hab⟩
    dsimp [OuyangBound]
    omega

/-! ## Section 6: Theorem 3 — Exact Two-Element Dichotomy, Difference-Set Rigidity & Sidon Sets -/

def pairSet {p : Nat} (b1 b2 : Fin p) : Fin p → Bool :=
  fun x => decide (x = b1) || decide (x = b2)

def interShift {p : Nat} (A : Fin p → Bool) (d : Fin p) : Fin p → Bool :=
  fun a => A a && A (addMod a d)

theorem card_sumset_pair_le_restricted {p : Nat} (A B : Fin p → Bool) (f : Fin p → Fin p)
    (b1 b2 : Fin p) (hb1 : B b1 = true) (hb2 : B b2 = true) :
    card (sumset A (pairSet b1 b2)) ≤ card (restrictedSumset A B f) + 2 := by
  let s1 := addMod (f b1) b1
  let s2 := addMod (f b2) b2
  have hpoint : ∀ s : Fin p,
      (if sumset A (pairSet b1 b2) s then 1 else 0) ≤
      (if restrictedSumset A B f s then 1 else 0) +
      (if s = s1 then 1 else 0) + (if s = s2 then 1 else 0) := by
    intro s
    cases hs : sumset A (pairSet b1 b2) s
    · simp
    · cases hrs : restrictedSumset A B f s
      · obtain ⟨a, b, hAa, hbp, hab⟩ := (mem_sumset_iff A (pairSet b1 b2) s).mp hs
        simp only [pairSet, Bool.or_eq_true, decide_eq_true_eq] at hbp
        rcases hbp with hbb1 | hbb2
        · rw [hbb1] at hab
          have haf : a = f b1 := by
            by_cases hneq : a = f b1
            · exact hneq
            · exfalso
              have := (mem_restrictedSumset_iff A B f s).mpr ⟨a, b1, hAa, hb1, hneq, hab⟩
              rw [hrs] at this; contradiction
          have hs1 : s = s1 := by rw [← hab, haf]
          simp [hs1]
        · rw [hbb2] at hab
          have haf : a = f b2 := by
            by_cases hneq : a = f b2
            · exact hneq
            · exfalso
              have := (mem_restrictedSumset_iff A B f s).mpr ⟨a, b2, hAa, hb2, hneq, hab⟩
              rw [hrs] at this; contradiction
          have hs2 : s = s2 := by rw [← hab, haf]
          simp [hs2]
      · simp; omega
  have hsum := sumFin_le_sumFin hpoint
  rw [sumFin_add, sumFin_add, sumFin_single, sumFin_single] at hsum
  exact hsum

theorem card_sumset_pair_add_interShift {p : Nat} (A : Fin p → Bool) (b1 b2 : Fin p) :
    card (sumset A (pairSet b1 b2)) + card (interShift A (subMod b2 b1)) = 2 * card A := by
  let A1 : Fin p → Bool := fun s => A (subMod s b1)
  let A2 : Fin p → Bool := fun s => A (subMod s b2)
  have hpair_eq : ∀ s : Fin p, sumset A (pairSet b1 b2) s = (A1 s || A2 s) := by
    intro s
    cases h : A1 s || A2 s
    · simp only [Bool.or_eq_false_iff] at h
      cases hs : sumset A (pairSet b1 b2) s
      · rfl
      · obtain ⟨a, b, hAa, hbp, hab⟩ := (mem_sumset_iff A (pairSet b1 b2) s).mp hs
        simp only [pairSet, Bool.or_eq_true, decide_eq_true_eq] at hbp
        rcases hbp with hbb1 | hbb2
        · rw [hbb1] at hab
          have hsub : subMod s b1 = a := by rw [← hab, addMod_subMod_cancel]
          have h1 : A1 s = true := by dsimp [A1]; rw [hsub]; exact hAa
          rw [h1] at h; cases h.1
        · rw [hbb2] at hab
          have hsub : subMod s b2 = a := by rw [← hab, addMod_subMod_cancel]
          have h2 : A2 s = true := by dsimp [A2]; rw [hsub]; exact hAa
          rw [h2] at h; cases h.2
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact (mem_sumset_iff A (pairSet b1 b2) s).mpr
          ⟨subMod s b1, b1, h1, by simp [pairSet], subMod_addMod_cancel s b1⟩
      · exact (mem_sumset_iff A (pairSet b1 b2) s).mpr
          ⟨subMod s b2, b2, h2, by simp [pairSet], subMod_addMod_cancel s b2⟩
  have hsum_card : card (sumset A (pairSet b1 b2)) = card (fun s => A1 s || A2 s) := by
    dsimp [card]; exact sumFin_congr (fun s => by rw [hpair_eq s])
  have hinter_card : card (fun s => A1 s && A2 s) = card (interShift A (subMod b2 b1)) := by
    have hre := card_translate_add (fun s => A1 s && A2 s) b2
    rw [← hre]
    dsimp [card]
    apply sumFin_congr
    intro a
    have h1 : subMod (addMod a b2) b1 = addMod a (subMod b2 b1) := (addMod_subMod_eq a b2 b1).symm
    have h2 : subMod (addMod a b2) b2 = a := addMod_subMod_cancel a b2
    have hbool : (A1 (addMod a b2) && A2 (addMod a b2)) = interShift A (subMod b2 b1) a := by
      dsimp [A1, A2, interShift]
      rw [h1, h2, Bool.and_comm]
    simp only [hbool]
  have hu := card_union_inter A1 A2
  rw [card_translate_sub A b1, card_translate_sub A b2] at hu
  rw [hsum_card, ← hinter_card]
  omega

theorem sum_interShift_nonzero {p : Nat} (A : Fin p → Bool) :
    sumFin p (fun d => if d.val = 0 then 0 else card (interShift A d)) =
    card A * (card A - 1) := by
  have h1 : sumFin p (fun d => if d.val = 0 then 0 else card (interShift A d)) =
      sumFin p (fun d => sumFin p (fun a => if d.val = 0 then 0 else
        if A a && A (addMod a d) then 1 else 0)) := by
    apply sumFin_congr
    intro d
    by_cases hd : d.val = 0
    · simp [hd, sumFin_zero]
    · simp [hd, card, interShift]
  rw [h1, sumFin_comm]
  have h2 : ∀ a : Fin p,
      sumFin p (fun d => if d.val = 0 then 0 else if A a && A (addMod a d) then 1 else 0) =
      if A a then card A - 1 else 0 := by
    intro a
    cases hAa : A a
    · simp [sumFin_zero]
    · simp only [Bool.true_and, ↓reduceIte]
      let z0 : Fin p := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩
      have hsplit := sumFin_split_at (fun d : Fin p => if A (addMod a d) then 1 else 0) z0
      have haz : addMod a z0 = a := by
        apply Fin.ext; simp [addMod, z0, Nat.mod_eq_of_lt a.isLt]
      have htot : sumFin p (fun d : Fin p => if A (addMod a d) then 1 else 0) = card A := by
        have hcomm : sumFin p (fun d : Fin p => if A (addMod a d) then 1 else 0) =
            card (fun d => A (addMod d a)) := by
          dsimp [card]; exact sumFin_congr (fun d => by rw [addMod_comm])
        rw [hcomm, card_translate_add]
      have hcongr : sumFin p (fun d : Fin p => if d.val = 0 then 0 else if A (addMod a d) then 1 else 0) =
          sumFin p (fun d : Fin p => if d = z0 then 0 else if A (addMod a d) then 1 else 0) := by
        apply sumFin_congr
        intro d
        by_cases hd : d = z0
        · subst hd; simp [z0]
        · have hne : d.val ≠ 0 := fun hv => hd (Fin.ext hv)
          simp [hd, hne]
      rw [hcongr]
      rw [htot, haz, hAa] at hsplit
      simp only [↓reduceIte] at hsplit
      omega
  rw [sumFin_congr h2]
  have hmul : sumFin p (fun a => if A a then card A - 1 else 0) =
      (card A - 1) * card A := by
    dsimp [card]
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro a
    cases A a <;> simp
  rw [hmul, Nat.mul_comm]

/-- **Theorem 3A (Exact Two-Element Dichotomy & Difference-Set Rigidity for All Primes)**:
    For every `p`, nonempty `A, B ⊆ F_p` with `|B| ≤ |A|`, and every `f : F_p → F_p`,
    EITHER Ouyang's bound `|A| + |B| ≤ |A +_f B| + 3` holds, OR the difference set `B - B`
    satisfies `(|B - B| - 1) * (|A| + 2 - |B|) ≤ |A| * (|A| - 1)`. -/
theorem ouyang_two_element_rigidity {p : Nat}
    (A B : Fin p → Bool) (f : Fin p → Fin p)
    (hBpos : 1 ≤ card B) (hBA : card B ≤ card A) :
    OuyangBound A B f ∨ (card (diffSet B) - 1) * (card A + 2 - card B) ≤ card A * (card A - 1) := by
  by_cases hbound : OuyangBound A B f
  · exact Or.inl hbound
  · right
    dsimp [OuyangBound] at hbound
    have hfail : card (restrictedSumset A B f) + 4 ≤ card A + card B := by omega
    have hlow : ∀ d : Fin p, diffSet B d = true → card A + 2 - card B ≤ card (interShift A d) := by
      intro d hd
      obtain ⟨b1, b2, hb1, hb2, hsub⟩ := (mem_diffSet_iff B d).mp hd
      have h1 := card_sumset_pair_le_restricted A B f b1 b2 hb1 hb2
      have h2 := card_sumset_pair_add_interShift A b1 b2
      rw [hsub] at h2
      omega
    obtain ⟨b0, hb0⟩ := (card_pos_iff B).mp hBpos
    let z0 : Fin p := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) b0.isLt⟩
    have hz_in : diffSet B z0 = true :=
      (mem_diffSet_iff B z0).mpr ⟨b0, b0, hb0, hb0, by
        apply Fin.ext; exact (subMod_eq_zero_iff b0 b0).mpr rfl⟩
    have hnz_count :
        sumFin p (fun d : Fin p => if d.val = 0 then 0 else if diffSet B d then 1 else 0) =
        card (diffSet B) - 1 := by
      have hsplit := sumFin_split_at (fun d : Fin p => if diffSet B d then 1 else 0) z0
      have hcongr :
          sumFin p (fun d : Fin p => if d.val = 0 then 0 else if diffSet B d then 1 else 0) =
          sumFin p (fun d : Fin p => if d = z0 then 0 else if diffSet B d then 1 else 0) := by
        apply sumFin_congr
        intro d
        by_cases hd : d = z0
        · subst hd; simp [z0]
        · have hne : d.val ≠ 0 := fun hv => hd (Fin.ext hv)
          simp [hd, hne]
      rw [hcongr]
      dsimp [card] at *
      simp only [hz_in, ↓reduceIte] at hsplit
      omega
    have hsum_le :
        (card A + 2 - card B) *
          sumFin p (fun d : Fin p => if d.val = 0 then 0 else if diffSet B d then 1 else 0) ≤
        sumFin p (fun d : Fin p => if d.val = 0 then 0 else card (interShift A d)) := by
      rw [← sumFin_mul_left]
      apply sumFin_le_sumFin
      intro d
      by_cases hd0 : d.val = 0
      · simp [hd0]
      · simp only [hd0, ↓reduceIte]
        cases hdd : diffSet B d
        · simp
        · simp only [↓reduceIte, Nat.mul_one]
          exact hlow d hdd
    rw [hnz_count, sum_interShift_nonzero, Nat.mul_comm] at hsum_le
    exact hsum_le

/-- **Theorem 3B (All-Prime Resolution for High-Expansion Sets `B`)**:
    Whenever `(|B - B| - 1) * (|A| + 2 - |B|) > |A| * (|A| - 1)`, Ouyang's Conjecture 1.13
    holds unconditionally for all `p` and all `f`. -/
theorem ouyang_high_diffset_all_primes {p : Nat}
    (A B : Fin p → Bool) (f : Fin p → Fin p)
    (hBpos : 1 ≤ card B) (hBA : card B ≤ card A)
    (hdiff : card A * (card A - 1) < (card (diffSet B) - 1) * (card A + 2 - card B)) :
    OuyangBound A B f := by
  rcases ouyang_two_element_rigidity A B f hBpos hBA with hok | hle
  · exact hok
  · omega

/-- A subset `B ⊆ F_p` is a Sidon set if every nonzero difference has at most one representation. -/
def IsSidon {p : Nat} (B : Fin p → Bool) : Prop :=
  ∀ b1 b2 b3 b4 : Fin p, B b1 = true → B b2 = true → B b3 = true → B b4 = true →
    b1 ≠ b2 → subMod b2 b1 = subMod b4 b3 → b1 = b3 ∧ b2 = b4

theorem sidon_diffSet_card {p : Nat} (B : Fin p → Bool) (hBpos : 1 ≤ card B) (hSid : IsSidon B) :
    card (diffSet B) = card B * (card B - 1) + 1 := by
  obtain ⟨b0, hb0⟩ := (card_pos_iff B).mp hBpos
  let z0 : Fin p := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) b0.isLt⟩
  have hz_in : diffSet B z0 = true :=
    (mem_diffSet_iff B z0).mpr ⟨b0, b0, hb0, hb0, by
      apply Fin.ext; exact (subMod_eq_zero_iff b0 b0).mpr rfl⟩
  have hpoint : ∀ d : Fin p, d.val ≠ 0 →
      (if diffSet B d then 1 else 0) = card (interShift B d) := by
    intro d hd0
    cases hdd : diffSet B d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      rw [card, sumFin_eq_zero_iff]
      intro b
      cases hBb : B b
      · simp [interShift, hBb]
      · cases hBad : B (addMod b d)
        · simp [interShift, hBb, hBad]
        · exfalso
          have hmem : diffSet B d = true :=
            (mem_diffSet_iff B d).mpr ⟨b, addMod b d, hBb, hBad, by
              rw [addMod_comm, addMod_subMod_cancel]⟩
          rw [hdd] at hmem; contradiction
    · simp only [↓reduceIte]
      obtain ⟨b1, b2, hb1, hb2, hsub⟩ := (mem_diffSet_iff B d).mp hdd
      have hb12 : b1 ≠ b2 := by
        intro heq; subst heq
        have := (subMod_eq_zero_iff b1 b1).mpr rfl
        rw [hsub] at this; exact hd0 this
      have hb2_eq : addMod b1 d = b2 := by rw [← hsub, addMod_comm, subMod_addMod_cancel]
      symm
      calc card (interShift B d)
          = sumFin p (fun b => if b = b1 then 1 else 0) := by
            dsimp [card]
            apply sumFin_congr
            intro b
            by_cases hb : b = b1
            · subst hb
              have htrue : interShift B d b = true := by
                dsimp [interShift]; rw [hb1, hb2_eq, hb2]; rfl
              simp [htrue]
            · have hfalse : interShift B d b = false := by
                dsimp [interShift]
                cases hBb : B b
                · rfl
                · cases hBad : B (addMod b d)
                  · rfl
                  · exfalso
                    have hsub2 : subMod (addMod b d) b = d := by
                      rw [addMod_comm, addMod_subMod_cancel]
                    have heq := hSid b1 b2 b (addMod b d) hb1 hb2 hBb hBad hb12 (by rw [hsub, hsub2])
                    exact hb heq.1.symm
              simp [hb, hfalse]
        _ = 1 := sumFin_single b1 1
  have hnz_eq :
      sumFin p (fun d : Fin p => if d.val = 0 then 0 else if diffSet B d then 1 else 0) =
      sumFin p (fun d : Fin p => if d.val = 0 then 0 else card (interShift B d)) := by
    apply sumFin_congr
    intro d
    by_cases hd0 : d.val = 0
    · simp [hd0]
    · simp [hd0, hpoint d hd0]
  rw [sum_interShift_nonzero] at hnz_eq
  have hsplit := sumFin_split_at (fun d : Fin p => if diffSet B d then 1 else 0) z0
  have hcongr :
      sumFin p (fun d : Fin p => if d.val = 0 then 0 else if diffSet B d then 1 else 0) =
      sumFin p (fun d : Fin p => if d = z0 then 0 else if diffSet B d then 1 else 0) := by
    apply sumFin_congr
    intro d
    by_cases hd : d = z0
    · subst hd; simp [z0]
    · have hne : d.val ≠ 0 := fun hv => hd (Fin.ext hv)
      simp [hd, hne]
  rw [hcongr] at hnz_eq
  dsimp [card] at *
  simp only [hz_in, ↓reduceIte] at hsplit
  omega

/-- **Theorem 3C (All-Prime Sidon Set Resolution of Ouyang Conjecture 1.13)**:
    For every Sidon set `B ⊆ F_p` with `1 ≤ |B| ≤ |A|` and
    `|B| * (|B| - 1) * (|A| + 2 - |B|) > |A| * (|A| - 1)`,
    Ouyang's Conjecture 1.13 holds unconditionally for all `p` and all `f`. -/
theorem ouyang_sidon_all_primes {p : Nat}
    (A B : Fin p → Bool) (f : Fin p → Fin p)
    (hBpos : 1 ≤ card B) (hBA : card B ≤ card A) (hSid : IsSidon B)
    (hcond : card A * (card A - 1) < card B * (card B - 1) * (card A + 2 - card B)) :
    OuyangBound A B f := by
  have hdiff := sidon_diffSet_card B hBpos hSid
  have hsub : card (diffSet B) - 1 = card B * (card B - 1) := by omega
  apply ouyang_high_diffset_all_primes A B f hBpos hBA
  rw [hsub]
  exact hcond

/-! ## Section 7: Theorem 4 — Infinite Punctured-AP Obstruction to the 2-Element Strategy -/

private theorem card_interval {p : Nat} (l u : Nat) (hlu : l ≤ u) (hup : u ≤ p) :
    card (fun x : Fin p => decide (l ≤ x.val ∧ x.val < u)) = u - l := by
  have hgen : ∀ n : Nat,
      sumFin n (fun i : Fin n => if l ≤ i.val ∧ i.val < u then 1 else 0) =
      if n ≤ l then 0 else if n ≤ u then n - l else u - l := by
    intro n
    induction n with
    | zero => simp [sumFin]
    | succ n ih =>
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
      rw [ih]
      by_cases h1 : n < l
      · have hnl : n ≤ l := by omega
        have hn1l : n + 1 ≤ l := by omega
        have hnot : ¬ (l ≤ n ∧ n < u) := by omega
        simp [hnl, hn1l, hnot]
      · by_cases h2 : n < u
        · have hnl : ¬ n + 1 ≤ l := by omega
          have hnu : n ≤ u := by omega
          have hn1u : n + 1 ≤ u := by omega
          have hin : l ≤ n ∧ n < u := by omega
          by_cases hnl0 : n ≤ l
          · simp [hnl, hn1u, hnl0, hin]; omega
          · simp [hnl, hnu, hn1u, hnl0, hin]; omega
        · have hnot : ¬ (l ≤ n ∧ n < u) := by omega
          have hn1l : ¬ n + 1 ≤ l := by omega
          have hn1u : ¬ n + 1 ≤ u := by omega
          by_cases hnl0 : n ≤ l
          · simp [hnot, hnl0, hn1l, hn1u]; omega
          · by_cases hnu : n ≤ u
            · simp [hnot, hnl0, hn1l, hnu, hn1u]; omega
            · simp [hnot, hnl0, hn1l, hnu, hn1u]
  have h := hgen p
  have hcongr : card (fun x : Fin p => decide (l ≤ x.val ∧ x.val < u)) =
      sumFin p (fun i : Fin p => if l ≤ i.val ∧ i.val < u then 1 else 0) := by
    dsimp [card]; apply sumFin_congr; intro i; by_cases hi : l ≤ i.val ∧ i.val < u <;> simp [hi]
  rw [hcongr, h]
  by_cases hpl : p ≤ l
  · simp [hpl]; omega
  · by_cases hpu : p ≤ u
    · simp [hpl, hpu]; omega
    · simp [hpl, hpu]

private theorem card_interval_minus_one {p : Nat} (l u m : Nat)
    (hlm : l ≤ m) (hmu : m < u) (hup : u ≤ p) :
    card (fun x : Fin p => decide (l ≤ x.val ∧ x.val < u ∧ x.val ≠ m)) = u - l - 1 := by
  let xm : Fin p := ⟨m, Nat.lt_of_lt_of_le hmu hup⟩
  have h1 := sumFin_split_at (fun x : Fin p => if decide (l ≤ x.val ∧ x.val < u) then 1 else 0) xm
  have h2 := sumFin_split_at
    (fun x : Fin p => if decide (l ≤ x.val ∧ x.val < u ∧ x.val ≠ m) then 1 else 0) xm
  have hrest :
      sumFin p (fun x : Fin p => if x = xm then 0 else
        if decide (l ≤ x.val ∧ x.val < u ∧ x.val ≠ m) then 1 else 0) =
      sumFin p (fun x : Fin p => if x = xm then 0 else
        if decide (l ≤ x.val ∧ x.val < u) then 1 else 0) := by
    apply sumFin_congr
    intro x
    by_cases hx : x = xm
    · simp [hx]
    · have hne : x.val ≠ m := fun hv => hx (Fin.ext hv)
      simp [hx, hne]
  have hbase := card_interval (p := p) l u (by omega) hup
  have hxm1 : (if decide (l ≤ xm.val ∧ xm.val < u) then 1 else 0) = 1 := by
    have : l ≤ xm.val ∧ xm.val < u := ⟨hlm, hmu⟩
    simp [this]
  have hxm2 : (if decide (l ≤ xm.val ∧ xm.val < u ∧ xm.val ≠ m) then 1 else 0) = 0 := by
    have : ¬ (l ≤ xm.val ∧ xm.val < u ∧ xm.val ≠ m) := by simp [xm]
    simp [this]
  dsimp [card] at hbase ⊢
  rw [hbase, hxm1] at h1
  rw [hxm2, hrest] at h2
  rw [h2]
  omega

private theorem card_interval_minus_two {p : Nat} (l u m1 m2 : Nat)
    (hl1 : l ≤ m1) (h1u : m1 < u) (hl2 : l ≤ m2) (h2u : m2 < u) (h12 : m1 ≠ m2) (hup : u ≤ p) :
    card (fun x : Fin p => decide (l ≤ x.val ∧ x.val < u ∧ x.val ≠ m1 ∧ x.val ≠ m2)) =
    u - l - 2 := by
  let xm2 : Fin p := ⟨m2, Nat.lt_of_lt_of_le h2u hup⟩
  have h1 := sumFin_split_at
    (fun x : Fin p => if decide (l ≤ x.val ∧ x.val < u ∧ x.val ≠ m1) then 1 else 0) xm2
  have h2 := sumFin_split_at
    (fun x : Fin p => if decide (l ≤ x.val ∧ x.val < u ∧ x.val ≠ m1 ∧ x.val ≠ m2) then 1 else 0) xm2
  have hrest :
      sumFin p (fun x : Fin p => if x = xm2 then 0 else
        if decide (l ≤ x.val ∧ x.val < u ∧ x.val ≠ m1 ∧ x.val ≠ m2) then 1 else 0) =
      sumFin p (fun x : Fin p => if x = xm2 then 0 else
        if decide (l ≤ x.val ∧ x.val < u ∧ x.val ≠ m1) then 1 else 0) := by
    apply sumFin_congr
    intro x
    by_cases hx : x = xm2
    · simp [hx]
    · have hne : x.val ≠ m2 := fun hv => hx (Fin.ext hv)
      simp [hx, hne]
  have hbase := card_interval_minus_one (p := p) l u m1 hl1 h1u hup
  have h21 : m2 ≠ m1 := fun h => h12 h.symm
  have hxm1 : (if decide (l ≤ xm2.val ∧ xm2.val < u ∧ xm2.val ≠ m1) then 1 else 0) = 1 := by
    have : l ≤ xm2.val ∧ xm2.val < u ∧ xm2.val ≠ m1 := ⟨hl2, h2u, h21⟩
    simp [this]
  have hxm2 : (if decide (l ≤ xm2.val ∧ xm2.val < u ∧ xm2.val ≠ m1 ∧ xm2.val ≠ m2) then 1 else 0) = 0 := by
    have : ¬ (l ≤ xm2.val ∧ xm2.val < u ∧ xm2.val ≠ m1 ∧ xm2.val ≠ m2) := by simp [xm2]
    simp [this]
  dsimp [card] at hbase ⊢
  rw [hbase, hxm1] at h1
  rw [hxm2, hrest] at h2
  rw [h2]
  omega

/-- **Theorem 4 (Infinite Punctured-AP Obstruction to Ouyang's 2-Element Subset Strategy)**:
    For EVERY `b ≥ 5` and EVERY `p ≥ 4 * b - 4` (in particular every prime `p ≥ 4b - 4`),
    the sets `A = [0, 2b - 5] \ {b - 3}` and `B = [0, b - 1]` in `F_p` satisfy:
    1. `|A| = 2b - 5`, `|B| = b`, `|B| ≤ |A|`, and `|A| + 2|B| ≤ p`, yet
    2. For EVERY pair `b₁, b₂ ∈ B`, `|A + {b₁, b₂}| ≤ |A| + |B| - 2` (strictly below `|A| + |B| - 1`).
    Hence the two-element subset strategy from Ouyang (arXiv:2503.09121, p. 3) fails for all `|B| ≥ 5`. -/
theorem two_element_obstruction_family (b p : Nat) (hb : 5 ≤ b) (hp : 4 * b - 4 ≤ p) :
    let A : Fin p → Bool := fun x => decide (0 ≤ x.val ∧ x.val < 2 * b - 4 ∧ x.val ≠ b - 3)
    let B : Fin p → Bool := fun x => decide (0 ≤ x.val ∧ x.val < b)
    card A = 2 * b - 5 ∧
    card B = b ∧
    card B ≤ card A ∧
    card A + 2 * card B ≤ p ∧
    ∀ b1 b2 : Fin p, B b1 = true → B b2 = true →
      card (sumset A (pairSet b1 b2)) ≤ card A + card B - 2 := by
  intro A B
  have hcardA : card A = 2 * b - 5 := by
    have h := card_interval_minus_one (p := p) 0 (2 * b - 4) (b - 3) (by omega) (by omega) (by omega)
    omega
  have hcardB : card B = b := by
    have h := card_interval (p := p) 0 b (by omega) (by omega)
    omega
  refine ⟨hcardA, hcardB, by omega, by omega, ?_⟩
  have hord : ∀ b1 b2 : Fin p, B b1 = true → B b2 = true → b1.val ≤ b2.val →
      card (sumset A (pairSet b1 b2)) ≤ 3 * b - 7 := by
    intro b1 b2 hb1 hb2 hle
    have hb1lt : b1.val < b := by simp [B] at hb1; exact hb1
    have hb2lt : b2.val < b := by simp [B] at hb2; exact hb2
    have hmem_range : ∀ s : Fin p, sumset A (pairSet b1 b2) s = true →
        b1.val ≤ s.val ∧ s.val < b2.val + (2 * b - 4) := by
      intro s hs
      obtain ⟨a, y, hAa, hyp, hab⟩ := (mem_sumset_iff A (pairSet b1 b2) s).mp hs
      have halt : a.val < 2 * b - 4 := by simp [A] at hAa; exact hAa.1
      simp only [pairSet, Bool.or_eq_true, decide_eq_true_eq] at hyp
      rcases hyp with hy1 | hy2
      · rw [hy1] at hab
        have hval : s.val = a.val + b1.val := by
          have := congrArg Fin.val hab
          simp only [addMod] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          exact this.symm
        omega
      · rw [hy2] at hab
        have hval : s.val = a.val + b2.val := by
          have := congrArg Fin.val hab
          simp only [addMod] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          exact this.symm
        omega
    by_cases hd : b2.val - b1.val ≤ b - 3
    · have hsub : card (sumset A (pairSet b1 b2)) ≤
          card (fun x : Fin p => decide (b1.val ≤ x.val ∧ x.val < b2.val + (2 * b - 4))) := by
        apply card_mono
        intro s hs
        have hr := hmem_range s hs
        simp [hr]
      have hint := card_interval (p := p) b1.val (b2.val + (2 * b - 4)) (by omega) (by omega)
      omega
    · by_cases hd2 : b2.val - b1.val = b - 2
      · have hnot_m1 : ∀ s : Fin p, sumset A (pairSet b1 b2) s = true →
            s.val ≠ b1.val + (b - 3) := by
          intro s hs hval
          obtain ⟨a, y, hAa, hyp, hab⟩ := (mem_sumset_iff A (pairSet b1 b2) s).mp hs
          have hA1 : a.val < 2 * b - 4 ∧ a.val ≠ b - 3 := by simp [A] at hAa; exact hAa
          simp only [pairSet, Bool.or_eq_true, decide_eq_true_eq] at hyp
          rcases hyp with hy1 | hy2
          · rw [hy1] at hab
            have hv : s.val = a.val + b1.val := by
              have := congrArg Fin.val hab
              simp only [addMod] at this
              rw [Nat.mod_eq_of_lt (by omega)] at this
              exact this.symm
            omega
          · rw [hy2] at hab
            have hv : s.val = a.val + b2.val := by
              have := congrArg Fin.val hab
              simp only [addMod] at this
              rw [Nat.mod_eq_of_lt (by omega)] at this
              exact this.symm
            omega
        have hsub : card (sumset A (pairSet b1 b2)) ≤
            card (fun x : Fin p => decide (b1.val ≤ x.val ∧ x.val < b2.val + (2 * b - 4) ∧
              x.val ≠ b1.val + (b - 3))) := by
          apply card_mono
          intro s hs
          have hr := hmem_range s hs
          have hm := hnot_m1 s hs
          simp [hr, hm]
        have hint := card_interval_minus_one (p := p) b1.val (b2.val + (2 * b - 4))
          (b1.val + (b - 3)) (by omega) (by omega) (by omega)
        omega
      · have hb1_0 : b1.val = 0 := by omega
        have hb2_max : b2.val = b - 1 := by omega
        have hnot_both : ∀ s : Fin p, sumset A (pairSet b1 b2) s = true →
            s.val ≠ b - 3 ∧ s.val ≠ 2 * b - 4 := by
          intro s hs
          obtain ⟨a, y, hAa, hyp, hab⟩ := (mem_sumset_iff A (pairSet b1 b2) s).mp hs
          have hA1 : a.val < 2 * b - 4 ∧ a.val ≠ b - 3 := by simp [A] at hAa; exact hAa
          simp only [pairSet, Bool.or_eq_true, decide_eq_true_eq] at hyp
          rcases hyp with hy1 | hy2
          · rw [hy1] at hab
            have hv : s.val = a.val + b1.val := by
              have := congrArg Fin.val hab
              simp only [addMod] at this
              rw [Nat.mod_eq_of_lt (by omega)] at this
              exact this.symm
            omega
          · rw [hy2] at hab
            have hv : s.val = a.val + b2.val := by
              have := congrArg Fin.val hab
              simp only [addMod] at this
              rw [Nat.mod_eq_of_lt (by omega)] at this
              exact this.symm
            omega
        have hsub : card (sumset A (pairSet b1 b2)) ≤
            card (fun x : Fin p => decide (0 ≤ x.val ∧ x.val < 3 * b - 5 ∧
              x.val ≠ b - 3 ∧ x.val ≠ 2 * b - 4)) := by
          apply card_mono
          intro s hs
          have hr := hmem_range s hs
          have hm := hnot_both s hs
          simp only [decide_eq_true_eq]
          omega
        have hint := card_interval_minus_two (p := p) 0 (3 * b - 5) (b - 3) (2 * b - 4)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
  intro b1 b2 hb1 hb2
  have hsymm : card (sumset A (pairSet b1 b2)) = card (sumset A (pairSet b2 b1)) := by
    dsimp [card]
    apply sumFin_congr
    intro s
    have hrep : repCount A (pairSet b1 b2) s = repCount A (pairSet b2 b1) s := by
      dsimp [repCount]
      apply sumFin_congr
      intro a
      simp [pairSet, Bool.or_comm]
    simp [sumset, hrep]
  by_cases hle : b1.val ≤ b2.val
  · have := hord b1 b2 hb1 hb2 hle; omega
  · rw [hsymm]
    have := hord b2 b1 hb2 hb1 (by omega); omega

end OuyangRestrictedSumsets

#print axioms OuyangRestrictedSumsets.pollard_theorem_subcritical
#print axioms OuyangRestrictedSumsets.ouyang_pollard_all_primes
#print axioms OuyangRestrictedSumsets.ouyang_card_B_le_three
#print axioms OuyangRestrictedSumsets.cauchy_davenport
#print axioms OuyangRestrictedSumsets.ouyang_small_image_le_two
#print axioms OuyangRestrictedSumsets.ouyang_two_element_rigidity
#print axioms OuyangRestrictedSumsets.ouyang_sidon_all_primes
#print axioms OuyangRestrictedSumsets.two_element_obstruction_family
