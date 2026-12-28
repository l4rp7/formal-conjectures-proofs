/-
  OEIS A068991: Unconditional Proof of Benoit Cloitre's 2003 Bernoulli Denominator Conjecture
  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Toolchain: Pure Lean 4 Core v4.33.1 (zero external imports, zero sorry, standard axioms only)

  OEIS A068991 (Benoit Cloitre, May 16, 2003):
    "Numbers k such that Sum_{d divides k} sigma(d)/phi(d) is an integer."
    Open Conjecture (OEIS A068991):
      "if k is in the sequence and k is squarefree then the denominator of the 2k-th
       Bernoulli's number contains k."

  By the von Staudt-Clausen theorem, the denominator of B_{2k} (OEIS A002445(k)) is
    denom(B_{2k}) = Prod_{p prime, (p - 1) | 2k} p.
  For squarefree k >= 1, k | denom(B_{2k}) iff every prime p | k satisfies (p - 1) | 2k.

  Main Kernel-Verified Results:
    1. `inA068991_squarefree_iff`             : For squarefree k, Sum_{d|k} sigma(d)/phi(d) in Z
                                                iff phi(k) | 2^(omega(k)) * k.
    2. `a068991_squarefree_odd_classification`: Every odd squarefree k in A068991 satisfies
                                                k = 1 or k = 3 or k = 21.
    3. `a068991_squarefree_v2_le_two`         : For every squarefree k in A068991 and every odd
                                                prime p | k, v_2(p - 1) <= 2 (8 does not divide p - 1).
    4. `a068991_squarefree_prime_pred_dvd_2k` : For every squarefree k in A068991 and every
                                                prime p | k, (p - 1) | 2k.
    5. `a068991_squarefree_dvd_bernoulliDenom`: For every squarefree k in A068991,
                                                k | bernoulliDenom(k). (Proves OEIS A068991 Conjecture.)
    6. `witness_2310`                         : Kernel-verified check of Cloitre's published example
                                                k = 2310 = 2 * 3 * 5 * 7 * 11.
-/

namespace OEIS_A068991

/-! ## 1. Core Definitions -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsSquarefree (k : Nat) : Prop :=
  k ≥ 1 ∧ ∀ p : Nat, IsPrime p → ¬ (p * p ∣ k)

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec loop (d : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else loop (d + 1) fuel'
    loop 2 n

def divisors (n : Nat) : List Nat :=
  ((List.range n).map (· + 1)).filter (fun d => n % d == 0)

def sigma (n : Nat) : Nat :=
  (divisors n).foldl (· + ·) 0

def phi (n : Nat) : Nat :=
  ((List.range n).filter (fun m => Nat.gcd m n == 1)).length

def radd (x y : Nat × Nat) : Nat × Nat :=
  (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

def rmul (x y : Nat × Nat) : Nat × Nat :=
  (x.1 * y.1, x.2 * y.2)

def ratEq (x y : Nat × Nat) : Prop :=
  x.1 * y.2 = y.1 * x.2

def sumSigmaOverPhi (k : Nat) : Nat × Nat :=
  (divisors k).foldl (fun acc d => radd acc (sigma d, phi d)) (0, 1)

def InA068991 (k : Nat) : Prop :=
  k ≥ 1 ∧ (sumSigmaOverPhi k).2 ∣ (sumSigmaOverPhi k).1

def primeFactors (k : Nat) : List Nat :=
  (List.range (k + 1)).filter (fun p => isPrimeBool p && (k % p == 0))

def bernoulliDenom (k : Nat) : Nat :=
  ((List.range (2 * k + 2)).filter (fun p => isPrimeBool p && ((2 * k) % (p - 1) == 0))).foldl (· * ·) 1

/-! ## 2. Basic Number Theory & Euclid's Lemma -/

theorem coprime_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem dvd_mul_of_coprime {a b c : Nat} (hg : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c := by
  have h1 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd (Nat.dvd_mul_right a c) hd
  rw [Nat.gcd_mul_right, hg, Nat.one_mul] at h1
  exact h1

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_mul_of_coprime (coprime_of_prime_not_dvd hp ha) h)

theorem mul_dvd_of_coprime {a b c : Nat} (hg : Nat.gcd a b = 1) (ha : a ∣ c) (hb : b ∣ c) :
    a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := by
    apply dvd_mul_of_coprime (a := b) (b := a)
    · rw [Nat.gcd_comm]; exact hg
    · exact hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

theorem gcd_mul_right_eq_one {a b c : Nat} (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  have h1 : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right _ _
  have hg1 : Nat.gcd (Nat.gcd a (b * c)) b = 1 := by
    have : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h1) (Nat.gcd_dvd_right _ _)
    rw [hab] at this
    exact Nat.dvd_one.mp this
  have h3 : Nat.gcd a (b * c) ∣ c := dvd_mul_of_coprime hg1 h2
  have h4 : Nat.gcd a (b * c) ∣ Nat.gcd a c := Nat.dvd_gcd h1 h3
  rw [hac] at h4
  exact Nat.dvd_one.mp h4

theorem exists_prime_dvd {n : Nat} (hn : n ≥ 2) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have hnot : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro h
        apply hp
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exact False.elim (h ⟨d, hd, h1, h2⟩)
      rcases hnot with ⟨d, hdn, hd1, hdn'⟩
      have hd_pos : d > 0 := by
        cases d with
        | zero =>
          have := Nat.zero_dvd.mp hdn
          omega
        | succ _ => omega
      have hd_ge2 : d ≥ 2 := by omega
      have hd_lt : d < n := by
        have hle := Nat.le_of_dvd (by omega) hdn
        omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

theorem isPrimeBool_loop_true {n d fuel : Nat} (_hn : n ≥ 2) (hd : d ≥ 2)
    (hfuel : n ≤ d + fuel) (hno : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) :
    isPrimeBool.loop n d fuel = true ↔ ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    unfold isPrimeBool.loop
    simp only [true_iff]
    intro k hk hkk
    have hlt : k < d := by
      have h2k : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk
      omega
    exact hno k hk hlt
  | succ fuel' ih =>
    unfold isPrimeBool.loop
    split
    · next hgt =>
      simp only [true_iff]
      intro k hk hkk
      have hlt : k < d := by
        apply Classical.byContradiction
        intro hge
        have : d ≤ k := by omega
        have : d * d ≤ k * k := Nat.mul_le_mul this this
        omega
      exact hno k hk hlt
    · next hle =>
      split
      · next hmod =>
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        exact hall d hd (by omega) hdvd
      · next hmod =>
        have hndvd : ¬ d ∣ n := by
          intro hdvd
          have := Nat.mod_eq_zero_of_dvd hdvd
          exact hmod (beq_iff_eq.mpr this)
        apply ih (by omega) (by omega)
        intro k hk hlt
        by_cases hkd : k = d
        · subst hkd; exact hndvd
        · exact hno k hk (by omega)

theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool
  split
  · next hlt =>
    constructor
    · intro h; cases h
    · intro hp; have := hp.1; omega
  · next hge =>
    have hn : n ≥ 2 := by omega
    rw [isPrimeBool_loop_true hn (by omega) (by omega) (fun k hk hlt => by omega)]
    constructor
    · intro hall
      refine ⟨hn, fun d hd => ?_⟩
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exfalso
          rcases hd with ⟨q, hq⟩
          have hd_pos : d > 0 := by
            cases d with
            | zero => simp at hq; omega
            | succ _ => omega
          have hq_pos : q > 0 := by
            cases q with
            | zero => simp at hq; omega
            | succ _ => omega
          have hq1 : q ≠ 1 := by intro h; subst h; simp at hq; exact hdn hq.symm
          have hd2 : d ≥ 2 := by omega
          have hq2 : q ≥ 2 := by omega
          by_cases hle : d ≤ q
          · exact hall d hd2 (by rw [hq]; exact Nat.mul_le_mul_left d hle) ⟨q, hq⟩
          · have hql : q ≤ d := by omega
            have hqq : q * q ≤ d * q := by
              rw [Nat.mul_comm d q]
              exact Nat.mul_le_mul_left q hql
            exact hall q hq2 (by rw [hq]; exact hqq) ⟨d, by rw [hq, Nat.mul_comm]⟩
    · intro hp k hk hkk hdvd
      rcases hp.2 k hdvd with h1 | hkn
      · omega
      · subst hkn
        have : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk
        omega

/-! ## 3. List Helpers, `Nodup`, `phi`, `sigma`, and `sumSigmaOverPhi` -/

theorem nodup_filter (p : Nat → Bool) {l : List Nat} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · exact ih hxs
    · exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩

theorem nodup_map {f : Nat → Nat} (hinj : ∀ a b, f a = f b → a = b) {l : List Nat} (h : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    have := hinj y x hfy
    subst this
    exact hx hy

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem foldl_add_eq (acc : Nat) (l : List Nat) :
    l.foldl (· + ·) acc = acc + listSum l := by
  induction l generalizing acc with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.foldl, listSum]
    rw [ih]; omega

theorem foldl_mul_eq (acc : Nat) (l : List Nat) :
    l.foldl (· * ·) acc = acc * listProd l := by
  induction l generalizing acc with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [List.foldl, listProd]
    rw [ih, Nat.mul_assoc]

theorem listSum_append (l₁ l₂ : List Nat) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map_mul (c : Nat) (l : List Nat) :
    listSum (l.map (c * ·)) = c * listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.mul_add]

theorem listProd_append (l₁ l₂ : List Nat) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem mem_dvd_listProd {x : Nat} {l : List Nat} (hx : x ∈ l) : x ∣ listProd l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listProd]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left _ _)

theorem listProd_pos {l : List Nat} (h : ∀ x ∈ l, x ≥ 1) : listProd l ≥ 1 := by
  induction l with
  | nil => simp [listProd]
  | cons y ys ih =>
    simp only [listProd]
    exact Nat.mul_pos (h y (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem prime_dvd_listProd {p : Nat} {l : List Nat} (hp : IsPrime p) (hd : p ∣ listProd l) :
    ∃ x ∈ l, p ∣ x := by
  induction l with
  | nil =>
    simp only [listProd] at hd
    have := Nat.dvd_one.mp hd
    have := hp.1; omega
  | cons y ys ih =>
    simp only [listProd] at hd
    rcases prime_dvd_mul hp hd with hy | hys
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · rcases ih hys with ⟨x, hx, hpx⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

def eraseOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseOne x ys

theorem mem_eraseOne_of_ne {x y : Nat} {l : List Nat} (hne : y ≠ x) (hy : y ∈ l) :
    y ∈ eraseOne x l := by
  induction l with
  | nil => cases hy
  | cons z zs ih =>
    simp only [eraseOne]
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · have hbeq : (z == x) = false := beq_false_of_ne hzx
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hmem)

theorem mem_of_mem_eraseOne {x y : Nat} {l : List Nat} (hy : y ∈ eraseOne x l) : y ∈ l := by
  induction l with
  | nil => simp [eraseOne] at hy
  | cons z zs ih =>
    simp only [eraseOne] at hy
    split at hy
    · exact List.mem_cons_of_mem _ hy
    · rcases List.mem_cons.mp hy with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hmem)

theorem nodup_eraseOne {x : Nat} {l : List Nat} (hnd : l.Nodup) : (eraseOne x l).Nodup := by
  induction l with
  | nil => simp [eraseOne]
  | cons z zs ih =>
    have ⟨hz, hzs⟩ := List.nodup_cons.mp hnd
    simp only [eraseOne]
    split
    · exact hzs
    · exact List.nodup_cons.mpr ⟨fun hmem => hz (mem_of_mem_eraseOne hmem), ih hzs⟩

theorem not_mem_eraseOne_of_nodup {x : Nat} {l : List Nat} (hnd : l.Nodup) :
    x ∉ eraseOne x l := by
  induction l with
  | nil => simp [eraseOne]
  | cons z zs ih =>
    have ⟨hz, hzs⟩ := List.nodup_cons.mp hnd
    simp only [eraseOne]
    split
    · next heq =>
      have : z = x := beq_iff_eq.mp heq
      subst this; exact hz
    · next hne =>
      intro hmem
      rcases List.mem_cons.mp hmem with hzx | hmem'
      · exact hne (beq_iff_eq.mpr hzx.symm)
      · exact ih hzs hmem'

theorem length_eraseOne {x : Nat} {l : List Nat} (hx : x ∈ l) :
    l.length = (eraseOne x l).length + 1 := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    simp only [eraseOne]
    by_cases hzx : z = x
    · subst hzx; simp
    · have hbeq : (z == x) = false := beq_false_of_ne hzx
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hzx
      · rw [ih hmem]

theorem listSum_eraseOne {x : Nat} {l : List Nat} (hx : x ∈ l) :
    listSum l = x + listSum (eraseOne x l) := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    simp only [eraseOne, listSum]
    by_cases hzx : z = x
    · subst hzx; simp
    · have hbeq : (z == x) = false := beq_false_of_ne hzx
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, listSum]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hzx
      · rw [ih hmem]; omega

theorem listProd_eraseOne {x : Nat} {l : List Nat} (hx : x ∈ l) :
    listProd l = x * listProd (eraseOne x l) := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    simp only [eraseOne, listProd]
    by_cases hzx : z = x
    · subst hzx; simp
    · have hbeq : (z == x) = false := beq_false_of_ne hzx
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, listProd]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hzx
      · rw [ih hmem, Nat.mul_left_comm]

theorem listSum_eq_of_nodup_mem_iff {l₁ l₂ : List Nat}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    listSum l₁ = listSum l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List Nat) := (hiff y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp h1
    have hx2 : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
    rw [listSum, listSum_eraseOne hx2]
    congr 1
    apply ih hxs_nd (nodup_eraseOne h2)
    intro y
    constructor
    · intro hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact mem_eraseOne_of_ne hne ((hiff y).mp (List.mem_cons_of_mem _ hy))
    · intro hy
      have hy2 : y ∈ l₂ := mem_of_mem_eraseOne hy
      have hne : y ≠ x := fun h => not_mem_eraseOne_of_nodup h2 (h ▸ hy)
      rcases List.mem_cons.mp ((hiff y).mpr hy2) with rfl | hmem
      · exact absurd rfl hne
      · exact hmem

theorem listProd_eq_of_nodup_mem_iff {l₁ l₂ : List Nat}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    listProd l₁ = listProd l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List Nat) := (hiff y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp h1
    have hx2 : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
    rw [listProd, listProd_eraseOne hx2]
    congr 1
    apply ih hxs_nd (nodup_eraseOne h2)
    intro y
    constructor
    · intro hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact mem_eraseOne_of_ne hne ((hiff y).mp (List.mem_cons_of_mem _ hy))
    · intro hy
      have hy2 : y ∈ l₂ := mem_of_mem_eraseOne hy
      have hne : y ≠ x := fun h => not_mem_eraseOne_of_nodup h2 (h ▸ hy)
      rcases List.mem_cons.mp ((hiff y).mpr hy2) with rfl | hmem
      · exact absurd rfl hne
      · exact hmem

theorem length_eq_of_nodup_mem_iff {l₁ l₂ : List Nat}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List Nat) := (hiff y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp h1
    have hx2 : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
    rw [List.length_cons, length_eraseOne hx2]
    congr 1
    apply ih hxs_nd (nodup_eraseOne h2)
    intro y
    constructor
    · intro hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact mem_eraseOne_of_ne hne ((hiff y).mp (List.mem_cons_of_mem _ hy))
    · intro hy
      have hy2 : y ∈ l₂ := mem_of_mem_eraseOne hy
      have hne : y ≠ x := fun h => not_mem_eraseOne_of_nodup h2 (h ▸ hy)
      rcases List.mem_cons.mp ((hiff y).mpr hy2) with rfl | hmem
      · exact absurd rfl hne
      · exact hmem

theorem mem_divisors {n d : Nat} (hn : n ≥ 1) : d ∈ divisors n ↔ d ≥ 1 ∧ d ∣ n := by
  unfold divisors
  simp only [List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hmod⟩
    exact ⟨by omega, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨hd1, hdvd⟩
    have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact ⟨⟨d - 1, by omega, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd⟩

theorem nodup_divisors (n : Nat) : (divisors n).Nodup := by
  unfold divisors
  apply nodup_filter
  apply nodup_map (fun _ _ h => by omega)
  exact List.nodup_range

theorem divisors_prime_mul_iff {p m : Nat} (hp : IsPrime p) (hm : m ≥ 1) (_hnd : ¬ p ∣ m) :
    ∀ e, e ∈ divisors (p * m) ↔ e ∈ divisors m ++ (divisors m).map (p * ·) := by
  have hpm : p * m ≥ 1 := Nat.mul_pos (by have := hp.1; omega) hm
  intro e
  rw [mem_divisors hpm]
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro ⟨he1, hed⟩
    by_cases hpe : p ∣ e
    · right
      rcases hpe with ⟨d, rfl⟩
      have hd1 : d ≥ 1 := by
        cases d with
        | zero => simp at he1
        | succ _ => omega
      have hdm : d ∣ m := by
        rcases hed with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have : p * m = p * (d * q) := by rw [hq, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) this
      exact ⟨d, (mem_divisors hm).mpr ⟨hd1, hdm⟩, rfl⟩
    · left
      have hcop : Nat.gcd e p = 1 := by
        rw [Nat.gcd_comm]
        exact coprime_of_prime_not_dvd hp hpe
      exact (mem_divisors hm).mpr ⟨he1, dvd_mul_of_coprime hcop hed⟩
  · rintro (h | ⟨d, hd, rfl⟩)
    · rcases (mem_divisors hm).mp h with ⟨he1, hem⟩
      exact ⟨he1, Nat.dvd_trans hem (Nat.dvd_mul_left m p)⟩
    · rcases (mem_divisors hm).mp hd with ⟨hd1, hdm⟩
      exact ⟨Nat.mul_pos (by have := hp.1; omega) hd1, Nat.mul_dvd_mul_left p hdm⟩

theorem nodup_divisors_prime_mul_rhs {p m : Nat} (hp : IsPrime p) (hm : m ≥ 1) (hnd : ¬ p ∣ m) :
    (divisors m ++ (divisors m).map (p * ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nodup_divisors m, ?_, ?_⟩
  · exact nodup_map (fun a b hab => Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hab) (nodup_divisors m)
  · intro a ha b hb hab
    subst hab
    rw [List.mem_map] at hb
    rcases hb with ⟨d, _, rfl⟩
    have hdvd : p * d ∣ m := ((mem_divisors hm).mp ha).2
    exact hnd (Nat.dvd_trans (Nat.dvd_mul_right p d) hdvd)

theorem sigma_prime_mul {p m : Nat} (hp : IsPrime p) (hm : m ≥ 1) (hnd : ¬ p ∣ m) :
    sigma (p * m) = (p + 1) * sigma m := by
  unfold sigma
  rw [foldl_add_eq, foldl_add_eq, Nat.zero_add, Nat.zero_add]
  rw [listSum_eq_of_nodup_mem_iff (nodup_divisors (p * m))
      (nodup_divisors_prime_mul_rhs hp hm hnd) (divisors_prime_mul_iff hp hm hnd)]
  rw [listSum_append, listSum_map_mul, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem phi_pos {n : Nat} (hn : n ≥ 1) : phi n ≥ 1 := by
  unfold phi
  have hmem : 0 ∈ (List.range n).filter (fun m => Nat.gcd m n == 1) ∨
              1 ∈ (List.range n).filter (fun m => Nat.gcd m n == 1) := by
    by_cases h1 : n = 1
    · left; subst h1; simp
    · right
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨by omega, Nat.gcd_one_left n⟩
  rcases hmem with h | h
  · exact List.length_pos_of_mem h
  · exact List.length_pos_of_mem h

theorem surj_of_inj_range {p : Nat} {f : Nat → Nat}
    (hbound : ∀ q, q < p → f q < p)
    (hinj : ∀ q₁ q₂, q₁ < p → q₂ < p → f q₁ = f q₂ → q₁ = q₂) :
    ∀ y, y < p → ∃ q, q < p ∧ f q = y := by
  intro y hy
  let img := (List.range p).map f
  have hnd_img : img.Nodup := by
    have hnd_r : (List.range p).Nodup := List.nodup_range
    clear hy
    suffices ∀ l : List Nat, l.Nodup → (∀ q ∈ l, q < p) → (l.map f).Nodup by
      exact this (List.range p) hnd_r (fun q hq => List.mem_range.mp hq)
    intro l hnd hlt
    induction l with
    | nil => simp
    | cons a as ih =>
      have ⟨ha, has⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih has (fun q hq => hlt q (List.mem_cons_of_mem _ hq))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      have heq := hinj b a (hlt b (List.mem_cons_of_mem _ hb)) (hlt a (List.mem_cons_self ..)) hfb
      subst heq
      exact ha hb
  have hsub : ∀ z, z ∈ img → z ∈ List.range p := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
    exact List.mem_range.mpr (hbound q (List.mem_range.mp hq))
  have hmem_y : y ∈ img := by
    apply Classical.byContradiction
    intro hy_not
    have hsub' : ∀ z, z ∈ img → z ∈ eraseOne y (List.range p) := by
      intro z hz
      have hne : z ≠ y := fun h => hy_not (h ▸ hz)
      exact mem_eraseOne_of_ne hne (hsub z hz)
    have hlen_le : ∀ (a b : List Nat), a.Nodup → (∀ z, z ∈ a → z ∈ b) → a.length ≤ b.length := by
      intro a
      induction a with
      | nil => intros; simp
      | cons u us ih =>
        intro b hnd hs
        have ⟨hu, hus⟩ := List.nodup_cons.mp hnd
        have hub : u ∈ b := hs u (List.mem_cons_self ..)
        rw [List.length_cons, length_eraseOne hub]
        have := ih (eraseOne u b) hus (fun z hz => mem_eraseOne_of_ne (fun h => hu (h ▸ hz)) (hs z (List.mem_cons_of_mem _ hz)))
        omega
    have hle := hlen_le img (eraseOne y (List.range p)) hnd_img hsub'
    have himg_len : img.length = p := by simp [img]
    have herase_len := length_eraseOne (List.mem_range.mpr hy)
    rw [List.length_range] at herase_len
    omega
  rcases List.mem_map.mp hmem_y with ⟨q, hq, hfq⟩
  exact ⟨q, List.mem_range.mp hq, hfq⟩

theorem phi_prime_mul {p m : Nat} (hp : IsPrime p) (hm : m ≥ 1) (hnd : ¬ p ∣ m) :
    phi (p * m) = (p - 1) * phi m := by
  have hcount : ∀ r, r < m →
      ((List.range p).filter (fun q => (q * m + r) % p != 0)).length = p - 1 := by
    intro r _
    let f : Nat → Nat := fun q => (q * m + r) % p
    have hp_pos : p > 0 := by have := hp.1; omega
    have hinj : ∀ q₁ q₂, q₁ < p → q₂ < p → f q₁ = f q₂ → q₁ = q₂ := by
      intro q₁ q₂ h1 h2 heq
      have hdiff : ∀ a b, a ≤ b → b < p → (a * m + r) % p = (b * m + r) % p → a = b := by
        intro a b hab hbp hmod
        have hdvd : p ∣ (b - a) * m := by
          have heq1 : (b * m + r) = (a * m + r) + (b - a) * m := by
            have : b * m = a * m + (b - a) * m := by
              rw [Nat.sub_mul]
              have : a * m ≤ b * m := Nat.mul_le_mul_right m hab
              omega
            omega
          have h0 : ((b - a) * m) % p = 0 := by
            have hstep : ((a * m + r) + (b - a) * m) % p = (a * m + r) % p := by
              rw [← heq1, hmod]
            have hstep2 : ((a * m + r) % p + ((b - a) * m) % p) % p = (a * m + r) % p := by
              rw [← Nat.add_mod, hstep]
            have hlt1 : (a * m + r) % p < p := Nat.mod_lt _ hp_pos
            have hlt2 : ((b - a) * m) % p < p := Nat.mod_lt _ hp_pos
            by_cases hsum : (a * m + r) % p + ((b - a) * m) % p < p
            · rw [Nat.mod_eq_of_lt hsum] at hstep2; omega
            · have : ((a * m + r) % p + ((b - a) * m) % p) % p =
                     (a * m + r) % p + ((b - a) * m) % p - p := by
                rw [Nat.mod_eq_sub_mod (by omega)]
                exact Nat.mod_eq_of_lt (by omega)
              rw [this] at hstep2; omega
          exact Nat.dvd_of_mod_eq_zero h0
        have hba : p ∣ b - a := dvd_mul_of_coprime (coprime_of_prime_not_dvd hp hnd) (by rw [Nat.mul_comm]; exact hdvd)
        by_cases h0 : b - a = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hba
          omega
      by_cases hle : q₁ ≤ q₂
      · exact hdiff q₁ q₂ hle h2 heq
      · exact (hdiff q₂ q₁ (by omega) h1 heq.symm).symm
    rcases surj_of_inj_range (fun q _ => Nat.mod_lt _ hp_pos) hinj 0 hp_pos with ⟨q₀, hq₀_lt, hq₀_eq⟩
    have hiff : ∀ q, q ∈ (List.range p).filter (fun q => (q * m + r) % p != 0) ↔
                     q ∈ eraseOne q₀ (List.range p) := by
      intro q
      simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨hqp, hne⟩
        have hqq : q ≠ q₀ := fun h => hne (h ▸ hq₀_eq)
        exact mem_eraseOne_of_ne hqq (List.mem_range.mpr hqp)
      · intro hmem
        have hqp : q < p := List.mem_range.mp (mem_of_mem_eraseOne hmem)
        have hqq : q ≠ q₀ := fun h => not_mem_eraseOne_of_nodup List.nodup_range (h ▸ hmem)
        refine ⟨hqp, fun h0 => hqq (hinj q q₀ hqp hq₀_lt (by dsimp only [f]; rw [h0, hq₀_eq]))⟩
    rw [length_eq_of_nodup_mem_iff (nodup_filter _ List.nodup_range) (nodup_eraseOne List.nodup_range) hiff]
    have herase_len := length_eraseOne (List.mem_range.mpr hq₀_lt)
    rw [List.length_range] at herase_len
    omega
  unfold phi
  let rs := (List.range m).filter (fun r => Nat.gcd r m == 1)
  let flat := rs.flatMap (fun r => ((List.range p).filter (fun q => (q * m + r) % p != 0)).map (fun q => q * m + r))
  have hflat_len : flat.length = (p - 1) * rs.length := by
    have hgen : ∀ l : List Nat, (∀ r ∈ l, r < m) →
        (l.flatMap (fun r => ((List.range p).filter (fun q => (q * m + r) % p != 0)).map (fun q => q * m + r))).length
        = (p - 1) * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons r rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        rw [hcount r (hl r (List.mem_cons_self ..)), ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact hgen rs (fun r hr => List.mem_range.mp (List.mem_filter.mp hr).1)
  rw [← hflat_len]
  have hflat_nd : flat.Nodup := by
    have hgen : ∀ l : List Nat, l.Nodup → (∀ r ∈ l, r < m) →
        (l.flatMap (fun r => ((List.range p).filter (fun q => (q * m + r) % p != 0)).map (fun q => q * m + r))).Nodup := by
      intro l hnd hl
      induction l with
      | nil => simp
      | cons r rest ih =>
        have ⟨hr_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons]
        apply List.nodup_append.mpr
        refine ⟨?_, ih hrest_nd (fun x hx => hl x (List.mem_cons_of_mem _ hx)), ?_⟩
        · exact nodup_map (fun q₁ q₂ hq => Nat.eq_of_mul_eq_mul_right hm (by omega))
            (nodup_filter _ List.nodup_range)
        · intro a ha b hb hab
          subst hab
          rcases List.mem_map.mp ha with ⟨q₁, _, rfl⟩
          rcases List.mem_flatMap.mp hb with ⟨r₂, hr₂, hb₂⟩
          rcases List.mem_map.mp hb₂ with ⟨q₂, _, heq⟩
          have hr1_lt : r < m := hl r (List.mem_cons_self ..)
          have hr2_lt : r₂ < m := hl r₂ (List.mem_cons_of_mem _ hr₂)
          have hmod : (q₁ * m + r) % m = (q₂ * m + r₂) % m := congrArg (· % m) heq.symm
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hr2_lt] at hmod
          subst hmod
          exact hr_not hr₂
    exact hgen rs (nodup_filter _ List.nodup_range) (fun r hr => List.mem_range.mp (List.mem_filter.mp hr).1)
  have hiff : ∀ x, x ∈ (List.range (p * m)).filter (fun x => Nat.gcd x (p * m) == 1) ↔ x ∈ flat := by
    intro x
    simp only [flat, rs, List.mem_filter, List.mem_range, List.mem_flatMap, List.mem_map,
               beq_iff_eq, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨hx_lt, hgcd⟩
      refine ⟨x % m, ⟨Nat.mod_lt x hm, ?_⟩, x / m, ⟨?_, ?_⟩, ?_⟩
      · have hg_m : Nat.gcd x m = 1 := by
          have : Nat.gcd x m ∣ Nat.gcd x (p * m) :=
            Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left m p))
          rw [hgcd] at this; exact Nat.dvd_one.mp this
        rw [Nat.gcd_comm] at hg_m
        rw [Nat.gcd_rec] at hg_m
        exact hg_m
      · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx_lt)
      · have hdiv_eq : x / m * m + x % m = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x m
        rw [hdiv_eq]
        intro hmod0
        have hp_dvd_x : p ∣ x := Nat.dvd_of_mod_eq_zero hmod0
        have hp_dvd_g : p ∣ Nat.gcd x (p * m) := Nat.dvd_gcd hp_dvd_x (Nat.dvd_mul_right p m)
        rw [hgcd] at hp_dvd_g
        have := Nat.dvd_one.mp hp_dvd_g
        have := hp.1; omega
      · rw [Nat.mul_comm]; exact Nat.div_add_mod x m
    · rintro ⟨r, ⟨hr_lt, hgcd_r⟩, q, ⟨hq_lt, hmod_ne⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have : q + 1 ≤ p := by omega
        have : (q + 1) * m ≤ p * m := Nat.mul_le_mul_right m this
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have hcop_p : Nat.gcd (q * m + r) p = 1 := by
          rw [Nat.gcd_comm]
          exact coprime_of_prime_not_dvd hp (fun hd => hmod_ne (Nat.mod_eq_zero_of_dvd hd))
        have hcop_m : Nat.gcd (q * m + r) m = 1 := by
          rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          exact hgcd_r
        exact gcd_mul_right_eq_one hcop_p hcop_m
  exact length_eq_of_nodup_mem_iff (nodup_filter _ List.nodup_range) hflat_nd hiff

/-! ## 4. Exact Rational Sum Reduction for Squarefree Numbers -/

def ratSum (f : Nat → Nat × Nat) : List Nat → Nat × Nat
  | [] => (0, 1)
  | x :: xs => radd (f x) (ratSum f xs)

theorem ratEq_refl (x : Nat × Nat) : ratEq x x := rfl

theorem ratEq_symm {x y : Nat × Nat} (h : ratEq x y) : ratEq y x := h.symm

theorem ratEq_trans {x y z : Nat × Nat} (hy : y.2 > 0) (h1 : ratEq x y) (h2 : ratEq y z) :
    ratEq x z := by
  unfold ratEq at *
  have hmul : x.1 * z.2 * y.2 = z.1 * x.2 * y.2 := by
    calc x.1 * z.2 * y.2 = (x.1 * y.2) * z.2 := by rw [Nat.mul_right_comm]
      _ = (y.1 * x.2) * z.2 := by rw [h1]
      _ = (y.1 * z.2) * x.2 := by rw [Nat.mul_right_comm]
      _ = (z.1 * y.2) * x.2 := by rw [h2]
      _ = z.1 * x.2 * y.2 := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right hy hmul

theorem ratEq_radd {x₁ x₂ y₁ y₂ : Nat × Nat} (hx : ratEq x₁ x₂) (hy : ratEq y₁ y₂) :
    ratEq (radd x₁ y₁) (radd x₂ y₂) := by
  unfold ratEq radd at *
  calc (x₁.1 * y₁.2 + y₁.1 * x₁.2) * (x₂.2 * y₂.2)
      = (x₁.1 * x₂.2) * (y₁.2 * y₂.2) + (y₁.1 * y₂.2) * (x₁.2 * x₂.2) := by
          rw [Nat.add_mul]
          congr 1
          · ac_rfl
          · ac_rfl
    _ = (x₂.1 * x₁.2) * (y₁.2 * y₂.2) + (y₂.1 * y₁.2) * (x₁.2 * x₂.2) := by rw [hx, hy]
    _ = (x₂.1 * y₂.2 + y₂.1 * x₂.2) * (x₁.2 * y₁.2) := by
          rw [Nat.add_mul]
          congr 1
          · ac_rfl
          · ac_rfl

theorem ratEq_rmul {x₁ x₂ y₁ y₂ : Nat × Nat} (hx : ratEq x₁ x₂) (hy : ratEq y₁ y₂) :
    ratEq (rmul x₁ y₁) (rmul x₂ y₂) := by
  unfold ratEq rmul at *
  calc (x₁.1 * y₁.1) * (x₂.2 * y₂.2)
      = (x₁.1 * x₂.2) * (y₁.1 * y₂.2) := by ac_rfl
    _ = (x₂.1 * x₁.2) * (y₂.1 * y₁.2) := by rw [hx, hy]
    _ = (x₂.1 * y₂.1) * (x₁.2 * y₁.2) := by ac_rfl

theorem radd_comm_ratEq (x y : Nat × Nat) : ratEq (radd x y) (radd y x) := by
  unfold ratEq radd
  have h1 : x.1 * y.2 + y.1 * x.2 = y.1 * x.2 + x.1 * y.2 := Nat.add_comm _ _
  have h2 : x.2 * y.2 = y.2 * x.2 := Nat.mul_comm _ _
  rw [h1, h2]

theorem radd_assoc_ratEq (x y z : Nat × Nat) : ratEq (radd (radd x y) z) (radd x (radd y z)) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  rcases z with ⟨z1, z2⟩
  simp only [ratEq, radd]
  have hden : x2 * y2 * z2 = x2 * (y2 * z2) := Nat.mul_assoc _ _ _
  rw [hden]
  congr 1
  rw [Nat.add_mul, Nat.add_mul]
  have t1 : x1 * y2 * z2 = x1 * (y2 * z2) := Nat.mul_assoc _ _ _
  have t2 : y1 * x2 * z2 = y1 * z2 * x2 := Nat.mul_right_comm _ _ _
  have t3 : z1 * (x2 * y2) = z1 * y2 * x2 := by ac_rfl
  rw [t1, t2, t3, Nat.add_assoc]

theorem ratSum_den_pos {f : Nat → Nat × Nat} {l : List Nat} (hf : ∀ x ∈ l, (f x).2 > 0) :
    (ratSum f l).2 > 0 := by
  induction l with
  | nil => simp [ratSum]
  | cons x xs ih =>
    simp only [ratSum, radd]
    exact Nat.mul_pos (hf x (List.mem_cons_self ..)) (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)))

theorem foldl_radd_den_pos {f : Nat → Nat × Nat} (acc : Nat × Nat) {l : List Nat}
    (hacc : acc.2 > 0) (hf : ∀ x ∈ l, (f x).2 > 0) :
    (l.foldl (fun a d => radd a (f d)) acc).2 > 0 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl]
    exact ih (radd acc (f x)) (Nat.mul_pos hacc (hf x (List.mem_cons_self ..)))
      (fun y hy => hf y (List.mem_cons_of_mem _ hy))

theorem foldl_radd_ratEq {f : Nat → Nat × Nat} (acc : Nat × Nat) (l : List Nat)
    (hacc : acc.2 > 0) (hf : ∀ x ∈ l, (f x).2 > 0) :
    ratEq (l.foldl (fun a d => radd a (f d)) acc) (radd acc (ratSum f l)) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl, ratSum, radd, ratEq, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
  | cons x xs ih =>
    simp only [List.foldl, ratSum]
    have hx : (f x).2 > 0 := hf x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, (f y).2 > 0 := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    have h1 := ih (radd acc (f x)) (Nat.mul_pos hacc hx) hxs
    have h2 := radd_assoc_ratEq acc (f x) (ratSum f xs)
    exact ratEq_trans (Nat.mul_pos (Nat.mul_pos hacc hx) (ratSum_den_pos hxs)) h1 h2

theorem ratSum_append {f : Nat → Nat × Nat} (l₁ l₂ : List Nat)
    (h1 : ∀ x ∈ l₁, (f x).2 > 0) (h2 : ∀ x ∈ l₂, (f x).2 > 0) :
    ratEq (ratSum f (l₁ ++ l₂)) (radd (ratSum f l₁) (ratSum f l₂)) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, ratSum, radd, ratEq, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]
  | cons x xs ih =>
    simp only [List.cons_append, ratSum]
    have hx : (f x).2 > 0 := h1 x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, (f y).2 > 0 := fun y hy => h1 y (List.mem_cons_of_mem _ hy)
    have step1 := ratEq_radd (ratEq_refl (f x)) (ih hxs)
    have step2 := ratEq_symm (radd_assoc_ratEq (f x) (ratSum f xs) (ratSum f l₂))
    exact ratEq_trans (Nat.mul_pos hx (Nat.mul_pos (ratSum_den_pos hxs) (ratSum_den_pos h2))) step1 step2

theorem ratSum_eraseOne {f : Nat → Nat × Nat} {x : Nat} {l : List Nat}
    (hx : x ∈ l) (hf : ∀ y ∈ l, (f y).2 > 0) :
    ratEq (ratSum f l) (radd (f x) (ratSum f (eraseOne x l))) := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    simp only [eraseOne, ratSum]
    by_cases hzx : z = x
    · subst hzx; simp [ratEq_refl]
    · have hbeq : (z == x) = false := beq_false_of_ne hzx
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ratSum]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hzx
      · have hz : (f z).2 > 0 := hf z (List.mem_cons_self ..)
        have hzs : ∀ y ∈ zs, (f y).2 > 0 := fun y hy => hf y (List.mem_cons_of_mem _ hy)
        have hfx : (f x).2 > 0 := hzs x hmem
        have he_pos : (ratSum f (eraseOne x zs)).2 > 0 :=
          ratSum_den_pos (fun y hy => hzs y (mem_of_mem_eraseOne hy))
        have step1 := ratEq_radd (ratEq_refl (f z)) (ih hmem hzs)
        have step2 := ratEq_symm (radd_assoc_ratEq (f z) (f x) (ratSum f (eraseOne x zs)))
        have step3 := ratEq_radd (radd_comm_ratEq (f z) (f x)) (ratEq_refl (ratSum f (eraseOne x zs)))
        have step4 := radd_assoc_ratEq (f x) (f z) (ratSum f (eraseOne x zs))
        have s12 := ratEq_trans (Nat.mul_pos hz (Nat.mul_pos hfx he_pos)) step1 step2
        have s123 := ratEq_trans (Nat.mul_pos (Nat.mul_pos hz hfx) he_pos) s12 step3
        exact ratEq_trans (Nat.mul_pos (Nat.mul_pos hfx hz) he_pos) s123 step4

theorem ratSum_eq_of_nodup_mem_iff {f : Nat → Nat × Nat} {l₁ l₂ : List Nat}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂)
    (hf : ∀ x ∈ l₁, (f x).2 > 0) :
    ratEq (ratSum f l₁) (ratSum f l₂) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ratEq_refl _
    | cons y ys =>
      have : y ∈ ([] : List Nat) := (hiff y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp h1
    have hx2 : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
    have hf2 : ∀ y ∈ l₂, (f y).2 > 0 := fun y hy => hf y ((hiff y).mpr hy)
    have hxs_f : ∀ y ∈ xs, (f y).2 > 0 := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    have hsub_iff : ∀ y, y ∈ xs ↔ y ∈ eraseOne x l₂ := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => hx_not (h ▸ hy)
        exact mem_eraseOne_of_ne hne ((hiff y).mp (List.mem_cons_of_mem _ hy))
      · intro hy
        have hy2 : y ∈ l₂ := mem_of_mem_eraseOne hy
        have hne : y ≠ x := fun h => not_mem_eraseOne_of_nodup h2 (h ▸ hy)
        rcases List.mem_cons.mp ((hiff y).mpr hy2) with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
    have step1 := ratEq_radd (ratEq_refl (f x)) (ih hxs_nd (nodup_eraseOne h2) hsub_iff hxs_f)
    have step2 := ratEq_symm (ratSum_eraseOne hx2 hf2)
    have hmid_pos : (radd (f x) (ratSum f (eraseOne x l₂))).2 > 0 :=
      Nat.mul_pos (hf x (List.mem_cons_self ..)) (ratSum_den_pos (fun y hy => hf2 y (mem_of_mem_eraseOne hy)))
    exact ratEq_trans hmid_pos step1 step2

theorem ratSum_map_scale {f : Nat → Nat × Nat} (c : Nat × Nat) (l : List Nat)
    (g : Nat → Nat) (hscale : ∀ x ∈ l, ratEq (f (g x)) (rmul c (f x)))
    (hc : c.2 > 0) (hf : ∀ x ∈ l, (f x).2 > 0) :
    ratEq (ratSum f (l.map g)) (rmul c (ratSum f l)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, ratSum, rmul, ratEq, Nat.mul_zero, Nat.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, ratSum]
    have hx : (f x).2 > 0 := hf x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, (f y).2 > 0 := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    have step1 := ratEq_radd (hscale x (List.mem_cons_self ..))
      (ih (fun y hy => hscale y (List.mem_cons_of_mem _ hy)) hxs)
    have hdist : ratEq (radd (rmul c (f x)) (rmul c (ratSum f xs))) (rmul c (radd (f x) (ratSum f xs))) := by
      rcases c with ⟨c1, c2⟩
      cases hfx : f x with | mk a1 a2 =>
      cases hxs_eq : ratSum f xs with | mk b1 b2 =>
      simp only [ratEq, radd, rmul]
      rw [Nat.add_mul, Nat.mul_add, Nat.add_mul]
      congr 1 <;> ac_rfl
    have hmid_pos : (radd (rmul c (f x)) (rmul c (ratSum f xs))).2 > 0 :=
      Nat.mul_pos (Nat.mul_pos hc hx) (Nat.mul_pos hc (ratSum_den_pos hxs))
    exact ratEq_trans hmid_pos step1 hdist

theorem sumSigmaOverPhi_den_pos {k : Nat} (hk : k ≥ 1) : (sumSigmaOverPhi k).2 > 0 := by
  unfold sumSigmaOverPhi
  apply foldl_radd_den_pos (0, 1) (by omega)
  intro d hd
  exact phi_pos ((mem_divisors hk).mp hd).1

theorem sumSigmaOverPhi_ratEq_ratSum {k : Nat} (hk : k ≥ 1) :
    ratEq (sumSigmaOverPhi k) (ratSum (fun d => (sigma d, phi d)) (divisors k)) := by
  unfold sumSigmaOverPhi
  have hf : ∀ d ∈ divisors k, (sigma d, phi d).2 > 0 := fun d hd => phi_pos ((mem_divisors hk).mp hd).1
  have h1 := foldl_radd_ratEq (f := fun d => (sigma d, phi d)) (0, 1) (divisors k) (by omega) hf
  have h2 : ratEq (radd (0, 1) (ratSum (fun d => (sigma d, phi d)) (divisors k)))
                  (ratSum (fun d => (sigma d, phi d)) (divisors k)) := by
    simp [radd, ratEq]
  exact ratEq_trans (Nat.mul_pos (by omega) (ratSum_den_pos hf)) h1 h2

theorem sumSigmaOverPhi_prime_mul {p m : Nat} (hp : IsPrime p) (hm : m ≥ 1) (hnd : ¬ p ∣ m) :
    ratEq (sumSigmaOverPhi (p * m)) (rmul (2 * p, p - 1) (sumSigmaOverPhi m)) := by
  have hpm : p * m ≥ 1 := Nat.mul_pos (by have := hp.1; omega) hm
  let f : Nat → Nat × Nat := fun d => (sigma d, phi d)
  have hf_pm : ∀ d ∈ divisors (p * m), (f d).2 > 0 := fun d hd => phi_pos ((mem_divisors hpm).mp hd).1
  have hf_m : ∀ d ∈ divisors m, (f d).2 > 0 := fun d hd => phi_pos ((mem_divisors hm).mp hd).1
  have hf_map : ∀ d ∈ (divisors m).map (p * ·), (f d).2 > 0 := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
    exact phi_pos (Nat.mul_pos (by have := hp.1; omega) ((mem_divisors hm).mp he).1)
  have s1 := sumSigmaOverPhi_ratEq_ratSum hpm
  have s2 := ratSum_eq_of_nodup_mem_iff (f := f) (nodup_divisors (p * m))
    (nodup_divisors_prime_mul_rhs hp hm hnd) (divisors_prime_mul_iff hp hm hnd) hf_pm
  have s3 := ratSum_append (f := f) (divisors m) ((divisors m).map (p * ·)) hf_m hf_map
  have hscale : ∀ d ∈ divisors m, ratEq (f (p * d)) (rmul (p + 1, p - 1) (f d)) := by
    intro d hd
    rcases (mem_divisors hm).mp hd with ⟨hd1, hdm⟩
    have hnd_d : ¬ p ∣ d := fun hpd => hnd (Nat.dvd_trans hpd hdm)
    simp only [f, rmul, ratEq]
    rw [sigma_prime_mul hp hd1 hnd_d, phi_prime_mul hp hd1 hnd_d]
  have hp1_pos : p - 1 > 0 := by have := hp.1; omega
  have s4 := ratEq_radd (ratEq_refl (ratSum f (divisors m)))
    (ratSum_map_scale (f := f) (p + 1, p - 1) (divisors m) (p * ·) hscale hp1_pos hf_m)
  have s5 : ratEq (radd (ratSum f (divisors m)) (rmul (p + 1, p - 1) (ratSum f (divisors m))))
                  (rmul (2 * p, p - 1) (ratSum f (divisors m))) := by
    have h2p : (p - 1) + (p + 1) = 2 * p := by have := hp.1; omega
    cases hsm : ratSum f (divisors m) with | mk a b =>
    simp only [ratEq, radd, rmul]
    have hnum : a * ((p - 1) * b) + (p + 1) * a * b = 2 * p * a * b := by
      calc a * ((p - 1) * b) + (p + 1) * a * b
          = (p - 1) * (a * b) + (p + 1) * (a * b) := by
              congr 1 <;> ac_rfl
        _ = ((p - 1) + (p + 1)) * (a * b) := by rw [← Nat.add_mul]
        _ = (2 * p) * (a * b) := by rw [h2p]
        _ = 2 * p * a * b := by ac_rfl
    rw [hnum]
    ac_rfl
  have s6 := ratEq_rmul (ratEq_refl (2 * p, p - 1)) (ratEq_symm (sumSigmaOverPhi_ratEq_ratSum hm))
  have t12 := ratEq_trans (ratSum_den_pos hf_pm) s1 s2
  have t13 := ratEq_trans (ratSum_den_pos (fun d hd => by
    rcases List.mem_append.mp hd with h | h; exact hf_m d h; exact hf_map d h)) t12 s3
  have t14 := ratEq_trans (Nat.mul_pos (ratSum_den_pos hf_m) (ratSum_den_pos hf_map)) t13 s4
  have t15 := ratEq_trans (Nat.mul_pos (ratSum_den_pos hf_m) (Nat.mul_pos hp1_pos (ratSum_den_pos hf_m))) t14 s5
  exact ratEq_trans (Nat.mul_pos hp1_pos (ratSum_den_pos hf_m)) t15 s6

theorem dvd_iff_of_ratEq {x y : Nat × Nat} (hx : x.2 > 0) (hy : y.2 > 0) (heq : ratEq x y) :
    x.2 ∣ x.1 ↔ y.2 ∣ y.1 := by
  unfold ratEq at heq
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : y.2 * q * x.2 = y.1 * x.2 := by
      calc y.2 * q * x.2 = (x.2 * q) * y.2 := by ac_rfl
        _ = x.1 * y.2 := by rw [← hq]
        _ = y.1 * x.2 := heq
    exact (Nat.eq_of_mul_eq_mul_right hx hmul).symm
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : x.1 * y.2 = x.2 * q * y.2 := by
      calc x.1 * y.2 = y.1 * x.2 := heq
        _ = (y.2 * q) * x.2 := by rw [hq]
        _ = x.2 * q * y.2 := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right hy hmul

/-! ## 5. Squarefree Factorization & `inA068991_squarefree_iff` -/

theorem mem_primeFactors {k p : Nat} (hk : k ≥ 1) :
    p ∈ primeFactors k ↔ IsPrime p ∧ p ∣ k := by
  unfold primeFactors
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, isPrimeBool_iff, beq_iff_eq]
  constructor
  · rintro ⟨_, hp, hmod⟩
    exact ⟨hp, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨hp, hdvd⟩
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
    exact ⟨by omega, hp, Nat.mod_eq_zero_of_dvd hdvd⟩

theorem nodup_primeFactors (k : Nat) : (primeFactors k).Nodup :=
  nodup_filter _ List.nodup_range

theorem pairwise_lt_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact List.mem_range.mp ha

theorem pairwise_filter {R : Nat → Nat → Prop} (p : Nat → Bool) {l : List Nat}
    (h : l.Pairwise R) : (l.filter p).Pairwise R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    simp only [List.filter_cons]
    cases p x
    · exact ih hxs
    · exact List.pairwise_cons.mpr ⟨fun y hy => hx y (List.mem_filter.mp hy).1, ih hxs⟩

theorem pairwise_lt_primeFactors (k : Nat) : (primeFactors k).Pairwise (· < ·) :=
  pairwise_filter _ (pairwise_lt_range (k + 1))

theorem squarefree_factor_props {k : Nat} (hsf : IsSquarefree k) :
    listProd (primeFactors k) = k ∧
    phi k = listProd ((primeFactors k).map (· - 1)) ∧
    ratEq (sumSigmaOverPhi k) (2 ^ (primeFactors k).length * k, phi k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have hpf : primeFactors 1 = [] := by decide
      have hphi1 : phi 1 = 1 := by decide
      have hsum1 : sumSigmaOverPhi 1 = (1, 1) := by decide
      rw [hpf, hphi1, hsum1]
      simp [listProd, ratEq]
    · have hk2 : k ≥ 2 := by have := hsf.1; omega
      rcases exists_prime_dvd hk2 with ⟨p, hp, hpk⟩
      rcases hpk with ⟨m, rfl⟩
      have hm1 : m ≥ 1 := by
        cases m with
        | zero => simp at hk2
        | succ _ => omega
      have hnd : ¬ p ∣ m := fun hpm => hsf.2 p hp (Nat.mul_dvd_mul_left p hpm)
      have hsf_m : IsSquarefree m := ⟨hm1, fun q hq hqq => hsf.2 q hq (Nat.dvd_trans hqq (Nat.dvd_mul_left m p))⟩
      have hm_lt : m < p * m := by
        have hp2 := hp.1
        have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm1
        simpa using this
      rcases ih m hm_lt hsf_m with ⟨hprod_m, hphi_m, hsum_m⟩
      have hpf_iff : ∀ q, q ∈ primeFactors (p * m) ↔ q ∈ p :: primeFactors m := by
        intro q
        rw [mem_primeFactors (Nat.mul_pos (by have := hp.1; omega) hm1), List.mem_cons, mem_primeFactors hm1]
        constructor
        · rintro ⟨hq, hqpm⟩
          rcases prime_dvd_mul hq hqpm with hqp | hqm
          · left
            rcases hp.2 q hqp with h1 | heq
            · have := hq.1; omega
            · exact heq
          · right; exact ⟨hq, hqm⟩
        · rintro (rfl | ⟨hq, hqm⟩)
          · exact ⟨hp, Nat.dvd_mul_right _ _⟩
          · exact ⟨hq, Nat.dvd_trans hqm (Nat.dvd_mul_left m p)⟩
      have hp_not_m : p ∉ primeFactors m := fun hm' => hnd ((mem_primeFactors hm1).mp hm').2
      have hnd_cons : (p :: primeFactors m).Nodup := List.nodup_cons.mpr ⟨hp_not_m, nodup_primeFactors m⟩
      have hprod_pm : listProd (primeFactors (p * m)) = p * m := by
        rw [listProd_eq_of_nodup_mem_iff (nodup_primeFactors (p * m)) hnd_cons hpf_iff]
        simp only [listProd, hprod_m]
      have hlen_pm : (primeFactors (p * m)).length = (primeFactors m).length + 1 := by
        rw [length_eq_of_nodup_mem_iff (nodup_primeFactors (p * m)) hnd_cons hpf_iff]
        simp
      have hphi_pm : phi (p * m) = listProd ((primeFactors (p * m)).map (· - 1)) := by
        rw [phi_prime_mul hp hm1 hnd, hphi_m]
        have hmap_nd1 : ((primeFactors (p * m)).map (· - 1)).Nodup := by
          have : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x ≥ 1) → (l.map (· - 1)).Nodup := by
            intro l hnd' hpos
            induction l with
            | nil => simp
            | cons a as iha =>
              have ⟨ha, has⟩ := List.nodup_cons.mp hnd'
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨?_, iha has (fun x hx => hpos x (List.mem_cons_of_mem _ hx))⟩
              intro hmem
              rcases List.mem_map.mp hmem with ⟨b, hb, hbe⟩
              have ha1 := hpos a (List.mem_cons_self ..)
              have hb1 := hpos b (List.mem_cons_of_mem _ hb)
              have : b = a := by omega
              subst this; exact ha hb
          exact this _ (nodup_primeFactors (p * m)) (fun q hq => by
            have := ((mem_primeFactors (Nat.mul_pos (by have := hp.1; omega) hm1)).mp hq).1.1; omega)
        have hmap_nd2 : ((p :: primeFactors m).map (· - 1)).Nodup := by
          have : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x ≥ 1) → (l.map (· - 1)).Nodup := by
            intro l hnd' hpos
            induction l with
            | nil => simp
            | cons a as iha =>
              have ⟨ha, has⟩ := List.nodup_cons.mp hnd'
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨?_, iha has (fun x hx => hpos x (List.mem_cons_of_mem _ hx))⟩
              intro hmem
              rcases List.mem_map.mp hmem with ⟨b, hb, hbe⟩
              have ha1 := hpos a (List.mem_cons_self ..)
              have hb1 := hpos b (List.mem_cons_of_mem _ hb)
              have : b = a := by omega
              subst this; exact ha hb
          exact this _ hnd_cons (fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hqm
            · have := hp.1; omega
            · have := ((mem_primeFactors hm1).mp hqm).1.1; omega)
        have hmap_iff : ∀ y, y ∈ (primeFactors (p * m)).map (· - 1) ↔ y ∈ (p :: primeFactors m).map (· - 1) := by
          intro y
          simp only [List.mem_map]
          constructor
          · rintro ⟨q, hq, rfl⟩; exact ⟨q, (hpf_iff q).mp hq, rfl⟩
          · rintro ⟨q, hq, rfl⟩; exact ⟨q, (hpf_iff q).mpr hq, rfl⟩
        rw [listProd_eq_of_nodup_mem_iff hmap_nd1 hmap_nd2 hmap_iff]
        simp [listProd]
      have hsum_pm : ratEq (sumSigmaOverPhi (p * m)) (2 ^ (primeFactors (p * m)).length * (p * m), phi (p * m)) := by
        have s1 := sumSigmaOverPhi_prime_mul hp hm1 hnd
        have s2 := ratEq_rmul (ratEq_refl (2 * p, p - 1)) hsum_m
        have hp1_pos : p - 1 > 0 := by have := hp.1; omega
        have s12 := ratEq_trans (Nat.mul_pos hp1_pos (sumSigmaOverPhi_den_pos hm1)) s1 s2
        have hEq : rmul (2 * p, p - 1) (2 ^ (primeFactors m).length * m, phi m) =
                   (2 ^ (primeFactors (p * m)).length * (p * m), phi (p * m)) := by
          simp only [rmul, Prod.mk.injEq]
          constructor
          · rw [hlen_pm, Nat.pow_succ]
            ac_rfl
          · rw [phi_prime_mul hp hm1 hnd]
        rw [hEq] at s12
        exact s12
      exact ⟨hprod_pm, hphi_pm, hsum_pm⟩

/-- Theorem 1: For squarefree k, k ∈ A068991 iff phi(k) | 2^(omega(k)) * k. -/
theorem inA068991_squarefree_iff {k : Nat} (hsf : IsSquarefree k) :
    InA068991 k ↔ phi k ∣ 2 ^ (primeFactors k).length * k := by
  have ⟨_, _, hsum⟩ := squarefree_factor_props hsf
  unfold InA068991
  constructor
  · intro ⟨hk1, hdvd⟩
    exact (dvd_iff_of_ratEq (sumSigmaOverPhi_den_pos hk1) (show (2 ^ (primeFactors k).length * k, phi k).2 > 0 from phi_pos hk1) hsum).mp hdvd
  · intro hdvd
    exact ⟨hsf.1, (dvd_iff_of_ratEq (sumSigmaOverPhi_den_pos hsf.1) (show (2 ^ (primeFactors k).length * k, phi k).2 > 0 from phi_pos hsf.1) hsum).mpr hdvd⟩

/-! ## 6. 2-adic Valuation, Odd Part, and the Odd Prime-Chain Classification -/

def v2 (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then 1 + v2 (n / 2) else 0
termination_by n
decreasing_by omega

def oddPart (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then oddPart (n / 2) else n
termination_by n
decreasing_by omega

theorem v2_odd {n : Nat} (h : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  split
  · next hcond => omega
  · rfl

theorem oddPart_odd {n : Nat} (h : n % 2 = 1) : oddPart n = n := by
  unfold oddPart
  split
  · next hcond => omega
  · rfl

theorem v2_two_mul {n : Nat} (hn : n > 0) : v2 (2 * n) = 1 + v2 n := by
  conv => lhs; unfold v2
  have hcond : 2 * n > 0 ∧ (2 * n) % 2 = 0 := ⟨by omega, by omega⟩
  rw [dif_pos hcond]
  have hdiv : 2 * n / 2 = n := by omega
  rw [hdiv]

theorem oddPart_two_mul {n : Nat} (hn : n > 0) : oddPart (2 * n) = oddPart n := by
  conv => lhs; unfold oddPart
  have hcond : 2 * n > 0 ∧ (2 * n) % 2 = 0 := ⟨by omega, by omega⟩
  rw [dif_pos hcond]
  have hdiv : 2 * n / 2 = n := by omega
  rw [hdiv]

theorem two_pow_v2_mul_oddPart {n : Nat} (hn : n > 0) :
    2 ^ v2 n * oddPart n = n ∧ oddPart n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases heven : n % 2 = 0
    · have hhalf : n / 2 > 0 := by omega
      have hlt : n / 2 < n := by omega
      have heq : n = 2 * (n / 2) := by omega
      rcases ih (n / 2) hlt hhalf with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · conv => lhs; rw [heq]
        rw [v2_two_mul hhalf, oddPart_two_mul hhalf, Nat.pow_add, Nat.pow_one, Nat.mul_assoc, h1, ← heq]
      · rw [heq, oddPart_two_mul hhalf]; exact h2
    · have hodd : n % 2 = 1 := by omega
      rw [v2_odd hodd, oddPart_odd hodd, Nat.pow_zero, Nat.one_mul]
      exact ⟨rfl, hodd⟩

theorem v2_pow_two_mul {e m : Nat} (hm : m > 0) : v2 (2 ^ e * m) = e + v2 m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    rw [v2_two_mul (Nat.mul_pos (Nat.pow_pos (by omega)) hm), ih]
    omega

theorem oddPart_pow_two_mul {e m : Nat} (hm : m > 0) : oddPart (2 ^ e * m) = oddPart m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    rw [oddPart_two_mul (Nat.mul_pos (Nat.pow_pos (by omega)) hm), ih]

theorem v2_mul {a b : Nat} (ha : a > 0) (hb : b > 0) : v2 (a * b) = v2 a + v2 b := by
  have ⟨ha1, ha2⟩ := two_pow_v2_mul_oddPart ha
  have ⟨hb1, hb2⟩ := two_pow_v2_mul_oddPart hb
  have hab : a * b = 2 ^ (v2 a + v2 b) * (oddPart a * oddPart b) := by
    rw [Nat.pow_add]
    calc a * b = (2 ^ v2 a * oddPart a) * (2 ^ v2 b * oddPart b) := by rw [ha1, hb1]
      _ = 2 ^ v2 a * 2 ^ v2 b * (oddPart a * oddPart b) := by ac_rfl
  have hodd : (oddPart a * oddPart b) % 2 = 1 := by
    rw [Nat.mul_mod, ha2, hb2]
  have hpos : oddPart a * oddPart b > 0 := by omega
  rw [hab, v2_pow_two_mul hpos, v2_odd hodd, Nat.add_zero]

theorem oddPart_mul {a b : Nat} (ha : a > 0) (hb : b > 0) :
    oddPart (a * b) = oddPart a * oddPart b := by
  have ⟨ha1, ha2⟩ := two_pow_v2_mul_oddPart ha
  have ⟨hb1, hb2⟩ := two_pow_v2_mul_oddPart hb
  have hab : a * b = 2 ^ (v2 a + v2 b) * (oddPart a * oddPart b) := by
    rw [Nat.pow_add]
    calc a * b = (2 ^ v2 a * oddPart a) * (2 ^ v2 b * oddPart b) := by rw [ha1, hb1]
      _ = 2 ^ v2 a * 2 ^ v2 b * (oddPart a * oddPart b) := by ac_rfl
  have hodd : (oddPart a * oddPart b) % 2 = 1 := by
    rw [Nat.mul_mod, ha2, hb2]
  have hpos : oddPart a * oddPart b > 0 := by omega
  rw [hab, oddPart_pow_two_mul hpos, oddPart_odd hodd]

theorem v2_le_of_dvd {a b : Nat} (ha : a > 0) (hb : b > 0) (h : a ∣ b) : v2 a ≤ v2 b := by
  rcases h with ⟨q, rfl⟩
  have hq : q > 0 := by
    cases q with
    | zero => simp at hb
    | succ _ => omega
  rw [v2_mul ha hq]; omega

theorem oddPart_dvd_of_dvd {a b : Nat} (ha : a > 0) (hb : b > 0) (h : a ∣ b) :
    oddPart a ∣ oddPart b := by
  rcases h with ⟨q, rfl⟩
  have hq : q > 0 := by
    cases q with
    | zero => simp at hb
    | succ _ => omega
  rw [oddPart_mul ha hq]
  exact Nat.dvd_mul_right _ _

theorem gcd_two_pow_odd (e : Nat) {m : Nat} (hm : m % 2 = 1) : Nat.gcd (2 ^ e) m = 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm, Nat.gcd_comm]
    apply gcd_mul_right_eq_one
    · rw [Nat.gcd_comm]
      exact coprime_of_prime_not_dvd (by
        refine ⟨by omega, fun d hd => ?_⟩
        have hle := Nat.le_of_dvd (by omega) hd
        have hd0 : d > 0 := by
          cases d with
          | zero => have := Nat.zero_dvd.mp hd; omega
          | succ _ => omega
        omega) (fun h2 => by have := Nat.mod_eq_zero_of_dvd h2; omega)
    · rw [Nat.gcd_comm]; exact ih

theorem listProd_v2 {l : List Nat} (hl : ∀ x ∈ l, x > 0) :
    v2 (listProd l) = listSum (l.map v2) := by
  induction l with
  | nil => simp [listProd, listSum, v2_odd (by omega : 1 % 2 = 1)]
  | cons x xs ih =>
    simp only [listProd, List.map_cons, listSum]
    have hx : x > 0 := hl x (List.mem_cons_self ..)
    have hxs : listProd xs > 0 := listProd_pos (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [v2_mul hx hxs, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]

theorem listProd_oddPart {l : List Nat} (hl : ∀ x ∈ l, x > 0) :
    oddPart (listProd l) = listProd (l.map oddPart) := by
  induction l with
  | nil => simp [listProd, oddPart_odd (by omega : 1 % 2 = 1)]
  | cons x xs ih =>
    simp only [listProd, List.map_cons]
    have hx : x > 0 := hl x (List.mem_cons_self ..)
    have hxs : listProd xs > 0 := listProd_pos (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [oddPart_mul hx hxs, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]

theorem prime_not_dvd_listProd_gt {p : Nat} {l : List Nat} (hp : IsPrime p)
    (hl : ∀ q ∈ l, IsPrime q ∧ p < q) : ¬ p ∣ listProd l := by
  intro hd
  rcases prime_dvd_listProd hp hd with ⟨q, hq, hpq⟩
  rcases hl q hq with ⟨hq_prime, hlt⟩
  rcases hq_prime.2 p hpq with h1 | heq
  · have := hp.1; omega
  · omega

theorem odd_prime_v2_pos {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : v2 (p - 1) ≥ 1 := by
  have hge : p ≥ 3 := by have := hp.1; omega
  have hev : p - 1 = 2 * ((p - 1) / 2) := by omega
  rw [hev, v2_two_mul (by omega)]
  omega

theorem v2_two : v2 2 = 1 := by
  rw [show (2 : Nat) = 2 * 1 from rfl, v2_two_mul (by omega), v2_odd (by omega)]

theorem v2_six : v2 6 = 1 := by
  rw [show (6 : Nat) = 2 * 3 from rfl, v2_two_mul (by omega), v2_odd (by omega)]

theorem dvd_prime_eq_one_or_self {u p : Nat} (hp : IsPrime p) (hu : u ∣ p) : u = 1 ∨ u = p :=
  hp.2 u hu

/-- Core Combinatorial Lemma: Any strictly increasing list `L` of odd primes with `v2(q - 1) = 1`
    whose half-predecessors satisfy `Prod_{q in L} ((q - 1) / 2) | Prod_{q in L} q`
    must be `[]`, `[3]`, or `[3, 7]`. -/
theorem odd_chain_classification {L : List Nat}
    (hinc : L.Pairwise (· < ·))
    (hpr : ∀ q ∈ L, IsPrime q ∧ q % 2 = 1 ∧ v2 (q - 1) = 1)
    (hdvd : listProd (L.map (fun q => (q - 1) / 2)) ∣ listProd L) :
    L = [] ∨ L = [3] ∨ L = [3, 7] := by
  cases L with
  | nil => exact Or.inl rfl
  | cons q₁ rest =>
    have ⟨hq₁_lt, hrest_inc⟩ := List.pairwise_cons.mp hinc
    have ⟨hq₁_pr, hq₁_odd, hq₁_v2⟩ := hpr q₁ (List.mem_cons_self ..)
    have hq₁_ge3 : q₁ ≥ 3 := by have := hq₁_pr.1; omega
    -- First show q₁ = 3
    have hq₁_eq3 : q₁ = 3 := by
      have hu₁_dvd : (q₁ - 1) / 2 ∣ listProd (q₁ :: rest) :=
        Nat.dvd_trans (Nat.dvd_mul_right _ _) hdvd
      by_cases hu₁ : (q₁ - 1) / 2 = 1
      · omega
      · exfalso
        have hu₁_ge2 : (q₁ - 1) / 2 ≥ 2 := by omega
        rcases exists_prime_dvd hu₁_ge2 with ⟨r, hr_pr, hr_dvd⟩
        have hr_le : r ≤ (q₁ - 1) / 2 := Nat.le_of_dvd (by omega) hr_dvd
        have hr_lt : r < q₁ := by omega
        rcases prime_dvd_listProd hr_pr (Nat.dvd_trans hr_dvd hu₁_dvd) with ⟨x, hx, hrx⟩
        rcases List.mem_cons.mp hx with rfl | hxm
        · rcases hq₁_pr.2 r hrx with h1 | heq
          · have := hr_pr.1; omega
          · omega
        · have hx_pr := (hpr x (List.mem_cons_of_mem _ hxm)).1
          have hq1_lt_x := hq₁_lt x hxm
          rcases hx_pr.2 r hrx with h1 | heq
          · have := hr_pr.1; omega
          · omega
    subst hq₁_eq3
    cases rest with
    | nil => exact Or.inr (Or.inl rfl)
    | cons q₂ rest₂ =>
      have ⟨hq₂_lt, hrest₂_inc⟩ := List.pairwise_cons.mp hrest_inc
      have ⟨hq₂_pr, hq₂_odd, hq₂_v2⟩ := hpr q₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3_lt_q2 : 3 < q₂ := hq₁_lt q₂ (List.mem_cons_self ..)
      -- Next show q₂ = 7
      have hq₂_eq7 : q₂ = 7 := by
        simp only [List.map_cons, listProd] at hdvd
        have hu₂_dvd : (q₂ - 1) / 2 ∣ 3 * (q₂ * listProd rest₂) := by
          have : (q₂ - 1) / 2 ∣ (3 - 1) / 2 * ((q₂ - 1) / 2 * listProd (rest₂.map (fun q => (q - 1) / 2))) := by
            have : (3 - 1) / 2 = 1 := rfl
            rw [this, Nat.one_mul]
            exact Nat.dvd_mul_right _ _
          exact Nat.dvd_trans this hdvd
        have hcop_rest : Nat.gcd ((q₂ - 1) / 2) (q₂ * listProd rest₂) = 1 := by
          -- Every prime factor of (q₂ - 1) / 2 is < q₂, hence cannot divide q₂ or any x ∈ rest₂
          apply Classical.byContradiction
          intro hne
          have hg_pos : Nat.gcd ((q₂ - 1) / 2) (q₂ * listProd rest₂) > 0 :=
            Nat.gcd_pos_of_pos_left _ (by omega)
          have hg_ge2 : Nat.gcd ((q₂ - 1) / 2) (q₂ * listProd rest₂) ≥ 2 := by omega
          rcases exists_prime_dvd hg_ge2 with ⟨r, hr_pr, hr_g⟩
          have hr_u : r ∣ (q₂ - 1) / 2 := Nat.dvd_trans hr_g (Nat.gcd_dvd_left _ _)
          have hr_p : r ∣ q₂ * listProd rest₂ := Nat.dvd_trans hr_g (Nat.gcd_dvd_right _ _)
          have hr_lt : r < q₂ := by
            have := Nat.le_of_dvd (by omega) hr_u; omega
          rcases prime_dvd_mul hr_pr hr_p with hrq2 | hrr2
          · rcases hq₂_pr.2 r hrq2 with h1 | heq
            · have := hr_pr.1; omega
            · omega
          · rcases prime_dvd_listProd hr_pr hrr2 with ⟨x, hx, hrx⟩
            have hx_pr := (hpr x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).1
            have hq2_lt_x := hq₂_lt x hx
            rcases hx_pr.2 r hrx with h1 | heq
            · have := hr_pr.1; omega
            · omega
        have hu₂_dvd_3 : (q₂ - 1) / 2 ∣ 3 :=
          dvd_mul_of_coprime hcop_rest (by rw [Nat.mul_comm]; exact hu₂_dvd)
        have h3_pr : IsPrime 3 := (hpr 3 (List.mem_cons_self ..)).1
        rcases h3_pr.2 _ hu₂_dvd_3 with h1 | h3
        · omega
        · omega
      subst hq₂_eq7
      cases rest₂ with
      | nil => exact Or.inr (Or.inr rfl)
      | cons q₃ rest₃ =>
        exfalso
        have ⟨hq₃_lt, _⟩ := List.pairwise_cons.mp hrest₂_inc
        have ⟨hq₃_pr, hq₃_odd, _⟩ := hpr q₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have h7_lt_q3 : 7 < q₃ := hq₂_lt q₃ (List.mem_cons_self ..)
        simp only [List.map_cons, listProd] at hdvd
        have h3u3_dvd : 3 * ((q₃ - 1) / 2) ∣ 3 * (7 * (q₃ * listProd rest₃)) := by
          have : 3 * ((q₃ - 1) / 2) ∣ 1 * (3 * (((q₃ - 1) / 2) * listProd (rest₃.map (fun q => (q - 1) / 2)))) := by
            rw [Nat.one_mul, ← Nat.mul_assoc]
            exact Nat.dvd_mul_right _ _
          exact Nat.dvd_trans this hdvd
        have hu₃_dvd : (q₃ - 1) / 2 ∣ 7 * (q₃ * listProd rest₃) := by
          rcases h3u3_dvd with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have : 3 * (7 * (q₃ * listProd rest₃)) = 3 * (((q₃ - 1) / 2) * t) := by
            rw [ht, Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        have hcop_rest3 : Nat.gcd ((q₃ - 1) / 2) (q₃ * listProd rest₃) = 1 := by
          apply Classical.byContradiction
          intro hne
          have hg_pos : Nat.gcd ((q₃ - 1) / 2) (q₃ * listProd rest₃) > 0 :=
            Nat.gcd_pos_of_pos_left _ (by omega)
          have hg_ge2 : Nat.gcd ((q₃ - 1) / 2) (q₃ * listProd rest₃) ≥ 2 := by omega
          rcases exists_prime_dvd hg_ge2 with ⟨r, hr_pr, hr_g⟩
          have hr_u : r ∣ (q₃ - 1) / 2 := Nat.dvd_trans hr_g (Nat.gcd_dvd_left _ _)
          have hr_p : r ∣ q₃ * listProd rest₃ := Nat.dvd_trans hr_g (Nat.gcd_dvd_right _ _)
          have hr_lt : r < q₃ := by
            have := Nat.le_of_dvd (by omega) hr_u; omega
          rcases prime_dvd_mul hr_pr hr_p with hrq3 | hrr3
          · rcases hq₃_pr.2 r hrq3 with h1 | heq
            · have := hr_pr.1; omega
            · omega
          · rcases prime_dvd_listProd hr_pr hrr3 with ⟨x, hx, hrx⟩
            have hx_pr := (hpr x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))).1
            have hq3_lt_x := hq₃_lt x hx
            rcases hx_pr.2 r hrx with h1 | heq
            · have := hr_pr.1; omega
            · omega
        have hu₃_dvd_7 : (q₃ - 1) / 2 ∣ 7 :=
          dvd_mul_of_coprime hcop_rest3 (by rw [Nat.mul_comm]; exact hu₃_dvd)
        have h7_pr : IsPrime 7 := (hpr 7 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
        rcases h7_pr.2 _ hu₃_dvd_7 with h1 | h7
        · omega
        · have hq3_eq15 : q₃ = 15 := by omega
          subst hq3_eq15
          rcases hq₃_pr.2 3 ⟨5, rfl⟩ with h1 | h15 <;> omega

theorem listSum_ge_of_forall {l : List Nat} {f : Nat → Nat} (hf : ∀ x ∈ l, f x ≥ 1) :
    listSum (l.map f) ≥ l.length := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, List.length_cons]
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

theorem forall_eq_one_of_listSum_eq_length {l : List Nat} {f : Nat → Nat}
    (hf : ∀ x ∈ l, f x ≥ 1) (hsum : listSum (l.map f) ≤ l.length) :
    ∀ x ∈ l, f x = 1 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    simp only [List.map_cons, listSum, List.length_cons] at hsum
    have ha := hf a (List.mem_cons_self ..)
    have has_ge := listSum_ge_of_forall (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have ha1 : f a = 1 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxm
    · exact ha1
    · exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (by omega) x hxm

theorem listSum_map_ge_mem_plus_rest {l : List Nat} {f : Nat → Nat} {x₀ : Nat}
    (hx₀ : x₀ ∈ l) (hf : ∀ x ∈ l, f x ≥ 1) :
    listSum (l.map f) ≥ f x₀ + (l.length - 1) := by
  induction l with
  | nil => cases hx₀
  | cons a as ih =>
    simp only [List.map_cons, listSum, List.length_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hxm
    · have has_ge := listSum_ge_of_forall (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      omega
    · have ha := hf a (List.mem_cons_self ..)
      have hrec := ih hxm (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      have hlen : as.length ≥ 1 := List.length_pos_of_mem hxm
      omega

theorem forall_ne_eq_one_of_excess_two {l : List Nat} {f : Nat → Nat} {x₀ : Nat}
    (_hnd : l.Nodup) (hx₀ : x₀ ∈ l) (hf : ∀ x ∈ l, f x ≥ 1)
    (hx₀_ge3 : f x₀ ≥ 3) (hsum : listSum (l.map f) ≤ l.length + 2) :
    f x₀ = 3 ∧ ∀ x ∈ l, x ≠ x₀ → f x = 1 := by
  have hge := listSum_map_ge_mem_plus_rest hx₀ hf
  have hlen : l.length ≥ 1 := List.length_pos_of_mem hx₀
  have hfx0 : f x₀ = 3 := by omega
  refine ⟨hfx0, ?_⟩
  intro x hx hne
  have hmem_er : x ∈ eraseOne x₀ l := mem_eraseOne_of_ne hne hx
  have hsum_er : listSum (l.map f) = f x₀ + listSum ((eraseOne x₀ l).map f) := by
    clear hmem_er hne hx hfx0 hlen hge hsum hx₀_ge3 hf _hnd
    induction l with
    | nil => cases hx₀
    | cons a as ih =>
      simp only [eraseOne, List.map_cons, listSum]
      by_cases ha : a = x₀
      · subst ha; simp
      · have hbeq : (a == x₀) = false := beq_false_of_ne ha
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum]
        rcases List.mem_cons.mp hx₀ with rfl | hxm
        · exact absurd rfl ha
        · rw [ih hxm]; omega
  have hlen_er := length_eraseOne hx₀
  have hsum_er_le : listSum ((eraseOne x₀ l).map f) ≤ (eraseOne x₀ l).length := by omega
  exact forall_eq_one_of_listSum_eq_length
    (fun y hy => hf y (mem_of_mem_eraseOne hy)) hsum_er_le x hmem_er

/-- Theorem 2: Complete classification of odd squarefree terms of OEIS A068991:
    k = 1, k = 3, or k = 21. -/
theorem a068991_squarefree_odd_classification {k : Nat}
    (hsf : IsSquarefree k) (hA : InA068991 k) (hodd : k % 2 = 1) :
    k = 1 ∨ k = 3 ∨ k = 21 := by
  have ⟨hprod, hphi, _⟩ := squarefree_factor_props hsf
  have hdvd : phi k ∣ 2 ^ (primeFactors k).length * k := (inA068991_squarefree_iff hsf).mp hA
  have hpos_pm1 : ∀ q ∈ (primeFactors k).map (· - 1), q > 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have := ((mem_primeFactors hsf.1).mp hp).1.1; omega
  have hall_odd : ∀ p ∈ primeFactors k, IsPrime p ∧ p % 2 = 1 := by
    intro p hp
    have ⟨hpr, hpk⟩ := (mem_primeFactors hsf.1).mp hp
    refine ⟨hpr, ?_⟩
    by_cases hp2 : p % 2 = 0
    · exfalso
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp2
      have h2k : 2 ∣ k := Nat.dvd_trans h2p hpk
      have := Nat.mod_eq_zero_of_dvd h2k; omega
    · omega
  have hv2_le : v2 (phi k) ≤ (primeFactors k).length := by
    have h1 := v2_le_of_dvd (phi_pos hsf.1) (Nat.mul_pos (Nat.pow_pos (by omega)) hsf.1) hdvd
    rw [v2_pow_two_mul hsf.1, v2_odd hodd, Nat.add_zero] at h1
    exact h1
  rw [hphi, listProd_v2 hpos_pm1, List.map_map] at hv2_le
  have hv2_eq1 : ∀ p ∈ primeFactors k, v2 (p - 1) = 1 := by
    apply forall_eq_one_of_listSum_eq_length
    · intro p hp
      rcases hall_odd p hp with ⟨hpr, hpo⟩
      exact odd_prime_v2_pos hpr hpo
    · exact hv2_le
  have hodd_dvd : oddPart (phi k) ∣ oddPart (2 ^ (primeFactors k).length * k) :=
    oddPart_dvd_of_dvd (phi_pos hsf.1) (Nat.mul_pos (Nat.pow_pos (by omega)) hsf.1) hdvd
  rw [oddPart_pow_two_mul hsf.1, oddPart_odd hodd, hphi, listProd_oddPart hpos_pm1, List.map_map] at hodd_dvd
  have hmap_eq : (primeFactors k).map (oddPart ∘ fun x => x - 1) =
                 (primeFactors k).map (fun p => (p - 1) / 2) := by
    have hgen : ∀ l : List Nat, (∀ p ∈ l, IsPrime p ∧ p % 2 = 1 ∧ v2 (p - 1) = 1) →
        l.map (fun p => oddPart (p - 1)) = l.map (fun p => (p - 1) / 2) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons]
        congr 1
        · rcases hl a (List.mem_cons_self ..) with ⟨hpr, _, hv⟩
          have ha_pos : a - 1 > 0 := by have := hpr.1; omega
          have ⟨h1, _⟩ := two_pow_v2_mul_oddPart ha_pos
          rw [hv, Nat.pow_one] at h1
          omega
        · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact hgen (primeFactors k) (fun p hp =>
      ⟨(hall_odd p hp).1, (hall_odd p hp).2, hv2_eq1 p hp⟩)
  rw [hmap_eq] at hodd_dvd
  have hodd_dvd' : listProd ((primeFactors k).map (fun p => (p - 1) / 2)) ∣ listProd (primeFactors k) := by rw [hprod]; exact hodd_dvd
  have hclass := odd_chain_classification (pairwise_lt_primeFactors k)
    (fun p hp => ⟨(hall_odd p hp).1, (hall_odd p hp).2, hv2_eq1 p hp⟩) hodd_dvd'
  rcases hclass with h0 | h1 | h2
  · rw [h0] at hprod; simp [listProd] at hprod; exact Or.inl hprod.symm
  · rw [h1] at hprod; simp [listProd] at hprod; exact Or.inr (Or.inl hprod.symm)
  · rw [h2] at hprod; simp [listProd] at hprod; exact Or.inr (Or.inr hprod.symm)

theorem listProd_filter_dvd {l : List Nat} (p : Nat → Bool) :
    listProd (l.filter p) ∣ listProd l := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [List.filter_cons, listProd]
    cases p x
    · exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)
    · exact Nat.mul_dvd_mul_left x ih

theorem coprime_to_listProd {a : Nat} {l : List Nat} (h : ∀ x ∈ l, Nat.gcd a x = 1) :
    Nat.gcd a (listProd l) = 1 := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [listProd]
    exact gcd_mul_right_eq_one (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem listProd_partition_eq (p : Nat → Bool) (l : List Nat) :
    listProd l = listProd (l.filter p) * listProd (l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, listProd]
      rw [ih]; ac_rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, listProd]
      rw [ih]; ac_rfl

/-- Theorem 3: For every squarefree k ∈ A068991 and every odd prime p | k,
    v_2(p - 1) <= 2 (so 8 never divides p - 1). -/
theorem a068991_squarefree_v2_le_two {k p₀ : Nat}
    (hsf : IsSquarefree k) (hA : InA068991 k)
    (hp₀ : IsPrime p₀) (hp₀_odd : p₀ % 2 = 1) (hp₀_dvd : p₀ ∣ k) :
    v2 (p₀ - 1) ≤ 2 := by
  by_cases hodd : k % 2 = 1
  · rcases a068991_squarefree_odd_classification hsf hA hodd with rfl | rfl | rfl
    · have := Nat.le_of_dvd (by omega) hp₀_dvd; have := hp₀.1; omega
    · have hle := Nat.le_of_dvd (by omega) hp₀_dvd
      have hp2 := hp₀.1
      have : p₀ = 3 := by omega
      subst this; change v2 2 ≤ 2; rw [v2_two]; omega
    · have hp2 := hp₀.1
      have h37 : p₀ = 3 ∨ p₀ = 7 := by
        rcases prime_dvd_mul hp₀ (show p₀ ∣ 3 * 7 from hp₀_dvd) with h3 | h7
        · left; have := Nat.le_of_dvd (by omega) h3; omega
        · right
          have h7pr : IsPrime 7 := (isPrimeBool_iff 7).mp (by decide)
          rcases h7pr.2 p₀ h7 with h1 | h7e
          · omega
          · exact h7e
      rcases h37 with rfl | rfl
      · change v2 2 ≤ 2; rw [v2_two]; omega
      · change v2 6 ≤ 2; rw [v2_six]; omega
  · -- k is even and squarefree, so 2 | k and 4 ∤ k
    have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have h2_pr : IsPrime 2 := by
      refine ⟨by omega, fun d hd => ?_⟩
      have hle := Nat.le_of_dvd (by omega) hd
      have hd0 : d > 0 := by cases d with | zero => have := Nat.zero_dvd.mp hd; omega | succ _ => omega
      omega
    have h4_nd : ¬ 4 ∣ k := hsf.2 2 h2_pr
    have hv2_k : v2 k = 1 := by
      rcases h2k with ⟨m, rfl⟩
      have hm_odd : m % 2 = 1 := by
        by_cases he : m % 2 = 0
        · exfalso
          rcases Nat.dvd_of_mod_eq_zero he with ⟨t, rfl⟩
          exact h4_nd ⟨t, by omega⟩
        · omega
      rw [v2_two_mul (by omega), v2_odd hm_odd]
    have ⟨hprod, hphi, _⟩ := squarefree_factor_props hsf
    have hdvd : phi k ∣ 2 ^ (primeFactors k).length * k := (inA068991_squarefree_iff hsf).mp hA
    let ps_odd := (primeFactors k).filter (fun q => q != 2)
    have h2_mem : 2 ∈ primeFactors k := (mem_primeFactors hsf.1).mpr ⟨h2_pr, h2k⟩
    have hps_odd_iff : ∀ q, q ∈ ps_odd ↔ q ∈ eraseOne 2 (primeFactors k) := by
      intro q
      simp only [ps_odd, List.mem_filter, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨hq, hne⟩; exact mem_eraseOne_of_ne hne hq
      · intro hq
        exact ⟨mem_of_mem_eraseOne hq, fun h => not_mem_eraseOne_of_nodup (nodup_primeFactors k) (h ▸ hq)⟩
    have hlen_odd : ps_odd.length + 1 = (primeFactors k).length := by
      rw [length_eq_of_nodup_mem_iff (nodup_filter _ (nodup_primeFactors k))
          (nodup_eraseOne (nodup_primeFactors k)) hps_odd_iff]
      exact (length_eraseOne h2_mem).symm
    have hpos_pm1 : ∀ q ∈ (primeFactors k).map (· - 1), q > 0 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have := ((mem_primeFactors hsf.1).mp hp).1.1; omega
    have hv2_phi_le : v2 (phi k) ≤ ps_odd.length + 2 := by
      have h1 := v2_le_of_dvd (phi_pos hsf.1) (Nat.mul_pos (Nat.pow_pos (by omega)) hsf.1) hdvd
      rw [v2_pow_two_mul hsf.1, hv2_k] at h1
      omega
    have hv2_phi_eq : v2 (phi k) = listSum (ps_odd.map (fun q => v2 (q - 1))) := by
      rw [hphi, listProd_v2 hpos_pm1, List.map_map]
      have hsum_er : listSum ((primeFactors k).map (v2 ∘ fun x => x - 1)) =
                     v2 (2 - 1) + listSum ((eraseOne 2 (primeFactors k)).map (v2 ∘ fun x => x - 1)) := by
        generalize hl : primeFactors k = l at h2_mem ⊢
        clear hl hv2_phi_le hpos_pm1 hlen_odd hps_odd_iff ps_odd hdvd hphi hprod hv2_k h4_nd h2_pr h2k hodd hp₀_dvd hp₀_odd hp₀ hA hsf
        induction l with
        | nil => cases h2_mem
        | cons a as ih =>
          simp only [eraseOne, List.map_cons, listSum]
          by_cases ha : a = 2
          · subst ha; simp
          · have hbeq : (a == 2) = false := beq_false_of_ne ha
            rw [hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum]
            rcases List.mem_cons.mp h2_mem with rfl | hxm
            · exact absurd rfl ha
            · rw [ih hxm]; omega
      have hv2_1 : v2 (2 - 1) = 0 := v2_odd (by omega : 1 % 2 = 1)
      rw [hsum_er, hv2_1, Nat.zero_add]
      -- Show listSum over eraseOne 2 (primeFactors k) equals listSum over ps_odd
      have hsum_eq : ∀ (l₁ l₂ : List Nat) (g : Nat → Nat), l₁.Nodup → l₂.Nodup →
          (∀ x, x ∈ l₁ ↔ x ∈ l₂) → listSum (l₁.map g) = listSum (l₂.map g) := by
        intro l₁ l₂ g h1 h2 hiff
        induction l₁ generalizing l₂ with
        | nil =>
          cases l₂ with
          | nil => rfl
          | cons y ys => cases (hiff y).mpr (List.mem_cons_self ..)
        | cons x xs ih =>
          have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp h1
          have hx2 : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
          have hstep : listSum (l₂.map g) = g x + listSum ((eraseOne x l₂).map g) := by
            clear ih hiff h1 h2 hx_not hxs_nd
            induction l₂ with
            | nil => cases hx2
            | cons a as iha =>
              simp only [eraseOne, List.map_cons, listSum]
              by_cases ha : a = x
              · subst ha; simp
              · have hbeq : (a == x) = false := beq_false_of_ne ha
                rw [hbeq]
                simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum]
                rcases List.mem_cons.mp hx2 with rfl | hxm
                · exact absurd rfl ha
                · rw [iha hxm]; omega
          simp only [List.map_cons, listSum]
          rw [hstep]
          congr 1
          apply ih (eraseOne x l₂) hxs_nd (nodup_eraseOne h2)
          intro y
          constructor
          · intro hy
            exact mem_eraseOne_of_ne (fun h => hx_not (h ▸ hy)) ((hiff y).mp (List.mem_cons_of_mem _ hy))
          · intro hy
            have hy2 := mem_of_mem_eraseOne hy
            have hne : y ≠ x := fun h => not_mem_eraseOne_of_nodup h2 (h ▸ hy)
            rcases List.mem_cons.mp ((hiff y).mpr hy2) with rfl | hxm
            · exact absurd rfl hne
            · exact hxm
      exact hsum_eq _ _ (fun q => v2 (q - 1)) (nodup_eraseOne (nodup_primeFactors k)) (nodup_filter _ (nodup_primeFactors k))
        (fun q => (hps_odd_iff q).symm)
    rw [hv2_phi_eq] at hv2_phi_le
    -- Suppose for contradiction that v2 (p₀ - 1) ≥ 3
    apply Classical.byContradiction
    intro hnot_le
    have hv2_ge3 : v2 (p₀ - 1) ≥ 3 := by omega
    have hp₀_mem_odd : p₀ ∈ ps_odd := by
      simp only [ps_odd, List.mem_filter, bne_iff_ne, ne_eq]
      exact ⟨(mem_primeFactors hsf.1).mpr ⟨hp₀, hp₀_dvd⟩, by omega⟩
    have hall_ps_odd : ∀ q ∈ ps_odd, IsPrime q ∧ q % 2 = 1 := by
      intro q hq
      simp only [ps_odd, List.mem_filter, bne_iff_ne, ne_eq] at hq
      have hq_pr := ((mem_primeFactors hsf.1).mp hq.1).1
      refine ⟨hq_pr, ?_⟩
      by_cases hq2 : q % 2 = 0
      · exfalso
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero hq2
        rcases hq_pr.2 2 h2q with h1 | h2e
        · omega
        · exact hq.2 h2e.symm
      · omega
    have ⟨hv2_p0_eq3, hv2_others_eq1⟩ := forall_ne_eq_one_of_excess_two
      (nodup_filter _ (nodup_primeFactors k)) hp₀_mem_odd
      (fun q hq => odd_prime_v2_pos (hall_ps_odd q hq).1 (hall_ps_odd q hq).2)
      hv2_ge3 hv2_phi_le
    -- Define L = odd prime factors of k strictly less than p₀
    let L := ps_odd.filter (fun q => decide (q < p₀))
    have hL_inc : L.Pairwise (· < ·) :=
      pairwise_filter _ (pairwise_filter _ (pairwise_lt_primeFactors k))
    have hL_pr : ∀ q ∈ L, IsPrime q ∧ q % 2 = 1 ∧ v2 (q - 1) = 1 := by
      intro q hq
      simp only [L, List.mem_filter, decide_eq_true_eq] at hq
      have ⟨hqp, hqo⟩ := hall_ps_odd q hq.1
      exact ⟨hqp, hqo, hv2_others_eq1 q hq.1 (by omega)⟩
    -- Show oddPart(p₀ - 1) * Prod_{q ∈ L} oddPart(q - 1) ∣ Prod_{q ∈ L} q
    have hodd_dvd : oddPart (phi k) ∣ k := by
      have h1 := oddPart_dvd_of_dvd (phi_pos hsf.1) (Nat.mul_pos (Nat.pow_pos (by omega)) hsf.1) hdvd
      rw [oddPart_pow_two_mul hsf.1] at h1
      have ⟨hk_eq, _⟩ := two_pow_v2_mul_oddPart hsf.1
      exact Nat.dvd_trans h1 ⟨2 ^ v2 k, by rw [Nat.mul_comm]; exact hk_eq.symm⟩
    have hprod_sub_dvd : oddPart (p₀ - 1) * listProd (L.map (fun q => oddPart (q - 1))) ∣ oddPart (phi k) := by
      rw [hphi, listProd_oddPart hpos_pm1, List.map_map]
      -- p₀ :: L is a nodup sublist of primeFactors k
      have hp0_not_L : p₀ ∉ L := by
        intro hm; simp only [L, List.mem_filter, decide_eq_true_eq] at hm; omega
      have hsub_dvd : ∀ (a b : List Nat) (g : Nat → Nat), a.Nodup → (∀ x ∈ a, x ∈ b) →
          listProd (a.map g) ∣ listProd (b.map g) := by
        intro a
        induction a with
        | nil => intros; simp [listProd]
        | cons x xs ih =>
          intro b g hnd hsub
          have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
          have hxb : x ∈ b := hsub x (List.mem_cons_self ..)
          have hb_split : listProd (b.map g) = g x * listProd ((eraseOne x b).map g) := by
            clear ih hsub hnd hx_not hxs_nd
            induction b with
            | nil => cases hxb
            | cons z zs ihz =>
              simp only [eraseOne, List.map_cons, listProd]
              by_cases hz : z = x
              · subst hz; simp
              · have hbeq : (z == x) = false := beq_false_of_ne hz
                rw [hbeq]
                simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, listProd]
                rcases List.mem_cons.mp hxb with rfl | hxm
                · exact absurd rfl hz
                · rw [ihz hxm, Nat.mul_left_comm]
          simp only [List.map_cons, listProd]
          rw [hb_split]
          exact Nat.mul_dvd_mul_left (g x) (ih (eraseOne x b) g hxs_nd (fun y hy =>
            mem_eraseOne_of_ne (fun h => hx_not (h ▸ hy)) (hsub y (List.mem_cons_of_mem _ hy))))
      have hsub := hsub_dvd (p₀ :: L) (primeFactors k) (oddPart ∘ fun x => x - 1)
        (List.nodup_cons.mpr ⟨hp0_not_L, nodup_filter _ (nodup_filter _ (nodup_primeFactors k))⟩)
        (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hqL
          · exact (mem_primeFactors hsf.1).mpr ⟨hp₀, hp₀_dvd⟩
          · simp only [L, ps_odd, List.mem_filter] at hqL
            exact hqL.1.1)
      exact hsub
    have hprod_dvd_k : oddPart (p₀ - 1) * listProd (L.map (fun q => oddPart (q - 1))) ∣ k :=
      Nat.dvd_trans hprod_sub_dvd hodd_dvd
    -- Partition primeFactors k into L and rest_ge (= elements not in L, i.e., 2 or ≥ p₀)
    have hk_part : k = listProd L * listProd ((primeFactors k).filter (fun q => !(q != 2 && decide (q < p₀)))) := by
      have hL_eq : L = (primeFactors k).filter (fun q => q != 2 && decide (q < p₀)) := by
        simp only [L, ps_odd]
        clear hprod_dvd_k hprod_sub_dvd hodd_dvd hL_pr hL_inc hv2_others_eq1 hv2_p0_eq3 hall_ps_odd hp₀_mem_odd hv2_ge3 hnot_le hv2_phi_eq hv2_phi_le hpos_pm1 hlen_odd hps_odd_iff h2_mem hdvd hphi hprod hv2_k h4_nd h2_pr h2k hodd hp₀_dvd hp₀_odd hp₀ hA hsf
        generalize primeFactors k = l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons]
          cases h1 : (x != 2) <;> cases h2 : decide (x < p₀) <;> simp_all
      conv => lhs; rw [← hprod]
      rw [hL_eq]
      exact listProd_partition_eq (fun q => q != 2 && decide (q < p₀)) (primeFactors k)
    -- Every prime dividing oddPart(p₀ - 1) * Prod_{q ∈ L} oddPart(q - 1) is odd and < p₀,
    -- hence coprime to every factor in the complement of L!
    have hcop_comp : Nat.gcd (oddPart (p₀ - 1) * listProd (L.map (fun q => oddPart (q - 1))))
        (listProd ((primeFactors k).filter (fun q => !(q != 2 && decide (q < p₀))))) = 1 := by
      apply coprime_to_listProd
      intro q hq
      simp only [List.mem_filter] at hq
      have hq_pr := ((mem_primeFactors hsf.1).mp hq.1).1
      rw [Nat.gcd_comm]
      apply coprime_of_prime_not_dvd hq_pr
      intro hd
      rcases prime_dvd_mul hq_pr hd with hqp0 | hqL
      · have hpos_p0 : p₀ - 1 > 0 := by have := hp₀.1; omega
        have ⟨h1, hodd_u⟩ := two_pow_v2_mul_oddPart hpos_p0
        have hu_le : oddPart (p₀ - 1) ≤ p₀ - 1 := by
          have : 1 * oddPart (p₀ - 1) ≤ 2 ^ v2 (p₀ - 1) * oddPart (p₀ - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))
          omega
        have hq_le : q ≤ oddPart (p₀ - 1) := Nat.le_of_dvd (by omega) hqp0
        have hq_lt : q < p₀ := by omega
        have hq_ne2 : q ≠ 2 := by
          intro h2; subst h2
          have := Nat.mod_eq_zero_of_dvd hqp0; omega
        have htrue : (q != 2 && decide (q < p₀)) = true := by
          simp [hq_ne2, hq_lt]
        rw [htrue] at hq
        simp at hq
      · rcases prime_dvd_listProd hq_pr hqL with ⟨y, hy, hqy⟩
        rcases List.mem_map.mp hy with ⟨r, hrL, rfl⟩
        have hr_lt : r < p₀ := by
          simp only [L, List.mem_filter, decide_eq_true_eq] at hrL; exact hrL.2
        have hr_pr := (hL_pr r hrL).1
        have hpos_r : r - 1 > 0 := by have := hr_pr.1; omega
        have ⟨h1, hodd_r⟩ := two_pow_v2_mul_oddPart hpos_r
        have hr_le : oddPart (r - 1) ≤ r - 1 := by
          have : 1 * oddPart (r - 1) ≤ 2 ^ v2 (r - 1) * oddPart (r - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))
          omega
        have hq_le : q ≤ oddPart (r - 1) := Nat.le_of_dvd (by omega) hqy
        have hq_lt : q < p₀ := by omega
        have hq_ne2 : q ≠ 2 := by
          intro h2; subst h2
          have := Nat.mod_eq_zero_of_dvd hqy; omega
        have htrue : (q != 2 && decide (q < p₀)) = true := by
          simp [hq_ne2, hq_lt]
        rw [htrue] at hq
        simp at hq
    have hmain_dvd : oddPart (p₀ - 1) * listProd (L.map (fun q => oddPart (q - 1))) ∣ listProd L := by
      rw [hk_part] at hprod_dvd_k
      rw [Nat.mul_comm (listProd L)] at hprod_dvd_k
      exact dvd_mul_of_coprime hcop_comp hprod_dvd_k
    have hL_map_eq : L.map (fun q => oddPart (q - 1)) = L.map (fun q => (q - 1) / 2) := by
      have hgen : ∀ l : List Nat, (∀ q ∈ l, IsPrime q ∧ q % 2 = 1 ∧ v2 (q - 1) = 1) →
          l.map (fun q => oddPart (q - 1)) = l.map (fun q => (q - 1) / 2) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.map_cons]
          congr 1
          · rcases hl a (List.mem_cons_self ..) with ⟨hpr, _, hv⟩
            have ⟨h1, _⟩ := two_pow_v2_mul_oddPart (by have := hpr.1; omega : a - 1 > 0)
            rw [hv, Nat.pow_one] at h1; omega
          · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      exact hgen L hL_pr
    rw [hL_map_eq] at hmain_dvd
    have hL_chain : listProd (L.map (fun q => (q - 1) / 2)) ∣ listProd L :=
      Nat.dvd_trans (Nat.dvd_mul_left _ _) hmain_dvd
    -- Express p₀ = 8 * oddPart(p₀ - 1) + 1
    have hp0_form : p₀ = 8 * oddPart (p₀ - 1) + 1 := by
      have ⟨h1, _⟩ := two_pow_v2_mul_oddPart (by have := hp₀.1; omega : p₀ - 1 > 0)
      rw [hv2_p0_eq3] at h1
      have : p₀ ≥ 2 := hp₀.1
      omega
    rcases odd_chain_classification hL_inc hL_pr hL_chain with hL0 | hL1 | hL2
    · rw [hL0] at hmain_dvd
      simp only [List.map_nil, listProd, Nat.mul_one] at hmain_dvd
      have hu1 : oddPart (p₀ - 1) = 1 := Nat.dvd_one.mp hmain_dvd
      have hp0_9 : p₀ = 9 := by omega
      subst hp0_9
      rcases hp₀.2 3 ⟨3, rfl⟩ with h1 | h9 <;> omega
    · rw [hL1] at hmain_dvd
      simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one] at hmain_dvd
      have hu_dvd3 : oddPart (p₀ - 1) ∣ 3 := by simpa using hmain_dvd
      have h3_pr : IsPrime 3 := (hL_pr 3 (by rw [hL1]; simp)).1
      rcases h3_pr.2 _ hu_dvd3 with h1 | h3
      · have hp0_9 : p₀ = 9 := by omega
        subst hp0_9
        rcases hp₀.2 3 ⟨3, rfl⟩ with h1 | h9 <;> omega
      · have hp0_25 : p₀ = 25 := by omega
        subst hp0_25
        rcases hp₀.2 5 ⟨5, rfl⟩ with h1 | h25 <;> omega
    · rw [hL2] at hmain_dvd
      simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one] at hmain_dvd
      have hu_dvd7 : oddPart (p₀ - 1) ∣ 7 := by
        have h3u : 3 * oddPart (p₀ - 1) ∣ 3 * 7 := by
          simpa [Nat.mul_comm] using hmain_dvd
        rcases h3u with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have : 3 * 7 = 3 * (oddPart (p₀ - 1) * t) := by rw [ht, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have h7_pr : IsPrime 7 := (hL_pr 7 (by rw [hL2]; simp)).1
      rcases h7_pr.2 _ hu_dvd7 with h1 | h7
      · have hp0_9 : p₀ = 9 := by omega
        subst hp0_9
        rcases hp₀.2 3 ⟨3, rfl⟩ with h1 | h9 <;> omega
      · have hp0_57 : p₀ = 57 := by omega
        subst hp0_57
        rcases hp₀.2 3 ⟨19, rfl⟩ with h1 | h57 <;> omega

/-! ## 7. Main Conjecture Proofs & Witness -/

/-- Theorem 4: For every squarefree k ∈ A068991 and every prime p | k, (p - 1) | 2k. -/
theorem a068991_squarefree_prime_pred_dvd_2k {k p : Nat}
    (hsf : IsSquarefree k) (hA : InA068991 k) (hp : IsPrime p) (hpk : p ∣ k) :
    (p - 1) ∣ 2 * k := by
  by_cases hp2 : p = 2
  · subst hp2; exact Nat.one_dvd _
  · have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · exfalso
        rcases hp.2 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2
        · omega
        · exact hp2 h2.symm
      · omega
    have ⟨_, hphi, _⟩ := squarefree_factor_props hsf
    have hdvd : phi k ∣ 2 ^ (primeFactors k).length * k := (inA068991_squarefree_iff hsf).mp hA
    have hp_mem : p ∈ primeFactors k := (mem_primeFactors hsf.1).mpr ⟨hp, hpk⟩
    have hpm1_dvd_phi : (p - 1) ∣ phi k := by
      rw [hphi]
      exact mem_dvd_listProd (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)
    have hpm1_pos : p - 1 > 0 := by have := hp.1; omega
    have ⟨hpm1_eq, hpm1_odd⟩ := two_pow_v2_mul_oddPart hpm1_pos
    have hodd_dvd_2k : oddPart (p - 1) ∣ 2 * k := by
      have h1 : oddPart (p - 1) ∣ oddPart (2 ^ (primeFactors k).length * k) :=
        oddPart_dvd_of_dvd hpm1_pos (Nat.mul_pos (Nat.pow_pos (by omega)) hsf.1)
          (Nat.dvd_trans hpm1_dvd_phi hdvd)
      rw [oddPart_pow_two_mul hsf.1] at h1
      have ⟨hk_eq, _⟩ := two_pow_v2_mul_oddPart hsf.1
      have hodd_k : oddPart k ∣ k := ⟨2 ^ v2 k, by rw [Nat.mul_comm]; exact hk_eq.symm⟩
      exact Nat.dvd_trans h1 (Nat.dvd_trans hodd_k (Nat.dvd_mul_left k 2))
    have hv2_le_2k : v2 (p - 1) ≤ v2 (2 * k) := by
      rw [v2_two_mul hsf.1]
      by_cases hk_odd : k % 2 = 1
      · rcases a068991_squarefree_odd_classification hsf hA hk_odd with rfl | rfl | rfl
        · have := Nat.le_of_dvd (by omega) hpk; have := hp.1; omega
        · have hle := Nat.le_of_dvd (by omega) hpk; have := hp.1
          have : p = 3 := by omega
          subst this; rw [v2_odd hk_odd]; change v2 2 ≤ 1 + 0; rw [v2_two]; omega
        · have hp2 := hp.1
          have h37 : p = 3 ∨ p = 7 := by
            rcases prime_dvd_mul hp (show p ∣ 3 * 7 from hpk) with h3 | h7
            · left; have := Nat.le_of_dvd (by omega) h3; omega
            · right; have h7pr : IsPrime 7 := (isPrimeBool_iff 7).mp (by decide); rcases h7pr.2 p h7 with h1 | h7e; omega; exact h7e
          rw [v2_odd hk_odd]
          rcases h37 with rfl | rfl
          · change v2 2 ≤ 1 + 0; rw [v2_two]; omega
          · change v2 6 ≤ 1 + 0; rw [v2_six]; omega
      · have hv2_k_ge1 : v2 k ≥ 1 := by
          have hk_ev : k = 2 * (k / 2) := by omega
          have hhalf : k / 2 > 0 := by have := hsf.1; omega
          rw [hk_ev, v2_two_mul hhalf]; omega
        have hv2_p := a068991_squarefree_v2_le_two hsf hA hp hp_odd hpk
        omega
    have hpow_dvd_2k : 2 ^ v2 (p - 1) ∣ 2 * k := by
      have ⟨h2k_eq, _⟩ := two_pow_v2_mul_oddPart (by have := hsf.1; omega : 2 * k > 0)
      have hpow_le : 2 ^ v2 (p - 1) ∣ 2 ^ v2 (2 * k) := by
        refine ⟨2 ^ (v2 (2 * k) - v2 (p - 1)), ?_⟩
        rw [← Nat.pow_add, Nat.add_sub_of_le hv2_le_2k]
      exact Nat.dvd_trans hpow_le ⟨oddPart (2 * k), h2k_eq.symm⟩
    rw [← hpm1_eq]
    exact mul_dvd_of_coprime (gcd_two_pow_odd (v2 (p - 1)) hpm1_odd) hpow_dvd_2k hodd_dvd_2k

/-- Theorem 5 (OEIS A068991 Conjecture, Benoit Cloitre 2003):
    If k is squarefree and Sum_{d | k} sigma(d)/phi(d) is an integer,
    then k divides the von Staudt-Clausen denominator of B_{2k} (OEIS A002445(k)). -/
theorem a068991_squarefree_dvd_bernoulliDenom {k : Nat}
    (hsf : IsSquarefree k) (hA : InA068991 k) :
    k ∣ bernoulliDenom k := by
  unfold bernoulliDenom
  rw [foldl_mul_eq, Nat.one_mul]
  have ⟨hprod, _, _⟩ := squarefree_factor_props hsf
  let B := (List.range (2 * k + 2)).filter (fun p => isPrimeBool p && ((2 * k) % (p - 1) == 0))
  change k ∣ listProd B
  rw [← hprod]
  have hsub : ∀ p ∈ primeFactors k, p ∈ B := by
    intro p hp
    rcases (mem_primeFactors hsf.1).mp hp with ⟨hpr, hpk⟩
    have hle : p ≤ k := Nat.le_of_dvd hsf.1 hpk
    have hpred := a068991_squarefree_prime_pred_dvd_2k hsf hA hpr hpk
    simp only [B, List.mem_filter, List.mem_range, Bool.and_eq_true, isPrimeBool_iff, beq_iff_eq]
    exact ⟨by omega, hpr, Nat.mod_eq_zero_of_dvd hpred⟩
  have hsub_dvd : ∀ (a b : List Nat), a.Nodup → (∀ x ∈ a, x ∈ b) → listProd a ∣ listProd b := by
    intro a
    induction a with
    | nil => intros; simp [listProd]
    | cons x xs ih =>
      intro b hnd hs
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hxb : x ∈ b := hs x (List.mem_cons_self ..)
      simp only [listProd]
      rw [listProd_eraseOne hxb]
      exact Nat.mul_dvd_mul_left x (ih (eraseOne x b) hxs_nd (fun y hy =>
        mem_eraseOne_of_ne (fun h => hx_not (h ▸ hy)) (hs y (List.mem_cons_of_mem _ hy))))
  exact hsub_dvd (primeFactors k) B (nodup_primeFactors k) hsub

/-- Theorem 6: Kernel-verified witness of Cloitre's published example k = 2310 = 2 * 3 * 5 * 7 * 11. -/
theorem witness_2310 :
    IsSquarefree 2310 ∧ InA068991 2310 ∧ 2310 ∣ bernoulliDenom 2310 := by
  have hp2 : IsPrime 2 := (isPrimeBool_iff 2).mp (by decide)
  have hp3 : IsPrime 3 := (isPrimeBool_iff 3).mp (by decide)
  have hp5 : IsPrime 5 := (isPrimeBool_iff 5).mp (by decide)
  have hp7 : IsPrime 7 := (isPrimeBool_iff 7).mp (by decide)
  have hp11 : IsPrime 11 := (isPrimeBool_iff 11).mp (by decide)
  have hsf : IsSquarefree 2310 := by
    refine ⟨by omega, fun p hp hpp => ?_⟩
    have h2310 : 2310 = 2 * (3 * (5 * (7 * 11))) := rfl
    have hpd : p ∣ 2310 := Nat.dvd_trans (Nat.dvd_mul_right p p) hpp
    rw [h2310] at hpd
    have hp_mem : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      rcases prime_dvd_mul hp hpd with h | h
      · left; rcases hp2.2 p h with h1 | heq; have := hp.1; omega; exact heq
      · rcases prime_dvd_mul hp h with h | h
        · right; left; rcases hp3.2 p h with h1 | heq; have := hp.1; omega; exact heq
        · rcases prime_dvd_mul hp h with h | h
          · right; right; left; rcases hp5.2 p h with h1 | heq; have := hp.1; omega; exact heq
          · rcases prime_dvd_mul hp h with h | h
            · right; right; right; left; rcases hp7.2 p h with h1 | heq; have := hp.1; omega; exact heq
            · right; right; right; right; rcases hp11.2 p h with h1 | heq; have := hp.1; omega; exact heq
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl <;> (have := Nat.mod_eq_zero_of_dvd hpp; omega)
  have hiff : ∀ p, p ∈ primeFactors 2310 ↔ p ∈ [2, 3, 5, 7, 11] := by
    intro p
    rw [mem_primeFactors (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hp, hpd⟩
      have h2310 : 2310 = 2 * (3 * (5 * (7 * 11))) := rfl
      rw [h2310] at hpd
      rcases prime_dvd_mul hp hpd with h | h
      · left; rcases hp2.2 p h with h1 | heq; have := hp.1; omega; exact heq
      · rcases prime_dvd_mul hp h with h | h
        · right; left; rcases hp3.2 p h with h1 | heq; have := hp.1; omega; exact heq
        · rcases prime_dvd_mul hp h with h | h
          · right; right; left; rcases hp5.2 p h with h1 | heq; have := hp.1; omega; exact heq
          · rcases prime_dvd_mul hp h with h | h
            · right; right; right; left; rcases hp7.2 p h with h1 | heq; have := hp.1; omega; exact heq
            · right; right; right; right; rcases hp11.2 p h with h1 | heq; have := hp.1; omega; exact heq
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨hp2, ⟨1155, rfl⟩⟩
      · exact ⟨hp3, ⟨770, rfl⟩⟩
      · exact ⟨hp5, ⟨462, rfl⟩⟩
      · exact ⟨hp7, ⟨330, rfl⟩⟩
      · exact ⟨hp11, ⟨210, rfl⟩⟩
  have hnd5 : ([2, 3, 5, 7, 11] : List Nat).Nodup := by decide
  have hpf_len : (primeFactors 2310).length = 5 := by
    rw [length_eq_of_nodup_mem_iff (nodup_primeFactors 2310) hnd5 hiff]
    rfl
  have hphi_val : phi 2310 = 480 := by
    have ⟨_, hphi_eq, _⟩ := squarefree_factor_props hsf
    rw [hphi_eq]
    have hmap_nd1 : ((primeFactors 2310).map (· - 1)).Nodup := by
      have : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x ≥ 1) → (l.map (· - 1)).Nodup := by
        intro l hnd' hpos
        induction l with
        | nil => simp
        | cons a as iha =>
          have ⟨ha, has⟩ := List.nodup_cons.mp hnd'
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, iha has (fun x hx => hpos x (List.mem_cons_of_mem _ hx))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨b, hb, hbe⟩
          have ha1 := hpos a (List.mem_cons_self ..)
          have hb1 := hpos b (List.mem_cons_of_mem _ hb)
          have : b = a := by omega
          subst this; exact ha hb
      exact this _ (nodup_primeFactors 2310) (fun q hq => by
        have := ((mem_primeFactors (by omega)).mp hq).1.1; omega)
    have hmap_nd2 : (([2, 3, 5, 7, 11] : List Nat).map (· - 1)).Nodup := by decide
    have hmap_iff : ∀ y, y ∈ (primeFactors 2310).map (· - 1) ↔ y ∈ ([2, 3, 5, 7, 11] : List Nat).map (· - 1) := by
      intro y
      simp only [List.mem_map]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, (hiff q).mp hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, (hiff q).mpr hq, rfl⟩
    rw [listProd_eq_of_nodup_mem_iff hmap_nd1 hmap_nd2 hmap_iff]
    rfl
  have hphi_dvd : phi 2310 ∣ 2 ^ (primeFactors 2310).length * 2310 := by
    rw [hphi_val, hpf_len]
    exact ⟨154, rfl⟩
  have hA : InA068991 2310 := (inA068991_squarefree_iff hsf).mpr hphi_dvd
  exact ⟨hsf, hA, a068991_squarefree_dvd_bernoulliDenom hsf hA⟩

end OEIS_A068991

#print axioms OEIS_A068991.inA068991_squarefree_iff
#print axioms OEIS_A068991.a068991_squarefree_odd_classification
#print axioms OEIS_A068991.a068991_squarefree_v2_le_two
#print axioms OEIS_A068991.a068991_squarefree_prime_pred_dvd_2k
#print axioms OEIS_A068991.a068991_squarefree_dvd_bernoulliDenom
#print axioms OEIS_A068991.witness_2310
