/-
Erdős Problem #635 (t = 2): Exact Lower Bound, Power-of-Two Upper Bound,
Exact Independent-Set Hall Reduction, Single-Odd Clique-Cover Theorem,
and Universal Algebraic Clique & Boundary-Disjointness Lemmas

Author: Shlok Bendkule (GitHub: l4rp7, ORCID: 0009-0004-8376-4387)
Date: December 2026
Toolchain: Lean 4 v4.33.1 (Pure Lean 4 Core — zero external dependencies)

Problem statement (Erdős #635, t = 2):
Let A ⊆ {1, ..., N} be a finite set (represented as a duplicate-free list
A : List Nat) such that for all a, b ∈ A with a < b and b - a ≥ 2,
we have ¬((b - a) ∣ b). Equivalently, A is an independent set in the graph
G₂(N) on {1, ..., N} where {a, b} (a < b) is an edge iff b - a ≥ 2 and
(b - a) ∣ b.

The conjectured exact maximum size (open uniformly; previously certified for
N ≤ 256, extended by our HiGHS MILP audit to N ≤ 1000) is:
  M₂(N) = ⌈N / 2⌉ + ⌈⌊log₂ N⌋ / 2⌉ = (N + 1) / 2 + (Nat.log2 N + 1) / 2.

Kernel-verified theorems in this file (zero sorry, standard axioms only):
1. `erdos635_lower_bound`: For all N ≥ 1, the explicit construction
   `lowerConst N = {x ∈ {1..N} | x odd} ∪ {2^(2j+1) ≤ N}` is G₂-valid and
   has exact cardinality `(N + 1) / 2 + (Nat.log2 N + 1) / 2`.
2. `erdos635_pow2_bound`: For all N ≥ 1 and every G₂-valid A ⊆ {1..N},
   `|A ∩ P(N)| ≤ 1 + (Nat.log2 N + 1) / 2`, where `P(N) = {2^j ≤ N}`.
3. `erdos635_hall_reduction` & `erdos635_of_hall_condition`:
   For all N ≥ 1 and every G₂-valid A ⊆ {1..N}, letting R(N) = {1..N} \ P(N),
   R_odd(N) = {x ∈ R(N) | x odd}, R_even(N) = {x ∈ R(N) | x even},
     `|A| + |N_odd(A ∩ R_even(N))| ≤ (N + 1) / 2 + (Nat.log2 N + 1) / 2 + |A ∩ R_even(N)|`.
   Hence M₂(N) equals the conjectured formula iff every G₂-independent set
   E ⊆ R_even(N) satisfies `|E| ≤ |N_odd(E)|`.
4. `erdos635_single_odd_clique_cover`: If φ : Nat → Nat maps R(N) into R_odd(N)
   with every fiber a G₂-clique, then `|A| ≤ (N + 1) / 2 + (Nat.log2 N + 1) / 2`.
5. Universal algebraic clique families (`clique_pair_2m`, `clique_triple_3m_4m_6m`,
   `clique_quad_6k_8k_9k_12k`) and the `a ≥ 3` boundary-disjointness theorem
   (`boundary_disjoint_a_ge_3`).
-/

namespace Erdos635

/-- The Erdős #635 (t = 2) conflict relation on `Nat`:
`a` and `b` conflict iff their positive difference `d ≥ 2` divides the larger. -/
def Conflict (a b : Nat) : Prop :=
  (a < b ∧ 2 ≤ b - a ∧ (b - a) ∣ b) ∨ (b < a ∧ 2 ≤ a - b ∧ (a - b) ∣ a)

def conflictBool (a b : Nat) : Bool :=
  (a < b && 2 ≤ b - a && b % (b - a) == 0) ||
  (b < a && 2 ≤ a - b && a % (a - b) == 0)

theorem conflictBool_eq_true_iff (a b : Nat) :
    conflictBool a b = true ↔ Conflict a b := by
  unfold conflictBool Conflict
  simp [Nat.dvd_iff_mod_eq_zero, and_assoc]

theorem conflict_symm {a b : Nat} (h : Conflict a b) : Conflict b a := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem conflict_irrefl (a : Nat) : ¬ Conflict a a := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

/-- A duplicate-free list `A` is valid for Erdős #635 (t = 2) on `{1, ..., N}`. -/
def IsValid (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) ∧ (∀ a ∈ A, ∀ b ∈ A, ¬ Conflict a b)

/-- Boolean test for whether `x` is a power of 2 (`x = 2^j`). -/
def isPow2 (x : Nat) : Bool :=
  x != 0 && (2 ^ Nat.log2 x == x)

/-- Interval `{1, ..., N}` as a duplicate-free list. -/
def Icc1 (N : Nat) : List Nat :=
  (List.range N).map (· + 1)

theorem mem_Icc1 {N x : Nat} : x ∈ Icc1 N ↔ 1 ≤ x ∧ x ≤ N := by
  unfold Icc1
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem nodup_map_injOn {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hba : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    exact hnd.1 (hba ▸ hb)

theorem nodup_Icc1 (N : Nat) : (Icc1 N).Nodup := by
  unfold Icc1
  exact nodup_map_injOn List.nodup_range (fun _ _ _ _ h => by omega)

/-- Odd integers in `{1, ..., N}`. -/
def oddsUpto (N : Nat) : List Nat :=
  (Icc1 N).filter (fun x => x % 2 == 1)

/-- Odd integers in `R(N) = {1, ..., N} \ P(N)` (i.e., odd integers in `{3, ..., N}`). -/
def oddR (N : Nat) : List Nat :=
  (Icc1 N).filter (fun x => !isPow2 x && (x % 2 == 1))

/-- Even integers in `R(N) = {1, ..., N} \ P(N)`. -/
def evenR (N : Nat) : List Nat :=
  (Icc1 N).filter (fun x => !isPow2 x && (x % 2 == 0))

/-- The conjectured extremal construction:
all odd integers in `{1, ..., N}` together with all odd powers of two `2^(2j+1) ≤ N`. -/
def lowerConst (N : Nat) : List Nat :=
  oddsUpto N ++ (List.range ((Nat.log2 N + 1) / 2)).map (fun j => 2 ^ (2 * j + 1))

/-! ### Section 1: Elementary `Nat.log2`, power-of-2, and divisibility lemmas -/

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow2_mono {i j : Nat} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem pow2_strict_mono {i j : Nat} (h : i < j) : 2 ^ i < 2 ^ j :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) h

theorem pow2_inj {i j : Nat} (h : 2 ^ i = 2 ^ j) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (Nat.ne_of_lt (pow2_strict_mono hij))
  · rfl
  · exact absurd h.symm (Nat.ne_of_lt (pow2_strict_mono hij))

theorem log2_pow2 (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have hle : k ≤ Nat.log2 (2 ^ k) :=
    (Nat.le_log2 (Nat.ne_of_gt (pow2_pos k))).mpr (Nat.le_refl _)
  have hlt : Nat.log2 (2 ^ k) < k + 1 :=
    (Nat.log2_lt (Nat.ne_of_gt (pow2_pos k))).mpr (pow2_strict_mono (Nat.lt_succ_self k))
  omega

theorem log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    exact (Nat.le_log2 hb).mpr (Nat.le_trans h1 hab)

theorem isPow2_iff (x : Nat) : isPow2 x = true ↔ ∃ j : Nat, x = 2 ^ j := by
  unfold isPow2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, h⟩; exact ⟨Nat.log2 x, h.symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Nat.ne_of_gt (pow2_pos j), by rw [log2_pow2]⟩

theorem two_dvd_pow2 {k : Nat} (hk : 1 ≤ k) : 2 ∣ 2 ^ k := by
  cases k with
  | zero => omega
  | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ k)

/-- No odd number `d ≥ 3` can divide `2^k`. -/
theorem odd_not_dvd_pow2 {d k : Nat} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) : ¬ (d ∣ 2 ^ k) := by
  induction k with
  | zero =>
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  | succ k ih =>
    rintro ⟨q, hq⟩
    rw [Nat.pow_succ] at hq
    have hq_even : q % 2 = 0 := by
      have : (d * q) % 2 = 0 := by omega
      rw [Nat.mul_mod, hodd, Nat.one_mul] at this
      omega
    have hdvd_k : d ∣ 2 ^ k := ⟨q / 2, by
      have hq2 : q = 2 * (q / 2) := by omega
      rw [hq2, Nat.mul_left_comm, Nat.mul_comm (2 ^ k) 2] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq⟩
    exact ih hdvd_k

theorem no_conflict_odd_odd {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    ¬ Conflict a b := by
  have aux : ∀ x y : Nat, x % 2 = 1 → y % 2 = 1 → x < y → ¬ (y - x ∣ y) := by
    intro x y hx hy hxy hdvd
    have h2 : 2 ∣ y - x := by omega
    have h2y : 2 ∣ y := Nat.dvd_trans h2 hdvd
    omega
  rintro (⟨hlt, _, hdvd⟩ | ⟨hlt, _, hdvd⟩)
  · exact aux a b ha hb hlt hdvd
  · exact aux b a hb ha hlt hdvd

theorem no_conflict_odd_pow2 {a k : Nat} (ha : a % 2 = 1) :
    ¬ Conflict a (2 ^ k) := by
  rintro (⟨hlt, hge, hdvd⟩ | ⟨hlt, hge, hdvd⟩)
  · have hk : 1 ≤ k := by
      cases k with
      | zero => simp at hlt; omega
      | succ k => omega
    have h2 : 2 ∣ 2 ^ k := two_dvd_pow2 hk
    have hd_odd : (2 ^ k - a) % 2 = 1 := by omega
    exact odd_not_dvd_pow2 (by omega) hd_odd hdvd
  · -- 2^k < a, d = a - 2^k ≥ 2, d ∣ a => d ∣ 2^k
    rcases hdvd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ q => omega
    have hd_dvd_pow : a - 2 ^ k ∣ 2 ^ k := ⟨q - 1, by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hq]
      exact (Nat.sub_sub_self (Nat.le_of_lt hlt)).symm⟩
    cases k with
    | zero =>
      simp only [Nat.pow_zero] at hd_dvd_pow
      have := Nat.le_of_dvd (by decide : 0 < 1) hd_dvd_pow
      omega
    | succ k =>
      have h2 : 2 ∣ 2 ^ (k + 1) := two_dvd_pow2 (by omega)
      have hd_odd : (a - 2 ^ (k + 1)) % 2 = 1 := by omega
      exact odd_not_dvd_pow2 (by omega) hd_odd hd_dvd_pow

theorem no_conflict_pow2_gap {i j : Nat} (hgap : i + 2 ≤ j) :
    ¬ Conflict (2 ^ i) (2 ^ j) := by
  have hlt : 2 ^ i < 2 ^ j := pow2_strict_mono (by omega)
  rintro (⟨_, _, hdvd⟩ | ⟨hgt, _, _⟩)
  · have hij : i + (j - i) = j := by omega
    have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
      rw [← Nat.pow_add, hij]
    have hfactor : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow]
    rw [hfactor, hpow] at hdvd
    have hdvd' : 2 ^ (j - i) - 1 ∣ 2 ^ (j - i) :=
      (Nat.mul_dvd_mul_iff_left (pow2_pos i)).mp hdvd
    have h4 : 4 ≤ 2 ^ (j - i) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (j - i) := pow2_mono (by omega)
    have h2 : 2 ∣ 2 ^ (j - i) := two_dvd_pow2 (by omega)
    exact odd_not_dvd_pow2 (by omega) (by omega) hdvd'
  · omega

/-! ### Section 2: `erdos635_lower_bound` -/

theorem length_oddsUpto (N : Nat) : (oddsUpto N).length = (N + 1) / 2 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold oddsUpto Icc1 at *
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
    by_cases h : (n + 1) % 2 == 1
    · simp only [h, ↓reduceIte, List.length_cons, List.length_nil]; simp at h; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_nil]; simp at h; omega

theorem erdos635_lower_bound (N : Nat) (hN : 1 ≤ N) :
    IsValid N (lowerConst N) ∧
    (lowerConst N).length = (N + 1) / 2 + (Nat.log2 N + 1) / 2 := by
  have hN0 : N ≠ 0 := by omega
  have hmem_pow : ∀ j < (Nat.log2 N + 1) / 2, 2 ^ (2 * j + 1) ≤ N := by
    intro j hj
    calc 2 ^ (2 * j + 1) ≤ 2 ^ Nat.log2 N := pow2_mono (by omega)
      _ ≤ N := Nat.log2_self_le hN0
  have hnodup_odds : (oddsUpto N).Nodup := (nodup_Icc1 N).filter _
  have hnodup_pows : ((List.range ((Nat.log2 N + 1) / 2)).map (fun j => 2 ^ (2 * j + 1))).Nodup :=
    nodup_map_injOn List.nodup_range (fun i _ j _ h => by have := pow2_inj h; omega)
  have hdisj : ∀ x ∈ oddsUpto N,
      x ∉ (List.range ((Nat.log2 N + 1) / 2)).map (fun j => 2 ^ (2 * j + 1)) := by
    intro x hx1 hx2
    simp only [oddsUpto, List.mem_filter, beq_iff_eq] at hx1
    simp only [List.mem_map, List.mem_range] at hx2
    rcases hx2 with ⟨j, _, rfl⟩
    have h2 : 2 ∣ 2 ^ (2 * j + 1) := two_dvd_pow2 (by omega)
    omega
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨hnodup_odds, hnodup_pows, fun a ha b hb hab => by
        subst hab; exact hdisj a ha hb⟩
    · intro x hx
      simp only [lowerConst, List.mem_append, oddsUpto, List.mem_filter, mem_Icc1,
        List.mem_map, List.mem_range, beq_iff_eq] at hx
      rcases hx with ⟨⟨h1, h2⟩, _⟩ | ⟨j, hj, rfl⟩
      · exact ⟨h1, h2⟩
      · exact ⟨pow2_pos _, hmem_pow j hj⟩
    · intro a ha b hb
      simp only [lowerConst, List.mem_append, oddsUpto, List.mem_filter, mem_Icc1,
        List.mem_map, List.mem_range, beq_iff_eq] at ha hb
      rcases ha with ⟨_, ha_odd⟩ | ⟨i, _, rfl⟩
      · rcases hb with ⟨_, hb_odd⟩ | ⟨j, _, rfl⟩
        · exact no_conflict_odd_odd ha_odd hb_odd
        · exact no_conflict_odd_pow2 ha_odd
      · rcases hb with ⟨_, hb_odd⟩ | ⟨j, _, rfl⟩
        · exact fun h => no_conflict_odd_pow2 hb_odd (conflict_symm h)
        · rcases Nat.lt_trichotomy i j with hij | rfl | hij
          · exact no_conflict_pow2_gap (i := 2 * i + 1) (j := 2 * j + 1) (by omega)
          · exact conflict_irrefl _
          · exact fun h =>
              no_conflict_pow2_gap (i := 2 * j + 1) (j := 2 * i + 1) (by omega) (conflict_symm h)
  · unfold lowerConst
    rw [List.length_append, length_oddsUpto, List.length_map, List.length_range]

/-! ### Section 3: Pigeonhole lemma for `Nodup` lists & `erdos635_pow2_bound` -/

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hanot : a ∉ t := (List.nodup_cons.mp hnd).1
    have hsub_t : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hanot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset hnd_t hsub_t
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem length_le_of_injOn_map {α β : Type} [DecidableEq β] {f : α → β}
    {l₁ : List α} {l₂ : List β} (hnd : l₁.Nodup)
    (himg : ∀ x ∈ l₁, f x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y) :
    l₁.length ≤ l₂.length := by
  have h1 : (l₁.map f).length ≤ l₂.length :=
    nodup_length_le_of_subset (nodup_map_injOn hnd hinj) (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact himg x hx)
  simpa [List.length_map] using h1

theorem conflict_pow2_consecutive (k : Nat) (hk : 1 ≤ k) :
    Conflict (2 ^ k) (2 ^ (k + 1)) := by
  left
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [Nat.pow_succ]; omega
  refine ⟨pow2_strict_mono (by omega), ?_, ?_⟩
  · rw [hsub]
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := pow2_mono hk
  · rw [hsub, Nat.pow_succ]; exact Nat.dvd_mul_right _ _

theorem erdos635_pow2_bound (N : Nat) (_hN : 1 ≤ N) (A : List Nat) (hA : IsValid N A) :
    (A.filter isPow2).length ≤ 1 + (Nat.log2 N + 1) / 2 := by
  let f : Nat → Nat := fun x => if x == 1 then 0 else (Nat.log2 x + 1) / 2
  have hle := length_le_of_injOn_map (f := f) (l₁ := A.filter isPow2)
    (l₂ := List.range (1 + (Nat.log2 N + 1) / 2)) (hA.1.filter _)
    (by
      intro x hx
      simp only [List.mem_filter] at hx
      have hxN : x ≤ N := (hA.2.1 x hx.1).2
      simp only [List.mem_range, f]
      by_cases hx1 : x == 1
      · simp [hx1]; omega
      · simp only [hx1, Bool.false_eq_true, ↓reduceIte]
        have hlog : Nat.log2 x ≤ Nat.log2 N := log2_mono hxN
        omega)
    (by
      intro a ha b hb hab
      simp only [List.mem_filter] at ha hb
      obtain ⟨i, rfl⟩ := (isPow2_iff a).mp ha.2
      obtain ⟨j, rfl⟩ := (isPow2_iff b).mp hb.2
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0; rfl
        · have h2j : 2 ^ j ≠ 1 := by
            have : 2 ≤ 2 ^ j := calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ j := pow2_mono (by omega)
            omega
          simp only [f, Nat.pow_zero, beq_self_eq_true, ↓reduceIte,
            beq_eq_false_iff_ne.mpr h2j, Bool.false_eq_true, log2_pow2] at hab
          omega
      · by_cases hj0 : j = 0
        · subst hj0
          have h2i : 2 ^ i ≠ 1 := by
            have : 2 ≤ 2 ^ i := calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ i := pow2_mono (by omega)
            omega
          simp only [f, Nat.pow_zero, beq_self_eq_true, ↓reduceIte,
            beq_eq_false_iff_ne.mpr h2i, Bool.false_eq_true, log2_pow2] at hab
          omega
        · have h2i : 2 ^ i ≠ 1 := by
            have : 2 ≤ 2 ^ i := calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ i := pow2_mono (by omega)
            omega
          have h2j : 2 ^ j ≠ 1 := by
            have : 2 ≤ 2 ^ j := calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ j := pow2_mono (by omega)
            omega
          simp only [f, beq_eq_false_iff_ne.mpr h2i, beq_eq_false_iff_ne.mpr h2j,
            Bool.false_eq_true, ↓reduceIte, log2_pow2] at hab
          rcases Nat.lt_trichotomy i j with hij | rfl | hij
          · have hji : j = i + 1 := by omega
            subst hji
            exact absurd (conflict_pow2_consecutive i (by omega)) (hA.2.2 _ ha.1 _ hb.1)
          · rfl
          · have hij' : i = j + 1 := by omega
            subst hij'
            exact absurd (conflict_symm (conflict_pow2_consecutive j (by omega)))
              (hA.2.2 _ ha.1 _ hb.1))
  simpa [List.length_range] using hle

/-! ### Section 4: Exact Hall-Type Reduction & Single-Odd Clique-Cover Theorem -/

theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

theorem length_oddR (N : Nat) (hN : 1 ≤ N) :
    (oddR N).length = (N + 1) / 2 - 1 := by
  have hfilt : oddR N = (oddsUpto N).filter (fun x => x != 1) := by
    unfold oddR oddsUpto
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hodd : x % 2 = 1
    · by_cases hx1 : x = 1
      · subst hx1; decide
      · have hnp : isPow2 x = false := by
          cases hp : isPow2 x
          · rfl
          · obtain ⟨j, rfl⟩ := (isPow2_iff x).mp hp
            cases j with
            | zero => exact absurd rfl hx1
            | succ j =>
              have h2 : 2 ∣ 2 ^ (j + 1) := two_dvd_pow2 (by omega)
              omega
        simp [hodd, hnp, hx1]
    · simp [beq_eq_false_iff_ne.mpr hodd]
  have h1mem : 1 ∈ oddsUpto N := by
    simp only [oddsUpto, List.mem_filter, mem_Icc1, beq_iff_eq]
    exact ⟨⟨Nat.le_refl 1, hN⟩, by decide⟩
  have hsplit := length_filter_add_not (fun x => x == 1) (oddsUpto N)
  have heq1 : ((oddsUpto N).filter (fun x => x == 1)).length = 1 := by
    have hnd : ((oddsUpto N).filter (fun x => x == 1)).Nodup :=
      ((nodup_Icc1 N).filter (fun x => x % 2 == 1)).filter (fun x => x == 1)
    have hle1 : ((oddsUpto N).filter (fun x => x == 1)).length ≤ 1 := by
      have := nodup_length_le_of_subset (l₂ := [1]) hnd (by
        intro x hx
        simp only [List.mem_filter, beq_iff_eq] at hx
        simp [hx.2])
      simpa using this
    have hge1 : 1 ≤ ((oddsUpto N).filter (fun x => x == 1)).length := by
      apply List.length_pos_of_mem (a := 1)
      simp [h1mem]
    omega
  have hnot_eq : (oddsUpto N).filter (fun x => !(x == 1)) = oddR N := by
    rw [hfilt]; apply List.filter_congr; intro x _; rfl
  rw [hnot_eq, heq1, length_oddsUpto] at hsplit
  omega

/-- Odd neighborhood in `R(N)` of a list `E` of even non-powers of 2. -/
def oddNeighbors (N : Nat) (E : List Nat) : List Nat :=
  (oddR N).filter (fun y => E.any (fun x => conflictBool x y))

/-- **Exact Hall-Type Reduction Theorem for Erdős #635 (t = 2)**:
For every `N ≥ 1` and every `G₂`-valid `A ⊆ {1, ..., N}`,
  `|A| + |N_odd(A ∩ R_even(N))| ≤ (N + 1) / 2 + (Nat.log2 N + 1) / 2 + |A ∩ R_even(N)|`. -/
theorem erdos635_hall_reduction (N : Nat) (hN : 1 ≤ N) (A : List Nat) (hA : IsValid N A) :
    let Aeven := A.filter (fun x => !isPow2 x && (x % 2 == 0))
    A.length + (oddNeighbors N Aeven).length ≤
      (N + 1) / 2 + (Nat.log2 N + 1) / 2 + Aeven.length := by
  intro Aeven
  let AnonPow := A.filter (fun x => !isPow2 x)
  let Aodd := A.filter (fun x => !isPow2 x && (x % 2 == 1))
  have hpart1 : (A.filter isPow2).length + AnonPow.length = A.length :=
    length_filter_add_not isPow2 A
  have hpart2 : Aodd.length + Aeven.length = AnonPow.length := by
    have h1 : Aodd = AnonPow.filter (fun x => x % 2 == 1) := by
      simp only [Aodd, AnonPow, List.filter_filter]
      apply List.filter_congr; intro x _; simp [Bool.and_comm]
    have h2 : Aeven = AnonPow.filter (fun x => !(x % 2 == 1)) := by
      simp only [Aeven, AnonPow, List.filter_filter]
      apply List.filter_congr; intro x _
      by_cases hm : x % 2 = 0
      · simp [hm]
      · have hm1 : x % 2 = 1 := by omega
        simp [hm1]
    rw [h1, h2]
    exact length_filter_add_not (fun x => x % 2 == 1) AnonPow
  have hnd_union : (Aodd ++ oddNeighbors N Aeven).Nodup := by
    refine List.nodup_append.mpr ⟨hA.1.filter _, ((nodup_Icc1 N).filter _).filter _, ?_⟩
    intro y hy1 z hz2 hyz
    subst hyz
    simp only [Aodd, List.mem_filter] at hy1
    simp only [oddNeighbors, List.mem_filter, List.any_eq_true] at hz2
    rcases hz2.2 with ⟨x, hxE, hconf⟩
    simp only [Aeven, List.mem_filter] at hxE
    exact hA.2.2 x hxE.1 y hy1.1 ((conflictBool_eq_true_iff x y).mp hconf)
  have hsub_oddR : ∀ y ∈ Aodd ++ oddNeighbors N Aeven, y ∈ oddR N := by
    intro y hy
    rcases List.mem_append.mp hy with hy1 | hy2
    · simp only [Aodd, List.mem_filter, Bool.and_eq_true] at hy1
      simp only [oddR, List.mem_filter, mem_Icc1, Bool.and_eq_true]
      exact ⟨hA.2.1 y hy1.1, hy1.2⟩
    · exact (List.mem_filter.mp hy2).1
  have hodd_bound : Aodd.length + (oddNeighbors N Aeven).length ≤ (oddR N).length := by
    have := nodup_length_le_of_subset hnd_union hsub_oddR
    simpa [List.length_append] using this
  have hpow := erdos635_pow2_bound N hN A hA
  have hoddR := length_oddR N hN
  have hpos : 1 ≤ (N + 1) / 2 := by omega
  omega

/-- Corollary: If every `G₂`-independent duplicate-free subset `E ⊆ evenR N` satisfies
`|E| ≤ |oddNeighbors N E|`, then every `G₂`-valid `A ⊆ {1..N}` has
`|A| ≤ (N + 1) / 2 + (Nat.log2 N + 1) / 2`. -/
theorem erdos635_of_hall_condition (N : Nat) (hN : 1 ≤ N)
    (hHall : ∀ E : List Nat, E.Nodup → (∀ x ∈ E, x ∈ evenR N) →
      (∀ a ∈ E, ∀ b ∈ E, ¬ Conflict a b) → E.length ≤ (oddNeighbors N E).length) :
    ∀ A : List Nat, IsValid N A →
      A.length ≤ (N + 1) / 2 + (Nat.log2 N + 1) / 2 := by
  intro A hA
  have hred := erdos635_hall_reduction N hN A hA
  dsimp only at hred
  have hE : (A.filter (fun x => !isPow2 x && (x % 2 == 0))).length ≤
      (oddNeighbors N (A.filter (fun x => !isPow2 x && (x % 2 == 0)))).length := by
    apply hHall _ (hA.1.filter _)
    · intro x hx
      simp only [List.mem_filter] at hx
      simp only [evenR, List.mem_filter, mem_Icc1]
      exact ⟨hA.2.1 x hx.1, hx.2⟩
    · intro a ha b hb
      exact hA.2.2 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
  omega

/-- **Single-Odd Clique Cover Theorem**:
If `φ : Nat → Nat` maps every non-power-of-2 `x ∈ {1..N}` into `oddR N` such that
distinct elements in the same fiber conflict, then every `G₂`-valid `A ⊆ {1..N}`
satisfies `|A| ≤ (N + 1) / 2 + (Nat.log2 N + 1) / 2`. -/
theorem erdos635_single_odd_clique_cover (N : Nat) (hN : 1 ≤ N) (φ : Nat → Nat)
    (hmap : ∀ x, 1 ≤ x → x ≤ N → isPow2 x = false → φ x ∈ oddR N)
    (hclique : ∀ x y, 1 ≤ x → x ≤ N → isPow2 x = false →
      1 ≤ y → y ≤ N → isPow2 y = false → x ≠ y → φ x = φ y → Conflict x y) :
    ∀ A : List Nat, IsValid N A →
      A.length ≤ (N + 1) / 2 + (Nat.log2 N + 1) / 2 := by
  intro A hA
  have hpart := length_filter_add_not isPow2 A
  have hR_bound : (A.filter (fun x => !isPow2 x)).length ≤ (oddR N).length := by
    apply length_le_of_injOn_map (f := φ) (hA.1.filter _)
    · intro x hx
      simp only [List.mem_filter, Bool.not_eq_true'] at hx
      exact hmap x (hA.2.1 x hx.1).1 (hA.2.1 x hx.1).2 hx.2
    · intro x hx y hy hxy
      simp only [List.mem_filter, Bool.not_eq_true'] at hx hy
      by_cases hne : x = y
      · exact hne
      · exact absurd
          (hclique x y (hA.2.1 x hx.1).1 (hA.2.1 x hx.1).2 hx.2
            (hA.2.1 y hy.1).1 (hA.2.1 y hy.1).2 hy.2 hne hxy)
          (hA.2.2 x hx.1 y hy.1)
  have hpow := erdos635_pow2_bound N hN A hA
  have hoddR := length_oddR N hN
  have hpos : 1 ≤ (N + 1) / 2 := by omega
  omega

/-! ### Section 5: Universal Algebraic Clique Families & Boundary-Disjointness -/

theorem conflict_of_lt_dvd {a b : Nat} (hlt : a < b) (hge : 2 ≤ b - a) (hdvd : b - a ∣ b) :
    Conflict a b :=
  Or.inl ⟨hlt, hge, hdvd⟩

/-- Universal 2-clique `{m, 2m}` for all `m ≥ 2`. -/
theorem clique_pair_2m {m : Nat} (hm : 2 ≤ m) : Conflict m (2 * m) :=
  conflict_of_lt_dvd (by omega) (by omega) ⟨2, by omega⟩

/-- Universal 3-clique `{3m, 4m, 6m}` for all `m ≥ 2` (covers `a = 1` and `a = 2`). -/
theorem clique_triple_3m_4m_6m {m : Nat} (hm : 2 ≤ m) :
    Conflict (3 * m) (4 * m) ∧ Conflict (3 * m) (6 * m) ∧ Conflict (4 * m) (6 * m) :=
  ⟨conflict_of_lt_dvd (by omega) (by omega) ⟨4, by omega⟩,
   conflict_of_lt_dvd (by omega) (by omega) ⟨2, by omega⟩,
   conflict_of_lt_dvd (by omega) (by omega) ⟨3, by omega⟩⟩

/-- Universal 4-clique `{6k, 8k, 9k, 12k}` for all `k ≥ 2` (contains only one odd vertex `9k`
when `k` is odd, absorbing `6k = 2(3k)`, `8k`, and `12k = 4(3k)`). -/
theorem clique_quad_6k_8k_9k_12k {k : Nat} (hk : 2 ≤ k) :
    Conflict (6 * k) (8 * k) ∧ Conflict (6 * k) (9 * k) ∧ Conflict (6 * k) (12 * k) ∧
    Conflict (8 * k) (9 * k) ∧ Conflict (8 * k) (12 * k) ∧ Conflict (9 * k) (12 * k) :=
  ⟨conflict_of_lt_dvd (by omega) (by omega) ⟨4, by omega⟩,
   conflict_of_lt_dvd (by omega) (by omega) ⟨3, by omega⟩,
   conflict_of_lt_dvd (by omega) (by omega) ⟨2, by omega⟩,
   conflict_of_lt_dvd (by omega) (by omega) ⟨9, by omega⟩,
   conflict_of_lt_dvd (by omega) (by omega) ⟨3, by omega⟩,
   conflict_of_lt_dvd (by omega) (by omega) ⟨4, by omega⟩⟩

/-- **Boundary-Disjointness Theorem (`a ≥ 3`)**:
For any even `x = 2^a * m` with `a ≥ 3`, `m ≥ 3`, and `N < (2^a + 1) * m`,
its downward odd neighbor `y = (2^a - 1) * m` satisfies:
1. `Conflict y (2^a * m)`,
2. `N < 2 * y`,
3. `3 * N < 4 * y`, and
4. No other `x' = 2^b * m'` with `a < b`, `(2^b - 1) * m' = y`, and `N < (2^b + 1) * m'`
   can coexist with `2^a * m ≤ N`. -/
theorem boundary_disjoint_a_ge_3 {N a m : Nat} (ha : 3 ≤ a) (hm : 3 ≤ m)
    (hup : N < (2 ^ a + 1) * m) :
    let y := (2 ^ a - 1) * m
    Conflict y (2 ^ a * m) ∧
    N < 2 * y ∧
    3 * N < 4 * y ∧
    ∀ b m' : Nat, a < b → (2 ^ b - 1) * m' = y → N < (2 ^ b + 1) * m' →
      N < 2 ^ a * m := by
  intro y
  have h2a : 8 ≤ 2 ^ a := calc
    8 = 2 ^ 3 := by decide
    _ ≤ 2 ^ a := pow2_mono ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlt : y < 2 ^ a * m := by
      dsimp only [y]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hsub : 2 ^ a * m - y = m := by
      dsimp only [y]
      rw [Nat.sub_mul, Nat.one_mul]
      have hm_le : m ≤ 2 ^ a * m := Nat.le_mul_of_pos_left m (pow2_pos a)
      omega
    exact conflict_of_lt_dvd hlt (by omega) (by rw [hsub]; exact Nat.dvd_mul_left m _)
  · have h1 : (2 ^ a + 1) * m ≤ 2 * y := by
      dsimp only [y]
      calc (2 ^ a + 1) * m ≤ (2 * (2 ^ a - 1)) * m := Nat.mul_le_mul_right m (by omega)
        _ = 2 * ((2 ^ a - 1) * m) := Nat.mul_assoc ..
    omega
  · have h1 : 3 * ((2 ^ a + 1) * m) ≤ 4 * y := by
      dsimp only [y]
      calc 3 * ((2 ^ a + 1) * m) = (3 * (2 ^ a + 1)) * m := (Nat.mul_assoc ..).symm
        _ ≤ (4 * (2 ^ a - 1)) * m := Nat.mul_le_mul_right m (by omega)
        _ = 4 * ((2 ^ a - 1) * m) := Nat.mul_assoc ..
    omega
  · intro b m' hab heq hup'
    have h2b : 2 * 2 ^ a ≤ 2 ^ b := by
      calc 2 * 2 ^ a = 2 ^ (a + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 ^ b := pow2_mono hab
    have hcoeff : (2 ^ b + 1) * (2 ^ a - 1) < 2 ^ a * (2 ^ b - 1) := by
      have h1 : (2 ^ b + 1) * (2 ^ a - 1) + (2 ^ b + 1) = (2 ^ b + 1) * 2 ^ a := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (pow2_pos a))]
      have h2 : 2 ^ a * (2 ^ b - 1) + 2 ^ a = 2 ^ a * 2 ^ b := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (pow2_pos b))]
      have h3 : (2 ^ b + 1) * 2 ^ a = 2 ^ a * 2 ^ b + 2 ^ a := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ b) (2 ^ a)]
      omega
    have hmul : (2 ^ b - 1) * ((2 ^ b + 1) * m') < (2 ^ b - 1) * (2 ^ a * m) := by
      calc (2 ^ b - 1) * ((2 ^ b + 1) * m')
          = (2 ^ b + 1) * ((2 ^ b - 1) * m') := by rw [Nat.mul_left_comm]
        _ = (2 ^ b + 1) * ((2 ^ a - 1) * m) := by rw [heq]
        _ = ((2 ^ b + 1) * (2 ^ a - 1)) * m := (Nat.mul_assoc ..).symm
        _ < (2 ^ a * (2 ^ b - 1)) * m := Nat.mul_lt_mul_of_pos_right hcoeff (by omega)
        _ = (2 ^ b - 1) * (2 ^ a * m) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    have hlt' : (2 ^ b + 1) * m' < 2 ^ a * m :=
      Nat.lt_of_mul_lt_mul_left hmul
    omega

end Erdos635

#print axioms Erdos635.erdos635_lower_bound
#print axioms Erdos635.erdos635_pow2_bound
#print axioms Erdos635.erdos635_hall_reduction
#print axioms Erdos635.erdos635_of_hall_condition
#print axioms Erdos635.erdos635_single_odd_clique_cover
#print axioms Erdos635.clique_pair_2m
#print axioms Erdos635.clique_triple_3m_4m_6m
#print axioms Erdos635.clique_quad_6k_8k_9k_12k
#print axioms Erdos635.boundary_disjoint_a_ge_3
