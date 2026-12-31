/-
  Kourovka Notebook Problem 21.2 (M. Amiri, 2026):
  Unconditional Resolution for the Infinite Family PSL(2, 2^f) (f >= 2),
  All Abelian Finite Simple Groups C_p, and General Structural Obstructions.

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Toolchain: Pure Lean 4 v4.33.1 (zero Mathlib, zero external dependencies,
             zero sorry, standard axioms only).
-/

set_option autoImplicit false

namespace Kourovka21_2

/-! ## Section 1: Elementary Number Theory & List Counting Helpers -/

def isPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_two : isPrime 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  omega

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, isPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : isPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · simp only [isPrime, Classical.not_and_iff_not_or_not, Classical.not_forall, not_or] at hp
      rcases hp with hlt | ⟨d, hd, h1, hne⟩
      · omega
      · have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
        have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
        have hd2 : 2 ≤ d := by omega
        have hdlt : d < n := by omega
        rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
        exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

theorem coprime_of_no_common_prime {a b : Nat} (ha : 0 < a) (_hb : 0 < b)
    (h : ∀ p, isPrime p → p ∣ a → ¬ (p ∣ b)) : Nat.gcd a b = 1 := by
  have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  apply Classical.byContradiction
  intro hne
  have hg2 : 2 ≤ Nat.gcd a b := by omega
  rcases exists_prime_dvd hg2 with ⟨p, hp, hpg⟩
  exact h p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_left a b))
    (Nat.dvd_trans hpg (Nat.gcd_dvd_right a b))

theorem dvd_of_dvd_mul_of_coprime {a b c : Nat} (h : a ∣ b * c) (hc : Nat.gcd a b = 1) :
    a ∣ c :=
  (Nat.Coprime.dvd_of_dvd_mul_left hc) h

theorem dvd_mul_of_coprime_dvd {a b c : Nat} (ha : a ∣ c) (hb : b ∣ c) (hab : Nat.gcd a b = 1) :
    a * b ∣ c :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha hb

theorem prime_dvd_mul {p a b : Nat} (hp : isPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | h2
      · exact h1
      · exfalso
        have : p ∣ a := h2 ▸ Nat.gcd_dvd_right p a
        exact ha this
    exact dvd_of_dvd_mul_of_coprime h hcop

theorem prime_dvd_pow {p a k : Nat} (hp : isPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem pow_two_pos (f : Nat) : 0 < 2 ^ f :=
  Nat.pow_pos (by decide)

theorem pow_two_ge_two {f : Nat} (hf : 1 ≤ f) : 2 ≤ 2 ^ f := by
  calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf

theorem pow_two_ge_four {f : Nat} (hf : 2 ≤ f) : 4 ≤ 2 ^ f := by
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf

theorem two_dvd_pow_two {f : Nat} (hf : 1 ≤ f) : 2 ∣ 2 ^ f := by
  cases f with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left 2 (2 ^ k)

theorem pow_two_coprime_sub_one {f : Nat} (hf : 1 ≤ f) :
    Nat.gcd (2 ^ f) (2 ^ f - 1) = 1 := by
  have hpos := pow_two_pos f
  have hge2 := pow_two_ge_two hf
  apply coprime_of_no_common_prime hpos (by omega)
  intro p hp h1 h2
  have hp2 : p ∣ 2 := prime_dvd_pow hp h1
  rcases isPrime_two.2 p hp2 with rfl | rfl
  · have := hp.1; omega
  · have hsub : 2 ∣ (2 ^ f - (2 ^ f - 1)) := Nat.dvd_sub h1 h2
    have heq : 2 ^ f - (2 ^ f - 1) = 1 := by omega
    rw [heq] at hsub
    have := Nat.le_of_dvd (by decide) hsub
    omega

theorem pow_two_coprime_add_one {f : Nat} :
    Nat.gcd (2 ^ f) (2 ^ f + 1) = 1 := by
  have hpos := pow_two_pos f
  apply coprime_of_no_common_prime hpos (by omega)
  intro p hp h1 h2
  have hp2 : p ∣ 2 := prime_dvd_pow hp h1
  rcases isPrime_two.2 p hp2 with rfl | rfl
  · have := hp.1; omega
  · have hsub : 2 ∣ (2 ^ f + 1 - 2 ^ f) := Nat.dvd_sub h2 h1
    have heq : 2 ^ f + 1 - 2 ^ f = 1 := by omega
    rw [heq] at hsub
    have := Nat.le_of_dvd (by decide) hsub
    omega

theorem sub_one_coprime_add_one_of_even {q : Nat} (hq : 2 ≤ q) (heven : 2 ∣ q) :
    Nat.gcd (q - 1) (q + 1) = 1 := by
  apply coprime_of_no_common_prime (by omega) (by omega)
  intro p hp h1 h2
  have hsub : p ∣ (q + 1 - (q - 1)) := Nat.dvd_sub h2 h1
  have heq : q + 1 - (q - 1) = 2 := by omega
  rw [heq] at hsub
  rcases isPrime_two.2 p hsub with rfl | rfl
  · have := hp.1; omega
  · have hsub2 : 2 ∣ (q - (q - 1)) := Nat.dvd_sub heven h1
    have heq2 : q - (q - 1) = 1 := by omega
    rw [heq2] at hsub2
    have := Nat.le_of_dvd (by decide) hsub2
    omega

theorem not_two_dvd_sub_one {q : Nat} (hq : 2 ≤ q) (heven : 2 ∣ q) : ¬ (2 ∣ q - 1) := by
  intro h
  have hsub : 2 ∣ (q - (q - 1)) := Nat.dvd_sub heven h
  have heq : q - (q - 1) = 1 := by omega
  rw [heq] at hsub
  have := Nat.le_of_dvd (by decide) hsub
  omega

theorem not_two_dvd_add_one {q : Nat} (heven : 2 ∣ q) : ¬ (2 ∣ q + 1) := by
  intro h
  have hsub : 2 ∣ (q + 1 - q) := Nat.dvd_sub h heven
  have heq : q + 1 - q = 1 := by omega
  rw [heq] at hsub
  have := Nat.le_of_dvd (by decide) hsub
  omega

/-! ### List Cardinality & Bijection Lemmas -/

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => h.1 ((List.mem_filter.mp hmem).1), ih h.2⟩

theorem nodup_map_of_inj {α β : Type} (f : α → β) {l : List α} (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hba : b = a := hinj b (by simp [hb]) a (by simp) hfb
    exact hnd.1 (hba ▸ hb)

theorem list_filter_not_eq_length_lt {α : Type} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∈ l) : (l.filter (fun x => decide (x ≠ a))).length < l.length := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases hba : b = a
    · subst hba
      have hdec : decide (b ≠ b) = false := by simp
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : (t.filter (fun x => decide (x ≠ b))).length ≤ t.length :=
        List.length_filter_le _ _
      omega
    · have hmem : a ∈ t := by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ht
        · exact absurd rfl hba
        · exact ht
      have hdec : decide (b ≠ a) = true := by simp [hba]
      rw [hdec]
      simp only [↓reduceIte, List.length_cons]
      have hlt := ih hmem
      omega

theorem list_length_le_of_nodup_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (by simp)
    have hlt := list_filter_not_eq_length_lt ha
    have hsub' : ∀ x ∈ t, x ∈ l₂.filter (fun y => decide (y ≠ a)) := by
      intro x hx
      rw [List.mem_filter]
      refine ⟨hsub x (by simp [hx]), ?_⟩
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      simp [hne]
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

theorem list_length_eq_of_nodup_equiv {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (list_length_le_of_nodup_subset h1 (fun x hx => (heq x).mp hx))
    (list_length_le_of_nodup_subset h2 (fun x hx => (heq x).mpr hx))

theorem list_length_le_of_inj {α β : Type} [DecidableEq β] {l₁ : List α} {l₂ : List β}
    (f : α → β) (hnd : l₁.Nodup) (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y)
    (hmap : ∀ x ∈ l₁, f x ∈ l₂) : l₁.length ≤ l₂.length := by
  have hnd_map : (l₁.map f).Nodup := nodup_map_of_inj f hnd hinj
  have hle := list_length_le_of_nodup_subset hnd_map (by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmap x hx)
  simpa [List.length_map] using hle

theorem list_length_eq_of_bij {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β}
    (f : α → β) (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y)
    (hmap : ∀ x ∈ l₁, f x ∈ l₂)
    (hsurj : ∀ y ∈ l₂, ∃ x ∈ l₁, f x = y) :
    l₁.length = l₂.length := by
  have hnd_map : (l₁.map f).Nodup := nodup_map_of_inj f h1 hinj
  have heq : ∀ y, y ∈ l₁.map f ↔ y ∈ l₂ := by
    intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hmap x hx
    · exact hsurj y
  have := list_length_eq_of_nodup_equiv hnd_map h2 heq
  simpa [List.length_map] using this

theorem list_filter_compl_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem list_filter_disjoint_union_length {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, !(p x && q x) = true) :
    (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hdisj a (by simp)
    have ht : ∀ x ∈ t, !(p x && q x) = true := fun x hx => hdisj x (by simp [hx])
    have ih' := ih ht
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a (by simp)
    have h2 := ih (fun x hx => hle x (by simp [hx]))
    omega

theorem list_sum_map_split {α : Type} [DecidableEq α] (m : List α) (a : α)
    (hm : m.Nodup) (ham : a ∈ m) (w : α → Nat) :
    (m.map w).sum = w a + ((m.filter (fun x => decide (x ≠ a))).map w).sum := by
  induction m with
  | nil => simp at ham
  | cons b s ih =>
    rw [List.nodup_cons] at hm
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hba : b = a
    · subst hba
      have hdec : decide (b ≠ b) = false := by simp
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfilt : s.filter (fun x => decide (x ≠ b)) = s := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hne : x ≠ b := fun h => hm.1 (h ▸ hx)
        simp [hne]
      rw [hfilt]
    · have hdec : decide (b ≠ a) = true := by simp [hba]
      rw [hdec]
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      have has : a ∈ s := by
        simp only [List.mem_cons] at ham
        rcases ham with rfl | hs
        · exact absurd rfl hba
        · exact hs
      have := ih hm.2 has
      omega

theorem list_sum_map_eq_of_perm_nodup {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (w : α → Nat) :
    (l₁.map w).sum = (l₂.map w).sum := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t =>
      exfalso
      have : b ∈ ([] : List α) := (heq b).mpr (by simp)
      simp at this
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l₂ := (heq a).mp (by simp)
    have hnd2' : (l₂.filter (fun x => decide (x ≠ a))).Nodup := nodup_filter _ h2
    have heq' : ∀ x, x ∈ t ↔ x ∈ l₂.filter (fun x => decide (x ≠ a)) := by
      intro x
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hx
        refine ⟨(heq x).mp (by simp [hx]), fun hxa => h1.1 (hxa ▸ hx)⟩
      · rintro ⟨hx2, hne⟩
        have hx1 := (heq x).mpr hx2
        simp only [List.mem_cons] at hx1
        rcases hx1 with rfl | ht
        · exact absurd rfl hne
        · exact ht
    have hsum_t := ih h1.2 hnd2' heq'
    rw [list_sum_map_split l₂ a h2 ha2 w]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem list_flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hconst : ∀ x ∈ l, (f x).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hconst a (by simp), ih (fun x hx => hconst x (by simp [hx]))]
    rw [Nat.succ_mul, Nat.add_comm]

theorem list_card_partition_dvd_of_class_dvd {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (rel : α → α → Bool) (hrefl : ∀ x ∈ l, rel x x = true)
    (hsym : ∀ x ∈ l, ∀ y ∈ l, rel x y = true → rel y x = true)
    (htrans : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, rel x y = true → rel y z = true → rel x z = true)
    (c : Nat) (hclass : ∀ x ∈ l, c ∣ (l.filter (fun y => rel x y)).length) :
    c ∣ l.length := by
  suffices hgen : ∀ (n : Nat) (m : List α), m.length = n → m.Nodup →
      (∀ x ∈ m, rel x x = true) →
      (∀ x ∈ m, ∀ y ∈ m, rel x y = true → rel y x = true) →
      (∀ x ∈ m, ∀ y ∈ m, ∀ z ∈ m, rel x y = true → rel y z = true → rel x z = true) →
      (∀ x ∈ m, c ∣ (m.filter (fun y => rel x y)).length) →
      c ∣ m.length by
    exact hgen l.length l rfl hnd hrefl hsym htrans hclass
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hlen hmnd hmr hms hmt hmcl
    cases m with
    | nil => exact Nat.dvd_zero c
    | cons a t =>
      let cls := (a :: t).filter (fun y => rel a y)
      let rest := (a :: t).filter (fun y => !rel a y)
      have hsplit : cls.length + rest.length = (a :: t).length :=
        list_filter_compl_length (a :: t) (fun y => rel a y)
      have hcls_dvd : c ∣ cls.length := hmcl a (by simp)
      have ha_in_cls : a ∈ cls := by
        simp only [cls, List.mem_filter]
        exact ⟨by simp, hmr a (by simp)⟩
      have hcls_pos : 0 < cls.length := List.length_pos_of_mem ha_in_cls
      have hrest_lt : rest.length < n := by omega
      have hrest_nd : rest.Nodup := nodup_filter _ hmnd
      have hrest_sub : ∀ x ∈ rest, x ∈ a :: t := fun x hx => (List.mem_filter.mp hx).1
      have hrest_cl : ∀ x ∈ rest, c ∣ (rest.filter (fun y => rel x y)).length := by
        intro x hx
        have hxa : rel a x = false := by
          have := (List.mem_filter.mp hx).2
          simpa using this
        have hx_in : x ∈ a :: t := hrest_sub x hx
        have heq_len : (rest.filter (fun y => rel x y)).length =
                       ((a :: t).filter (fun y => rel x y)).length := by
          apply list_length_eq_of_nodup_equiv (nodup_filter _ hrest_nd) (nodup_filter _ hmnd)
          intro y
          simp only [rest, List.mem_filter, Bool.not_eq_true']
          constructor
          · rintro ⟨⟨hy, _⟩, hxy⟩; exact ⟨hy, hxy⟩
          · rintro ⟨hy, hxy⟩
            refine ⟨⟨hy, ?_⟩, hxy⟩
            cases hay : rel a y with
            | false => rfl
            | true =>
              have hyx := hms x hx_in y hy hxy
              have hax := hmt a (by simp) y hy x hx_in hay hyx
              rw [hax] at hxa
              contradiction
        rw [heq_len]
        exact hmcl x hx_in
      have hrest_dvd : c ∣ rest.length :=
        ih rest.length hrest_lt rest rfl hrest_nd
          (fun x hx => hmr x (hrest_sub x hx))
          (fun x hx y hy => hms x (hrest_sub x hx) y (hrest_sub y hy))
          (fun x hx y hy z hz => hmt x (hrest_sub x hx) y (hrest_sub y hy) z (hrest_sub z hz))
          hrest_cl
      rw [← hsplit]
      exact Nat.dvd_add hcls_dvd hrest_dvd

theorem list_card_partition_dvd {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (rel : α → α → Bool) (hrefl : ∀ x ∈ l, rel x x = true)
    (hsym : ∀ x ∈ l, ∀ y ∈ l, rel x y = true → rel y x = true)
    (htrans : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, rel x y = true → rel y z = true → rel x z = true)
    (c : Nat) (hclass : ∀ x ∈ l, (l.filter (fun y => rel x y)).length = c) :
    c ∣ l.length :=
  list_card_partition_dvd_of_class_dvd hnd rel hrefl hsym htrans c
    (fun x hx => by rw [hclass x hx]; exact Nat.dvd_refl c)

/-! ## Section 2: Finite Groups, Element Orders, Subgroups, and Strong Domination -/

class FinGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  decEq : DecidableEq G
  elems : List G
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : G, x ∈ elems

attribute [instance_reducible, instance] FinGroup.decEq

namespace FinGroup

variable {G : Type} [FinGroup G]

def card (G : Type) [FinGroup G] : Nat := (FinGroup.elems (G := G)).length

theorem card_pos : 0 < card G := by
  have hmem : (one : G) ∈ elems := elems_complete one
  exact List.length_pos_of_mem hmem

theorem mul_left_cancel {a b c : G} (h : mul a b = mul a c) : b = c := by
  have h1 := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at h1
  exact h1

theorem mul_inv_cancel (a : G) : mul a (inv a) = one := by
  apply mul_left_cancel (a := inv a)
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one]

theorem mul_right_cancel {a b c : G} (h : mul a c = mul b c) : a = b := by
  have h1 := congrArg (fun x => mul x (inv c)) h
  rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_one] at h1
  exact h1

theorem inv_unique {a b : G} (h : mul a b = one) : b = inv a := by
  apply mul_left_cancel (a := a)
  rw [h, mul_inv_cancel]

theorem inv_one : inv (one : G) = one :=
  (inv_unique (one_mul one)).symm

theorem inv_inv (a : G) : inv (inv a) = a :=
  (inv_unique (inv_mul_cancel a)).symm

theorem inv_mul_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  apply (inv_unique _).symm
  rw [mul_assoc, ← mul_assoc b, mul_inv_cancel, one_mul, mul_inv_cancel]

def conj (g x : G) : G := mul (mul g x) (inv g)

theorem conj_one (g : G) : conj g one = one := by
  simp [conj, mul_one, mul_inv_cancel]

theorem conj_mul (g x y : G) : conj g (mul x y) = mul (conj g x) (conj g y) := by
  simp only [conj]
  rw [mul_assoc (mul g x) (inv g), ← mul_assoc (inv g) (mul g y),
      ← mul_assoc (inv g) g y, inv_mul_cancel, one_mul, ← mul_assoc, ← mul_assoc]

theorem conj_inv (g x : G) : conj g (inv x) = inv (conj g x) := by
  apply inv_unique
  rw [← conj_mul, mul_inv_cancel, conj_one]

theorem conj_conj (g h x : G) : conj g (conj h x) = conj (mul g h) x := by
  simp only [conj, inv_mul_rev, mul_assoc]

theorem conj_inv_cancel (g x : G) : conj (inv g) (conj g x) = x := by
  rw [conj_conj, inv_mul_cancel]
  simp [conj, one_mul, inv_one, mul_one]

theorem conj_cancel_inv (g x : G) : conj g (conj (inv g) x) = x := by
  rw [conj_conj, mul_inv_cancel]
  simp [conj, one_mul, inv_one, mul_one]

/-! ### Powers and Element Order -/

def pow (x : G) : Nat → G
  | 0 => one
  | n + 1 => mul (pow x n) x

theorem pow_zero (x : G) : pow x 0 = one := rfl

theorem pow_one (x : G) : pow x 1 = x := one_mul x

theorem pow_succ (x : G) (n : Nat) : pow x (n + 1) = mul (pow x n) x := rfl

theorem pow_add (x : G) (m n : Nat) : pow x (m + n) = mul (pow x m) (pow x n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ n ih =>
    rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem pow_mul_comm_x (x : G) (n : Nat) : mul x (pow x n) = mul (pow x n) x := by
  induction n with
  | zero => simp [pow, one_mul, mul_one]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc]

theorem pow_mul (x : G) (m n : Nat) : pow x (m * n) = pow (pow x m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, ih, pow_succ]

theorem one_pow (n : Nat) : pow (one : G) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, one_mul]

theorem conj_pow (g x : G) (n : Nat) : conj g (pow x n) = pow (conj g x) n := by
  induction n with
  | zero => exact conj_one g
  | succ n ih => rw [pow_succ, conj_mul, ih, pow_succ]

theorem comm_pow_right {x y : G} (hcomm : mul x y = mul y x) (n : Nat) :
    mul x (pow y n) = mul (pow y n) x := by
  induction n with
  | zero => simp [pow, one_mul, mul_one]
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]

theorem comm_pow_pow {x y : G} (hcomm : mul x y = mul y x) (m n : Nat) :
    mul (pow x m) (pow y n) = mul (pow y n) (pow x m) := by
  induction m with
  | zero => simp [pow, one_mul, mul_one]
  | succ k ih =>
    rw [pow_succ, mul_assoc, comm_pow_right hcomm n, ← mul_assoc, ih, mul_assoc]

theorem mul_pow_of_comm {x y : G} (hcomm : mul x y = mul y x) (n : Nat) :
    pow (mul x y) n = mul (pow x n) (pow y n) := by
  induction n with
  | zero => simp [pow, one_mul]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    rw [mul_assoc (pow x n), ← mul_assoc (pow y n) x y,
        ← comm_pow_right hcomm n, mul_assoc (pow x n), mul_assoc]

theorem exists_pos_pow_eq_one (x : G) : ∃ k, 0 < k ∧ k ≤ card G ∧ pow x k = one := by
  let seq := (List.range (card G + 1)).map (pow x)
  have hlen : seq.length = card G + 1 := by simp [seq]
  have hnot_nd : ¬ seq.Nodup := by
    intro hnd
    have hle := list_length_le_of_nodup_subset hnd (fun y _ => elems_complete y)
    have : card G + 1 ≤ card G := by simpa [hlen, card] using hle
    omega
  have hex : ∃ i j, i < j ∧ j ≤ card G ∧ pow x i = pow x j := by
    apply Classical.byContradiction
    intro hno
    apply hnot_nd
    apply nodup_map_of_inj (pow x) List.nodup_range
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hno ⟨i, j, hlt, by omega, heq⟩
    · exact hno ⟨j, i, hgt, by omega, heq.symm⟩
  rcases hex with ⟨i, j, hlt, hjle, hij⟩
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hadd : i + (j - i) = j := by omega
  have h1 : mul (pow x i) (pow x (j - i)) = mul (pow x i) one := by
    rw [← pow_add, hadd, mul_one, hij]
  exact mul_left_cancel h1

def ordAux (x : G) : Nat → Nat → Nat
  | _, 0 => 0
  | k, fuel + 1 => if pow x k = one then k else ordAux x (k + 1) fuel

def ord (x : G) : Nat := ordAux x 1 (card G)

theorem ordAux_spec (x : G) (k fuel : Nat) (hk : 1 ≤ k)
    (hex : ∃ m, k ≤ m ∧ m < k + fuel ∧ pow x m = one)
    (hmin : ∀ m, 1 ≤ m → m < k → pow x m ≠ one) :
    1 ≤ ordAux x k fuel ∧ pow x (ordAux x k fuel) = one ∧
    ∀ m, 1 ≤ m → m < ordAux x k fuel → pow x m ≠ one := by
  induction fuel generalizing k with
  | zero =>
    rcases hex with ⟨m, h1, h2, _⟩
    omega
  | succ fuel ih =>
    simp only [ordAux]
    split
    · rename_i h
      exact ⟨hk, h, hmin⟩
    · rename_i hne
      apply ih (k + 1) (by omega)
      · rcases hex with ⟨m, hm1, hm2, hm3⟩
        have hmne : m ≠ k := fun h => hne (h ▸ hm3)
        exact ⟨m, by omega, by omega, hm3⟩
      · intro m hm1 hm2
        by_cases hmk : m = k
        · exact hmk ▸ hne
        · exact hmin m hm1 (by omega)

theorem ord_spec (x : G) :
    1 ≤ ord x ∧ pow x (ord x) = one ∧ ∀ m, 1 ≤ m → m < ord x → pow x m ≠ one := by
  apply ordAux_spec x 1 (card G) (Nat.le_refl 1)
  · rcases exists_pos_pow_eq_one x with ⟨k, hk1, hk2, hk3⟩
    exact ⟨k, hk1, by omega, hk3⟩
  · intro m hm1 hm2; omega

theorem ord_pos (x : G) : 0 < ord x := (ord_spec x).1

theorem pow_ord_eq_one (x : G) : pow x (ord x) = one := (ord_spec x).2.1

theorem ord_minimal (x : G) {m : Nat} (hm1 : 1 ≤ m) (hm2 : m < ord x) : pow x m ≠ one :=
  (ord_spec x).2.2 m hm1 hm2

theorem ord_dvd_iff (x : G) (n : Nat) : ord x ∣ n ↔ pow x n = one := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [pow_mul, pow_ord_eq_one, one_pow]
  · intro hn
    have hpos := ord_pos x
    have hdiv : n = ord x * (n / ord x) + n % ord x := (Nat.div_add_mod n (ord x)).symm
    have hrem : pow x (n % ord x) = one := by
      have h1 : pow x n = mul (pow x (ord x * (n / ord x))) (pow x (n % ord x)) := by
        rw [← pow_add, ← hdiv]
      rw [hn, pow_mul, pow_ord_eq_one, one_pow, one_mul] at h1
      exact h1.symm
    have hmod_lt : n % ord x < ord x := Nat.mod_lt n hpos
    by_cases h0 : n % ord x = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      exact ord_minimal x (by omega) hmod_lt hrem

theorem ord_eq_one_iff (x : G) : ord x = 1 ↔ x = one := by
  constructor
  · intro h
    have := pow_ord_eq_one x
    rw [h, pow_one] at this
    exact this
  · intro h
    subst h
    have h1 : ord (one : G) ∣ 1 := (ord_dvd_iff one 1).mpr (pow_one one)
    have hle := Nat.le_of_dvd (by decide) h1
    have hpos := ord_pos (one : G)
    omega

theorem ord_conj (g x : G) : ord (conj g x) = ord x := by
  apply Nat.dvd_antisymm
  · rw [ord_dvd_iff, ← conj_pow, pow_ord_eq_one, conj_one]
  · rw [ord_dvd_iff]
    have h := pow_ord_eq_one (conj g x)
    rw [← conj_pow] at h
    have h2 := congrArg (conj (inv g)) h
    rw [conj_inv_cancel, conj_one] at h2
    exact h2

theorem ord_pow_dvd (x : G) {d : Nat} (hd : d ∣ ord x) (hdpos : 0 < d) :
    ord (pow x (ord x / d)) = d := by
  rcases hd with ⟨q, hq⟩
  have hdiv : ord x / d = q := by
    rw [hq, Nat.mul_div_cancel_left q hdpos]
  rw [hdiv]
  apply Nat.dvd_antisymm
  · rw [ord_dvd_iff, ← pow_mul, Nat.mul_comm q d, ← hq, pow_ord_eq_one]
  · have h1 : pow x (q * ord (pow x q)) = one := by
      rw [pow_mul, pow_ord_eq_one]
    have h2 : ord x ∣ q * ord (pow x q) := (ord_dvd_iff x _).mpr h1
    rw [hq, Nat.mul_comm d q] at h2
    have hqpos : 0 < q := by
      have := ord_pos x
      cases q with
      | zero => simp at hq; omega
      | succ _ => exact Nat.succ_pos _
    exact (Nat.mul_dvd_mul_iff_left hqpos).mp h2

theorem ord_mul_of_comm_coprime {x y : G} (hcomm : mul x y = mul y x)
    (hcop : Nat.gcd (ord x) (ord y) = 1) :
    ord (mul x y) = ord x * ord y := by
  apply Nat.dvd_antisymm
  · rw [ord_dvd_iff, mul_pow_of_comm hcomm]
    rw [pow_mul, pow_ord_eq_one, one_pow, one_mul]
    rw [Nat.mul_comm, pow_mul, pow_ord_eq_one, one_pow]
  · have hpow : pow (mul x y) (ord (mul x y)) = one := pow_ord_eq_one (mul x y)
    rw [mul_pow_of_comm hcomm] at hpow
    have h1 : pow x (ord (mul x y) * ord y) = one := by
      have h' := congrArg (fun z => pow z (ord y)) hpow
      rw [one_pow, mul_pow_of_comm (comm_pow_pow hcomm _ _)] at h'
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (ord (mul x y)) (ord y),
          pow_mul y (ord y) (ord (mul x y)), pow_ord_eq_one, one_pow, mul_one] at h'
      rw [Nat.mul_comm (ord (mul x y)) (ord y)]
      exact h'
    have hdx : ord x ∣ ord (mul x y) * ord y := (ord_dvd_iff x _).mpr h1
    have hdx' : ord x ∣ ord (mul x y) := by
      rw [Nat.mul_comm] at hdx
      exact dvd_of_dvd_mul_of_coprime hdx hcop
    have h2 : pow y (ord (mul x y) * ord x) = one := by
      have h' := congrArg (fun z => pow z (ord x)) hpow
      rw [one_pow, mul_pow_of_comm (comm_pow_pow hcomm _ _)] at h'
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (ord (mul x y)) (ord x),
          pow_mul x (ord x) (ord (mul x y)), pow_ord_eq_one, one_pow, one_mul] at h'
      rw [Nat.mul_comm (ord (mul x y)) (ord x)]
      exact h'
    have hdy : ord y ∣ ord (mul x y) * ord x := (ord_dvd_iff y _).mpr h2
    have hdy' : ord y ∣ ord (mul x y) := by
      rw [Nat.mul_comm] at hdy
      have hcop' : Nat.gcd (ord y) (ord x) = 1 := by rw [Nat.gcd_comm]; exact hcop
      exact dvd_of_dvd_mul_of_coprime hdy hcop'
    exact dvd_mul_of_coprime_dvd hdx' hdy' hcop

end FinGroup

/-! ### Subgroups, Normal Subgroups, Simplicity, and Strong Domination -/

structure Subgroup (G : Type) [FinGroup G] where
  mem : G → Bool
  one_mem : mem FinGroup.one = true
  mul_mem : ∀ {a b}, mem a = true → mem b = true → mem (FinGroup.mul a b) = true
  inv_mem : ∀ {a}, mem a = true → mem (FinGroup.inv a) = true

structure NormalSubgroup (G : Type) [FinGroup G] extends Subgroup G where
  conj_mem : ∀ g {x}, mem x = true → mem (FinGroup.conj g x) = true

def Subgroup.elems {G : Type} [FinGroup G] (H : Subgroup G) : List G :=
  FinGroup.elems.filter H.mem

def Subgroup.card {G : Type} [FinGroup G] (H : Subgroup G) : Nat :=
  H.elems.length

theorem Subgroup.elems_nodup {G : Type} [FinGroup G] (H : Subgroup G) : H.elems.Nodup :=
  nodup_filter _ FinGroup.elems_nodup

theorem Subgroup.mem_elems {G : Type} [FinGroup G] (H : Subgroup G) (x : G) :
    x ∈ H.elems ↔ H.mem x = true := by
  simp [Subgroup.elems, List.mem_filter, FinGroup.elems_complete]

theorem Subgroup.card_pos {G : Type} [FinGroup G] (H : Subgroup G) : 0 < H.card := by
  have hmem : FinGroup.one ∈ H.elems := (H.mem_elems _).mpr H.one_mem
  exact List.length_pos_of_mem hmem

/-- Standard definition of a finite simple group. -/
def IsSimple (G : Type) [FinGroup G] : Prop :=
  1 < FinGroup.card G ∧
  ∀ N : NormalSubgroup G,
    (∀ x : G, N.mem x = true → x = FinGroup.one) ∨
    (∀ x : G, N.mem x = true)

/-- Verbatim statement of the hypothesis in Kourovka Notebook Problem 21.2 (M. Amiri, 2026):
    a bijection f : G -> S such that |x| divides |f(x)| for all x in G. -/
structure StrongDom (G S : Type) [FinGroup G] [FinGroup S] where
  f : G → S
  inj : ∀ x y : G, f x = f y → x = y
  surj : ∀ y : S, ∃ x : G, f x = y
  ord_dvd : ∀ x : G, FinGroup.ord x ∣ FinGroup.ord (f x)


/-! ## Section 3: Lagrange, Orbit-Stabilizer, Product Subgroup, and Cauchy's Theorem -/

section GroupTheory

variable {G : Type} [FinGroup G]

/-- Lagrange's Theorem for nested subgroups K <= H: |K| divides |H|. -/
theorem lagrange_dvd_sub (K H : Subgroup G) (hle : ∀ x, K.mem x = true → H.mem x = true) :
    K.card ∣ H.card := by
  let rel : G → G → Bool := fun x y => K.mem (FinGroup.mul (FinGroup.inv x) y)
  apply list_card_partition_dvd H.elems_nodup rel
  · intro x _
    simp only [rel, FinGroup.inv_mul_cancel, K.one_mem]
  · intro x _ y _ hxy
    simp only [rel] at hxy ⊢
    have hinv := K.inv_mem hxy
    rw [FinGroup.inv_mul_rev, FinGroup.inv_inv] at hinv
    exact hinv
  · intro x _ y _ z _ hxy hyz
    simp only [rel] at hxy hyz ⊢
    have hmul := K.mul_mem hxy hyz
    rw [FinGroup.mul_assoc, ← FinGroup.mul_assoc y, FinGroup.mul_inv_cancel, FinGroup.one_mul] at hmul
    exact hmul
  · intro x hx
    have hxH : H.mem x = true := (H.mem_elems x).mp hx
    -- Bijection k ↦ x * k from K.elems onto H.elems.filter (rel x)
    symm
    apply list_length_eq_of_bij (fun k => FinGroup.mul x k) K.elems_nodup (nodup_filter _ H.elems_nodup)
    · intro a _ b _ hab
      exact FinGroup.mul_left_cancel hab
    · intro k hk
      have hkK : K.mem k = true := (K.mem_elems k).mp hk
      rw [List.mem_filter]
      refine ⟨(H.mem_elems _).mpr (H.mul_mem hxH (hle k hkK)), ?_⟩
      simp only [rel, ← FinGroup.mul_assoc, FinGroup.inv_mul_cancel, FinGroup.one_mul, hkK]
    · intro y hy
      rw [List.mem_filter] at hy
      have hxk : K.mem (FinGroup.mul (FinGroup.inv x) y) = true := hy.2
      refine ⟨FinGroup.mul (FinGroup.inv x) y, (K.mem_elems _).mpr hxk, ?_⟩
      rw [← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]

/-- Whole group as a subgroup. -/
def topSubgroup (G : Type) [FinGroup G] : Subgroup G where
  mem := fun _ => true
  one_mem := rfl
  mul_mem := fun _ _ => rfl
  inv_mem := fun _ => rfl

theorem topSubgroup_card : (topSubgroup G).card = FinGroup.card G := by
  simp [Subgroup.card, Subgroup.elems, topSubgroup, FinGroup.card]

/-- Lagrange's Theorem: |H| divides |G|. -/
theorem lagrange_dvd (H : Subgroup G) : H.card ∣ FinGroup.card G := by
  rw [← topSubgroup_card]
  exact lagrange_dvd_sub H (topSubgroup G) (fun _ _ => rfl)

/-- Cyclic subgroup generated by x. -/
def cyclicSubgroup (x : G) : Subgroup G where
  mem := fun y => (List.range (FinGroup.ord x)).any (fun i => decide (FinGroup.pow x i = y))
  one_mem := by
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨0, FinGroup.ord_pos x, rfl⟩
  mul_mem := by
    intro a b ha hb
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ha hb ⊢
    rcases ha with ⟨i, _, rfl⟩
    rcases hb with ⟨j, _, rfl⟩
    refine ⟨(i + j) % FinGroup.ord x, Nat.mod_lt _ (FinGroup.ord_pos x), ?_⟩
    rw [← FinGroup.pow_add]
    have hdiv : i + j = FinGroup.ord x * ((i + j) / FinGroup.ord x) + (i + j) % FinGroup.ord x :=
      (Nat.div_add_mod _ _).symm
    conv => rhs; rw [hdiv, FinGroup.pow_add, FinGroup.pow_mul, FinGroup.pow_ord_eq_one,
                     FinGroup.one_pow, FinGroup.one_mul]
  inv_mem := by
    intro a ha
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at ha ⊢
    rcases ha with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨0, FinGroup.ord_pos x, ?_⟩
      simp [FinGroup.pow, FinGroup.inv_one]
    · refine ⟨FinGroup.ord x - i, by omega, ?_⟩
      apply FinGroup.inv_unique
      rw [← FinGroup.pow_add, Nat.add_sub_of_le (by omega), FinGroup.pow_ord_eq_one]

theorem cyclicSubgroup_card (x : G) : (cyclicSubgroup x).card = FinGroup.ord x := by
  let L := (List.range (FinGroup.ord x)).map (FinGroup.pow x)
  have hnd : L.Nodup := by
    apply nodup_map_of_inj (FinGroup.pow x) List.nodup_range
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : FinGroup.pow x (j - i) = FinGroup.one := by
        apply FinGroup.mul_left_cancel (a := FinGroup.pow x i)
        rw [← FinGroup.pow_add, Nat.add_sub_of_le (by omega), FinGroup.mul_one, heq]
      exact FinGroup.ord_minimal x (by omega) (by omega) h1
    · have h1 : FinGroup.pow x (i - j) = FinGroup.one := by
        apply FinGroup.mul_left_cancel (a := FinGroup.pow x j)
        rw [← FinGroup.pow_add, Nat.add_sub_of_le (by omega), FinGroup.mul_one, heq.symm]
      exact FinGroup.ord_minimal x (by omega) (by omega) h1
  have heq : (cyclicSubgroup x).elems.length = L.length := by
    apply list_length_eq_of_nodup_equiv (cyclicSubgroup x).elems_nodup hnd
    intro y
    rw [(cyclicSubgroup x).mem_elems]
    simp [cyclicSubgroup, L]
  rw [Subgroup.card, heq]
  simp [L]

theorem ord_dvd_card (x : G) : FinGroup.ord x ∣ FinGroup.card G := by
  rw [← cyclicSubgroup_card x]
  exact lagrange_dvd (cyclicSubgroup x)

theorem ord_dvd_subgroup_card (H : Subgroup G) {x : G} (hx : H.mem x = true) :
    FinGroup.ord x ∣ H.card := by
  rw [← cyclicSubgroup_card x]
  apply lagrange_dvd_sub (cyclicSubgroup x) H
  intro y hy
  simp only [cyclicSubgroup, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hy
  rcases hy with ⟨i, _, rfl⟩
  suffices hpow : ∀ n, H.mem (FinGroup.pow x n) = true from hpow i
  intro n
  induction n with
  | zero => exact H.one_mem
  | succ k ih => exact H.mul_mem ih hx

/-- Centralizer C_G(x) as a subgroup. -/
def centralizer (x : G) : Subgroup G where
  mem := fun g => decide (FinGroup.mul g x = FinGroup.mul x g)
  one_mem := by simp [FinGroup.one_mul, FinGroup.mul_one]
  mul_mem := by
    intro a b ha hb
    simp only [decide_eq_true_eq] at ha hb ⊢
    rw [FinGroup.mul_assoc, hb, ← FinGroup.mul_assoc, ha, FinGroup.mul_assoc]
  inv_mem := by
    intro a ha
    simp only [decide_eq_true_eq] at ha ⊢
    apply FinGroup.mul_left_cancel (a := a)
    rw [← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul,
        ← FinGroup.mul_assoc, ha, FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.mul_one]

/-- Conjugacy class of x in G as a duplicate-free list. -/
def conjClass (x : G) : List G :=
  FinGroup.elems.filter (fun y => FinGroup.elems.any (fun g => decide (FinGroup.conj g x = y)))

theorem conjClass_nodup (x : G) : (conjClass x).Nodup :=
  nodup_filter _ FinGroup.elems_nodup

theorem mem_conjClass (x y : G) :
    y ∈ conjClass x ↔ ∃ g : G, FinGroup.conj g x = y := by
  simp only [conjClass, List.mem_filter, List.any_eq_true, decide_eq_true_eq,
             FinGroup.elems_complete, true_and]

/-- Orbit-Stabilizer for conjugation: |x^G| * |C_G(x)| = |G|. -/
theorem orbit_stab_conj (x : G) :
    (conjClass x).length * (centralizer x).card = FinGroup.card G := by
  -- Bijection from (conjClass x × C_G(x))? Even simpler: every fiber of g ↦ conj g x has size |C_G(x)|!
  have hfiber : ∀ y ∈ conjClass x,
      (FinGroup.elems.filter (fun g => decide (FinGroup.conj g x = y))).length = (centralizer x).card := by
    intro y hy
    rcases (mem_conjClass x y).mp hy with ⟨g₀, hg₀⟩
    symm
    apply list_length_eq_of_bij (fun c => FinGroup.mul g₀ c) (centralizer x).elems_nodup
      (nodup_filter _ FinGroup.elems_nodup)
    · intro a _ b _ hab; exact FinGroup.mul_left_cancel hab
    · intro c hc
      have hcx : FinGroup.mul c x = FinGroup.mul x c := by
        have := ((centralizer x).mem_elems c).mp hc
        simpa [centralizer] using this
      rw [List.mem_filter]
      refine ⟨FinGroup.elems_complete _, ?_⟩
      simp only [decide_eq_true_eq]
      rw [← FinGroup.conj_conj, ← hg₀]
      congr 1
      simp only [FinGroup.conj, hcx, FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.mul_one]
    · intro g hg
      rw [List.mem_filter] at hg
      have hgx : FinGroup.conj g x = FinGroup.conj g₀ x := hg₀ ▸ (of_decide_eq_true hg.2)
      let c := FinGroup.mul (FinGroup.inv g₀) g
      have hc_mem : c ∈ (centralizer x).elems := by
        rw [(centralizer x).mem_elems]
        simp only [centralizer, decide_eq_true_eq]
        have h1 : FinGroup.conj c x = x := by
          simp only [c]
          rw [← FinGroup.conj_conj, hgx, FinGroup.conj_inv_cancel]
        have h2 := congrArg (fun z => FinGroup.mul z c) h1
        simp only [FinGroup.conj, FinGroup.mul_assoc, FinGroup.inv_mul_cancel, FinGroup.mul_one] at h2
        exact h2
      refine ⟨c, hc_mem, ?_⟩
      simp only [c, ← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
  -- Now flatMap over conjClass x gives a Nodup list with exact same elements as FinGroup.elems!
  let fibers := (conjClass x).flatMap (fun y => FinGroup.elems.filter (fun g => decide (FinGroup.conj g x = y)))
  have hlen_fib : fibers.length = (conjClass x).length * (centralizer x).card :=
    list_flatMap_length_const (conjClass x) _ (centralizer x).card hfiber
  have hnd_fib : fibers.Nodup := by
    -- Induction on a Nodup list of target values y: fibers for distinct y are disjoint
    suffices hgen : ∀ (ys : List G), ys.Nodup →
        (ys.flatMap (fun y => FinGroup.elems.filter (fun g => decide (FinGroup.conj g x = y)))).Nodup by
      exact hgen (conjClass x) (conjClass_nodup x)
    intro ys hys
    induction ys with
    | nil => simp
    | cons y rest ih =>
      rw [List.nodup_cons] at hys
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨nodup_filter _ FinGroup.elems_nodup, ih hys.2, ?_⟩
      intro g₁ hg₁ g₂ hg₂ hEq
      subst hEq
      rw [List.mem_filter] at hg₁
      rw [List.mem_flatMap] at hg₂
      rcases hg₂ with ⟨y₂, hy₂, hg₂⟩
      rw [List.mem_filter] at hg₂
      have h1 : FinGroup.conj g₁ x = y := of_decide_eq_true hg₁.2
      have h2 : FinGroup.conj g₁ x = y₂ := of_decide_eq_true hg₂.2
      exact hys.1 (h1 ▸ h2 ▸ hy₂)
  have heq_mem : ∀ g : G, g ∈ fibers ↔ g ∈ FinGroup.elems := by
    intro g
    simp only [fibers, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
               FinGroup.elems_complete, true_and, iff_true]
    exact ⟨FinGroup.conj g x, (mem_conjClass x _).mpr ⟨g, rfl⟩, rfl⟩
  have hcard_eq := list_length_eq_of_nodup_equiv hnd_fib FinGroup.elems_nodup heq_mem
  rw [← hlen_fib, hcard_eq, FinGroup.card]

/-- Intersection of two subgroups. -/
def interSubgroup (A B : Subgroup G) : Subgroup G where
  mem := fun x => A.mem x && B.mem x
  one_mem := by simp [A.one_mem, B.one_mem]
  mul_mem := by
    intro a b ha hb
    simp only [Bool.and_eq_true] at ha hb ⊢
    exact ⟨A.mul_mem ha.1 hb.1, B.mul_mem ha.2 hb.2⟩
  inv_mem := by
    intro a ha
    simp only [Bool.and_eq_true] at ha ⊢
    exact ⟨A.inv_mem ha.1, B.inv_mem ha.2⟩

/-- Product subgroup N * H when N is normal in G. -/
def prodSubgroup (N : NormalSubgroup G) (H : Subgroup G) : Subgroup G where
  mem := fun x => N.elems.any (fun n => H.mem (FinGroup.mul (FinGroup.inv n) x))
  one_mem := by
    simp only [List.any_eq_true]
    refine ⟨FinGroup.one, (N.toSubgroup.mem_elems _).mpr N.one_mem, ?_⟩
    simp [FinGroup.inv_one, FinGroup.one_mul, H.one_mem]
  mul_mem := by
    intro a b ha hb
    simp only [List.any_eq_true] at ha hb ⊢
    rcases ha with ⟨n₁, hn₁, hh₁⟩
    rcases hb with ⟨n₂, hn₂, hh₂⟩
    have hn₁' := (N.toSubgroup.mem_elems n₁).mp hn₁
    have hn₂' := (N.toSubgroup.mem_elems n₂).mp hn₂
    let h₁ := FinGroup.mul (FinGroup.inv n₁) a
    let h₂ := FinGroup.mul (FinGroup.inv n₂) b
    have ha_eq : a = FinGroup.mul n₁ h₁ := by
      simp [h₁, ← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
    have hb_eq : b = FinGroup.mul n₂ h₂ := by
      simp [h₂, ← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
    -- a * b = n₁ * h₁ * n₂ * h₂ = (n₁ * (h₁ * n₂ * h₁⁻¹)) * (h₁ * h₂)
    let n' := FinGroup.mul n₁ (FinGroup.conj h₁ n₂)
    have hn'_mem : N.mem n' = true := N.mul_mem hn₁' (N.conj_mem h₁ hn₂')
    refine ⟨n', (N.toSubgroup.mem_elems n').mpr hn'_mem, ?_⟩
    have hmul_eq : FinGroup.mul (FinGroup.inv n') (FinGroup.mul a b) = FinGroup.mul h₁ h₂ := by
      apply FinGroup.mul_left_cancel (a := n')
      rw [← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
      rw [ha_eq, hb_eq]
      simp only [n', FinGroup.conj, FinGroup.mul_assoc]
      rw [← FinGroup.mul_assoc (FinGroup.inv h₁) h₁, FinGroup.inv_mul_cancel, FinGroup.one_mul]
    rw [hmul_eq]
    exact H.mul_mem hh₁ hh₂
  inv_mem := by
    intro a ha
    simp only [List.any_eq_true] at ha ⊢
    rcases ha with ⟨n, hn, hh⟩
    have hn' := (N.toSubgroup.mem_elems n).mp hn
    let h := FinGroup.mul (FinGroup.inv n) a
    have ha_eq : a = FinGroup.mul n h := by
      simp [h, ← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
    -- a⁻¹ = h⁻¹ * n⁻¹ = (h⁻¹ * n⁻¹ * h) * h⁻¹
    let n' := FinGroup.conj (FinGroup.inv h) (FinGroup.inv n)
    have hn'_mem : N.mem n' = true := N.conj_mem (FinGroup.inv h) (N.inv_mem hn')
    refine ⟨n', (N.toSubgroup.mem_elems n').mpr hn'_mem, ?_⟩
    have hinv_eq : FinGroup.mul (FinGroup.inv n') (FinGroup.inv a) = FinGroup.inv h := by
      apply FinGroup.mul_left_cancel (a := n')
      rw [← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
      rw [ha_eq, FinGroup.inv_mul_rev]
      simp only [n', FinGroup.conj, FinGroup.inv_inv, FinGroup.mul_assoc,
                 FinGroup.mul_inv_cancel, FinGroup.mul_one]
    rw [hinv_eq]
    exact H.inv_mem hh

/-- Product Subgroup Cardinality Formula: |N * H| * |N ∩ H| = |N| * |H|. -/
theorem prodSubgroup_card (N : NormalSubgroup G) (H : Subgroup G) :
    (prodSubgroup N H).card * (interSubgroup N.toSubgroup H).card = N.toSubgroup.card * H.card := by
  let pairs := N.toSubgroup.elems.flatMap (fun n => H.elems.map (fun h => (n, h)))
  have hpairs_len : pairs.length = N.toSubgroup.card * H.card := by
    rw [list_flatMap_length_const _ _ H.card (fun _ _ => by simp [Subgroup.card])]
    rfl
  have hpairs_nd : pairs.Nodup := by
    suffices hgen : ∀ (ns : List G), ns.Nodup →
        (ns.flatMap (fun n => H.elems.map (fun h => (n, h)))).Nodup by
      exact hgen N.toSubgroup.elems N.toSubgroup.elems_nodup
    intro ns hns
    induction ns with
    | nil => simp
    | cons n rest ih =>
      rw [List.nodup_cons] at hns
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨nodup_map_of_inj (fun h => (n, h)) H.elems_nodup (fun a _ b _ h => by cases h; rfl),
              ih hns.2, ?_⟩
      intro p₁ hp₁ p₂ hp₂ hEq
      subst hEq
      rw [List.mem_map] at hp₁
      rw [List.mem_flatMap] at hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨n₂, hn₂, hp₂⟩
      rw [List.mem_map] at hp₂
      rcases hp₂ with ⟨_, _, heq⟩
      cases heq
      exact hns.1 hn₂
  have hfiber : ∀ x ∈ (prodSubgroup N H).elems,
      (pairs.filter (fun p => decide (FinGroup.mul p.1 p.2 = x))).length =
      (interSubgroup N.toSubgroup H).card := by
    intro x hx
    have hx' := ((prodSubgroup N H).mem_elems x).mp hx
    simp only [prodSubgroup, List.any_eq_true] at hx'
    rcases hx' with ⟨n₀, hn₀, hh₀⟩
    let h₀ := FinGroup.mul (FinGroup.inv n₀) x
    have hnh : FinGroup.mul n₀ h₀ = x := by
      simp [h₀, ← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
    have hn₀' : N.mem n₀ = true := (N.toSubgroup.mem_elems n₀).mp hn₀
    symm
    apply list_length_eq_of_bij
      (fun k => (FinGroup.mul n₀ k, FinGroup.mul (FinGroup.inv k) h₀))
      (interSubgroup N.toSubgroup H).elems_nodup
      (nodup_filter _ hpairs_nd)
    · intro a _ b _ hab
      have h1 : FinGroup.mul n₀ a = FinGroup.mul n₀ b := congrArg Prod.fst hab
      exact FinGroup.mul_left_cancel h1
    · intro k hk
      have hk' := ((interSubgroup N.toSubgroup H).mem_elems k).mp hk
      simp only [interSubgroup, Bool.and_eq_true] at hk'
      rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [pairs, List.mem_flatMap, List.mem_map]
        refine ⟨FinGroup.mul n₀ k, (N.toSubgroup.mem_elems _).mpr (N.mul_mem hn₀' hk'.1),
                FinGroup.mul (FinGroup.inv k) h₀, (H.mem_elems _).mpr (H.mul_mem (H.inv_mem hk'.2) hh₀), rfl⟩
      · simp only [decide_eq_true_eq]
        rw [FinGroup.mul_assoc, ← FinGroup.mul_assoc k, FinGroup.mul_inv_cancel, FinGroup.one_mul, hnh]
    · intro p hp
      rw [List.mem_filter] at hp
      rcases hp with ⟨hp_mem, hp_eq⟩
      have hpeq : FinGroup.mul p.1 p.2 = x := of_decide_eq_true hp_eq
      simp only [pairs, List.mem_flatMap, List.mem_map] at hp_mem
      rcases hp_mem with ⟨n₁, hn₁, h₁, hh₁, hp12⟩
      cases hp12
      have hn₁' := (N.toSubgroup.mem_elems n₁).mp hn₁
      have hh₁' := (H.mem_elems h₁).mp hh₁
      let k := FinGroup.mul (FinGroup.inv n₀) n₁
      have hkN : N.mem k = true := N.mul_mem (N.inv_mem hn₀') hn₁'
      have hk_eq_h : k = FinGroup.mul h₀ (FinGroup.inv h₁) := by
        apply FinGroup.mul_left_cancel (a := n₀)
        apply FinGroup.mul_right_cancel (c := h₁)
        simp only [k, ← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
        rw [FinGroup.mul_assoc (FinGroup.mul n₀ h₀) (FinGroup.inv h₁) h₁, FinGroup.inv_mul_cancel, FinGroup.mul_one]
        exact hpeq.trans hnh.symm
      have hkH : H.mem k = true := by
        rw [hk_eq_h]
        exact H.mul_mem hh₀ (H.inv_mem hh₁')
      refine ⟨k, ((interSubgroup N.toSubgroup H).mem_elems k).mpr (by simp [interSubgroup, hkN, hkH]), ?_⟩
      apply Prod.ext
      · simp only [k, ← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
      · simp only [hk_eq_h, FinGroup.inv_mul_rev, FinGroup.inv_inv,
                   FinGroup.mul_assoc, FinGroup.inv_mul_cancel, FinGroup.mul_one]
  let fibs := (prodSubgroup N H).elems.flatMap (fun x => pairs.filter (fun p => decide (FinGroup.mul p.1 p.2 = x)))
  have hfibs_len : fibs.length = (prodSubgroup N H).card * (interSubgroup N.toSubgroup H).card :=
    list_flatMap_length_const _ _ _ hfiber
  have hfibs_nd : fibs.Nodup := by
    suffices hgen : ∀ (xs : List G), xs.Nodup →
        (xs.flatMap (fun x => pairs.filter (fun p => decide (FinGroup.mul p.1 p.2 = x)))).Nodup by
      exact hgen (prodSubgroup N H).elems (prodSubgroup N H).elems_nodup
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rw [List.nodup_cons] at hxs
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨nodup_filter _ hpairs_nd, ih hxs.2, ?_⟩
      intro p₁ hp₁ p₂ hp₂ hEq
      subst hEq
      rw [List.mem_filter] at hp₁
      rw [List.mem_flatMap] at hp₂
      rcases hp₂ with ⟨x₂, hx₂, hp₂⟩
      rw [List.mem_filter] at hp₂
      have h1 : FinGroup.mul p₁.1 p₁.2 = x := of_decide_eq_true hp₁.2
      have h2 : FinGroup.mul p₁.1 p₁.2 = x₂ := of_decide_eq_true hp₂.2
      exact hxs.1 (h1 ▸ h2 ▸ hx₂)
  have hfibs_eq : ∀ p, p ∈ fibs ↔ p ∈ pairs := by
    intro p
    simp only [fibs, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp
      refine ⟨FinGroup.mul p.1 p.2, ?_, hp, rfl⟩
      rw [(prodSubgroup N H).mem_elems]
      simp only [prodSubgroup, List.any_eq_true]
      simp only [pairs, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨n, hn, h, hh, rfl⟩
      refine ⟨n, hn, ?_⟩
      simp only [← FinGroup.mul_assoc, FinGroup.inv_mul_cancel, FinGroup.one_mul]
      exact (H.mem_elems h).mp hh
  have heq := list_length_eq_of_nodup_equiv hfibs_nd hpairs_nd hfibs_eq
  rw [← hfibs_len, heq, hpairs_len]

/-! ### McKay's 1959 Proof of Cauchy's Theorem (for any subgroup H <= G) -/

def listProd (l : List G) : G :=
  l.foldl FinGroup.mul FinGroup.one

theorem listProd_nil : listProd ([] : List G) = FinGroup.one := rfl

theorem listProd_append (l₁ l₂ : List G) :
    listProd (l₁ ++ l₂) = FinGroup.mul (listProd l₁) (listProd l₂) := by
  have hfold : ∀ (acc : G) (l : List G), l.foldl FinGroup.mul acc = FinGroup.mul acc (listProd l) := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [listProd, FinGroup.mul_one]
    | cons a t ih =>
      simp only [List.foldl_cons, listProd, FinGroup.one_mul]
      rw [ih (FinGroup.mul acc a), ih a, FinGroup.mul_assoc]
  simp only [listProd, List.foldl_append]
  exact hfold _ l₂

theorem listProd_cons (a : G) (l : List G) :
    listProd (a :: l) = FinGroup.mul a (listProd l) := by
  have h : a :: l = [a] ++ l := rfl
  rw [h, listProd_append]
  simp [listProd, FinGroup.one_mul]

theorem listProd_replicate (k : Nat) (x : G) :
    listProd (List.replicate k x) = FinGroup.pow x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, listProd_cons, ih, FinGroup.pow_succ, FinGroup.pow_mul_comm_x]

def rot (l : List G) : List G :=
  match l with
  | [] => []
  | a :: t => t ++ [a]

def rotPow : Nat → List G → List G
  | 0, l => l
  | k + 1, l => rotPow k (rot l)

omit [FinGroup G] in
theorem rot_length (l : List G) : (rot l).length = l.length := by
  cases l <;> simp [rot]

omit [FinGroup G] in
theorem rotPow_length (k : Nat) (l : List G) : (rotPow k l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => simp only [rotPow, ih, rot_length]

omit [FinGroup G] in
theorem rotPow_add (a b : Nat) (l : List G) : rotPow (a + b) l = rotPow b (rotPow a l) := by
  induction a generalizing l with
  | zero => simp [rotPow]
  | succ a ih =>
    rw [Nat.succ_add, rotPow, rotPow]
    exact ih (rot l)

theorem rot_listProd_eq_one {l : List G} (h : listProd l = FinGroup.one) :
    listProd (rot l) = FinGroup.one := by
  cases l with
  | nil => exact h
  | cons a t =>
    simp only [rot, listProd_append]
    rw [listProd_cons] at h
    have hsingle : listProd [a] = a := by simp [listProd, FinGroup.one_mul]
    rw [hsingle]
    have h1 : listProd t = FinGroup.inv a := FinGroup.inv_unique h
    rw [h1, FinGroup.inv_mul_cancel]

omit [FinGroup G] in
theorem rotPow_len_eq_self (l : List G) : rotPow l.length l = l := by
  have hgen : ∀ (k : Nat) (u v : List G), u.length = k → rotPow k (u ++ v) = v ++ u := by
    intro k
    induction k with
    | zero =>
      intro u v hu
      cases u with
      | nil => simp [rotPow]
      | cons _ _ => simp at hu
    | succ k ih =>
      intro u v hu
      cases u with
      | nil => simp at hu
      | cons a u' =>
        simp only [List.cons_append, rotPow, rot, List.append_assoc]
        have hu' : u'.length = k := by simp at hu; omega
        rw [ih u' (v ++ [a]) hu', List.append_assoc]
        rfl
  have := hgen l.length l [] rfl
  simpa using this

omit [FinGroup G] in
theorem rot_eq_self_iff {l : List G} (hne : l ≠ []) :
    rot l = l ↔ ∃ x : G, l = List.replicate l.length x := by
  constructor
  · intro hrot
    cases l with
    | nil => exact absurd rfl hne
    | cons a t =>
      refine ⟨a, ?_⟩
      -- Show every element of a :: t equals a by checking indices
      have hidx : ∀ (i : Nat) (hi : i < (a :: t).length), (a :: t)[i] = a := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have h1 : (rot (a :: t))[i]'(by rw [rot_length]; omega) = (a :: t)[i]'(by omega) := by
            simp [hrot]
          have h2 : (rot (a :: t))[i]'(by rw [rot_length]; omega) = (a :: t)[i + 1]'hi := by
            simp only [rot]
            have hilt : i < t.length := by simp at hi; omega
            rw [List.getElem_append_left hilt]
            rfl
          rw [← h2, h1]
          exact ih (by omega)
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [hidx i hi1, List.getElem_replicate]
  · rintro ⟨x, hx⟩
    rw [hx]
    suffices hrep : ∀ m : Nat, rot (List.replicate m x) = List.replicate m x from hrep l.length
    intro m
    cases m with
    | zero => rfl
    | succ m =>
      simp only [List.replicate_succ, rot]
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [List.replicate_succ, List.cons_append, ihm]

/-- All lists of length k with elements in H.elems. -/
def tuplesOfLen (H : Subgroup G) : Nat → List (List G)
  | 0 => [[]]
  | k + 1 => H.elems.flatMap (fun a => (tuplesOfLen H k).map (fun t => a :: t))

theorem tuplesOfLen_length (H : Subgroup G) (k : Nat) :
    (tuplesOfLen H k).length = H.card ^ k := by
  induction k with
  | zero => simp [tuplesOfLen]
  | succ k ih =>
    simp only [tuplesOfLen]
    rw [list_flatMap_length_const _ _ (H.card ^ k) (fun _ _ => by simp [ih])]
    rw [Nat.pow_succ, Nat.mul_comm]
    rfl

theorem tuplesOfLen_nodup (H : Subgroup G) (k : Nat) : (tuplesOfLen H k).Nodup := by
  induction k with
  | zero => simp [tuplesOfLen]
  | succ k ih =>
    simp only [tuplesOfLen]
    suffices hgen : ∀ (as : List G), as.Nodup →
        (as.flatMap (fun a => (tuplesOfLen H k).map (fun t => a :: t))).Nodup by
      exact hgen H.elems H.elems_nodup
    intro as has
    induction as with
    | nil => simp
    | cons a rest ihr =>
      rw [List.nodup_cons] at has
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨nodup_map_of_inj (fun t => a :: t) ih (fun t₁ _ t₂ _ h => by cases h; rfl),
              ihr has.2, ?_⟩
      intro l₁ hl₁ l₂ hl₂ hEq
      subst hEq
      rw [List.mem_map] at hl₁
      rw [List.mem_flatMap] at hl₂
      rcases hl₁ with ⟨_, _, rfl⟩
      rcases hl₂ with ⟨a₂, ha₂, hl₂⟩
      rw [List.mem_map] at hl₂
      rcases hl₂ with ⟨_, _, heq⟩
      cases heq
      exact has.1 ha₂

theorem mem_tuplesOfLen (H : Subgroup G) (k : Nat) (l : List G) :
    l ∈ tuplesOfLen H k ↔ l.length = k ∧ ∀ x ∈ l, H.mem x = true := by
  induction k generalizing l with
  | zero =>
    simp only [tuplesOfLen, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [tuplesOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      rcases (ih t).mp ht with ⟨htlen, htmem⟩
      refine ⟨by simp [htlen], ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with hxa | hxt
      · exact hxa ▸ (H.mem_elems a).mp ha
      · exact htmem x hxt
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons hd tl =>
        refine ⟨hd, (H.mem_elems hd).mpr (hmem hd (by simp)), tl, ?_, rfl⟩
        rw [ih]
        exact ⟨by simp at hlen; omega, fun x hx => hmem x (by simp [hx])⟩

/-- McKay's Proof of Cauchy's Theorem: if prime p divides |H|, then H contains an element of order p. -/
theorem cauchy_theorem (H : Subgroup G) {p : Nat} (hp : isPrime p) (hdvd : p ∣ H.card) :
    ∃ y : G, H.mem y = true ∧ FinGroup.ord y = p := by
  have hp2 : 2 ≤ p := hp.1
  let X := (tuplesOfLen H (p - 1)).map (fun t => t ++ [FinGroup.inv (listProd t)])
  have hX_len : X.length = H.card ^ (p - 1) := by
    simp [X, tuplesOfLen_length]
  have hX_nd : X.Nodup := by
    apply nodup_map_of_inj _ (tuplesOfLen_nodup H (p - 1))
    intro t₁ _ t₂ _ heq
    have htake : t₁ ++ [FinGroup.inv (listProd t₁)] = t₂ ++ [FinGroup.inv (listProd t₂)] := heq
    exact (List.append_inj_left' htake rfl)
  have hH_prod : ∀ l : List G, (∀ x ∈ l, H.mem x = true) → H.mem (listProd l) = true := by
    intro l hl
    induction l with
    | nil => exact H.one_mem
    | cons a t ih =>
      rw [listProd_cons]
      exact H.mul_mem (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))
  have hmem_X : ∀ l : List G, l ∈ X ↔ l.length = p ∧ (∀ x ∈ l, H.mem x = true) ∧ listProd l = FinGroup.one := by
    intro l
    simp only [X, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases (mem_tuplesOfLen H (p - 1) t).mp ht with ⟨htlen, htmem⟩
      refine ⟨by simp [htlen]; omega, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxt | rfl
        · exact htmem x hxt
        · exact H.inv_mem (hH_prod t htmem)
      · rw [listProd_append]
        have hs : listProd [FinGroup.inv (listProd t)] = FinGroup.inv (listProd t) := by
          simp [listProd, FinGroup.one_mul]
        rw [hs, FinGroup.mul_inv_cancel]
    · rintro ⟨hlen, hmem, hprod⟩
      have hne : l ≠ [] := by intro h; subst h; simp at hlen; omega
      have hsplit_last : ∃ (t : List G) (a : G), l = t ++ [a] := by
        suffices hgen : ∀ m : List G, m ≠ [] → ∃ (t : List G) (a : G), m = t ++ [a] from hgen l hne
        intro m hm
        induction m with
        | nil => exact absurd rfl hm
        | cons hd tl ihm =>
          cases tl with
          | nil => exact ⟨[], hd, rfl⟩
          | cons hd2 tl2 =>
            rcases ihm (by simp) with ⟨t', a', ht'⟩
            exact ⟨hd :: t', a', by rw [ht']; rfl⟩
      rcases hsplit_last with ⟨t, a, hl_eq⟩
      have ht_len : t.length = p - 1 := by
        have := congrArg List.length hl_eq
        simp at this; omega
      have ht_mem : ∀ x ∈ t, H.mem x = true := by
        intro x hx; exact hmem x (by rw [hl_eq]; simp [hx])
      have ha_eq : a = FinGroup.inv (listProd t) := by
        rw [hl_eq, listProd_append] at hprod
        have hs : listProd [a] = a := by simp [listProd, FinGroup.one_mul]
        rw [hs] at hprod
        exact FinGroup.inv_unique hprod
      refine ⟨t, (mem_tuplesOfLen H (p - 1) t).mpr ⟨ht_len, ht_mem⟩, ?_⟩
      rw [← ha_eq, ← hl_eq]
  have hrot_X : ∀ l ∈ X, rot l ∈ X := by
    intro l hl
    rcases (hmem_X l).mp hl with ⟨hlen, hmem, hprod⟩
    rw [hmem_X]
    refine ⟨by rw [rot_length, hlen], ?_, rot_listProd_eq_one hprod⟩
    intro z hz
    cases l with
    | nil => simp [rot] at hz
    | cons a t =>
      simp only [rot, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzt | hza
      · exact hmem z (by simp [hzt])
      · exact hza ▸ hmem a (by simp)
  have hrotPow_X : ∀ k, ∀ l ∈ X, rotPow k l ∈ X := by
    intro k
    induction k with
    | zero => intro l hl; exact hl
    | succ k ih => intro l hl; exact ih (rot l) (hrot_X l hl)
  let fixed := X.filter (fun l => decide (rot l = l))
  let nonfixed := X.filter (fun l => decide (rot l ≠ l))
  have hsplit : fixed.length + nonfixed.length = X.length := by
    have := list_filter_compl_length X (fun l => decide (rot l = l))
    have hnf : X.filter (fun l => !decide (rot l = l)) = nonfixed := by
      simp [nonfixed]
    rw [hnf] at this
    exact this
  -- Every orbit in nonfixed has size exactly p!
  let rel : List G → List G → Bool := fun l₁ l₂ =>
    (List.range p).any (fun k => decide (rotPow k l₁ = l₂))
  have hp_dvd_nf : p ∣ nonfixed.length := by
    apply list_card_partition_dvd (nodup_filter _ hX_nd) rel
    · intro l _
      simp only [rel, List.any_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨0, by omega, rfl⟩
    · intro l₁ hl₁ l₂ _ h12
      simp only [rel, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h12 ⊢
      rcases h12 with ⟨k, hk, rfl⟩
      have hlen1 : l₁.length = p := ((hmem_X l₁).mp (List.mem_filter.mp hl₁).1).1
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨0, by omega, rfl⟩
      · refine ⟨p - k, by omega, ?_⟩
        rw [← rotPow_add, Nat.add_sub_of_le (by omega), ← hlen1, rotPow_len_eq_self]
    · intro l₁ hl₁ l₂ _ l₃ _ h12 h23
      simp only [rel, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h12 h23 ⊢
      rcases h12 with ⟨k₁, _, rfl⟩
      rcases h23 with ⟨k₂, _, rfl⟩
      have hlen1 : l₁.length = p := ((hmem_X l₁).mp (List.mem_filter.mp hl₁).1).1
      rw [← rotPow_add]
      refine ⟨(k₁ + k₂) % p, Nat.mod_lt _ (by omega), ?_⟩
      have hdiv : k₁ + k₂ = p * ((k₁ + k₂) / p) + (k₁ + k₂) % p := (Nat.div_add_mod _ _).symm
      have hrot_mul : ∀ m, rotPow (p * m) l₁ = l₁ := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Nat.mul_succ, rotPow_add, ihm, ← hlen1, rotPow_len_eq_self]
      conv => rhs; rw [hdiv, rotPow_add, hrot_mul]
    · intro l hl
      have hlX : l ∈ X := (List.mem_filter.mp hl).1
      have hrot_ne : rot l ≠ l := of_decide_eq_true (List.mem_filter.mp hl).2
      have hlen : l.length = p := ((hmem_X l).mp hlX).1
      -- Bijection k ∈ range p ↦ rotPow k l onto nonfixed.filter (rel l)
      symm
      have hlen_range : (List.range p).length = p := List.length_range
      rw [← hlen_range]
      apply list_length_eq_of_bij (fun k => rotPow k l) List.nodup_range
        (nodup_filter _ (nodup_filter _ hX_nd))
      · intro i hi j hj heq
        rw [List.mem_range] at hi hj
        apply Classical.byContradiction
        intro hne
        -- Show if rotPow d l = l with 0 < d < p then rot l = l (since gcd(d, p) = 1!)
        have hstep : ∀ d, 0 < d → d < p → rotPow d l = l → False := by
          intro d hd0 hdp hrot_d
          have hcop : Nat.gcd d p = 1 := by
            rcases hp.2 _ (Nat.gcd_dvd_right d p) with h1 | h2
            · exact h1
            · exfalso
              have := Nat.le_of_dvd hd0 (h2 ▸ Nat.gcd_dvd_left d p)
              omega
          -- By Bezout / repeated subtraction: minimal positive period divides both d and p!
          -- Simpler: let m be the least 1 ≤ m ≤ p with rotPow m l = l; then m | p and m ≤ d < p, so m = 1!
          have hex_m : ∃ m, 1 ≤ m ∧ m ≤ d ∧ rotPow m l = l ∧ ∀ r, 1 ≤ r → r < m → rotPow r l ≠ l := by
            suffices haux : ∀ k, k ≤ d → (∃ r, 1 ≤ r ∧ r ≤ k ∧ rotPow r l = l) →
                ∃ m, 1 ≤ m ∧ m ≤ k ∧ rotPow m l = l ∧ ∀ r, 1 ≤ r → r < m → rotPow r l ≠ l by
              exact haux d (Nat.le_refl d) ⟨d, by omega, Nat.le_refl d, hrot_d⟩
            intro k
            induction k with
            | zero => rintro _ ⟨r, hr1, hr2, _⟩; omega
            | succ k ihk =>
              intro _ ⟨r, hr1, hr2, hrr⟩
              by_cases hprev : ∃ r', 1 ≤ r' ∧ r' ≤ k ∧ rotPow r' l = l
              · rcases ihk (by omega) hprev with ⟨m, hm1, hm2, hm3, hm4⟩
                exact ⟨m, hm1, by omega, hm3, hm4⟩
              · refine ⟨k + 1, by omega, Nat.le_refl _, ?_, ?_⟩
                · have hrk : r = k + 1 := by
                    by_cases hle : r ≤ k
                    · exact absurd ⟨r, hr1, hle, hrr⟩ hprev
                    · omega
                  exact hrk ▸ hrr
                · intro r' hr'1 hr'2 hrr'
                  exact hprev ⟨r', hr'1, by omega, hrr'⟩
          rcases hex_m with ⟨m, hm1, hmd, hrm, hmin⟩
          have hm_dvd_p : m ∣ p := by
            have hdiv : p = m * (p / m) + p % m := (Nat.div_add_mod p m).symm
            have hmul_m : ∀ q, rotPow (m * q) l = l := by
              intro q
              induction q with
              | zero => rfl
              | succ q ihq => rw [Nat.mul_succ, rotPow_add, ihq, hrm]
            have hrem : rotPow (p % m) l = l := by
              have h1 : rotPow p l = l := hlen ▸ rotPow_len_eq_self l
              rw [hdiv, rotPow_add, hmul_m] at h1
              exact h1
            have hlt : p % m < m := Nat.mod_lt p (by omega)
            by_cases h0 : p % m = 0
            · exact Nat.dvd_of_mod_eq_zero h0
            · exact absurd hrem (hmin (p % m) (by omega) hlt)
          rcases hp.2 m hm_dvd_p with hm_one | hm_p
          · rw [hm_one] at hrm
            exact hrot_ne hrm
          · omega
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · apply hstep (j - i) (by omega) (by omega)
          have h1 := congrArg (rotPow (p - i)) heq
          rw [← rotPow_add, ← rotPow_add, Nat.add_sub_of_le (by omega)] at h1
          have heq_idx : j + (p - i) = p + (j - i) := by omega
          rw [heq_idx, rotPow_add, ← hlen, rotPow_len_eq_self] at h1
          exact h1.symm
        · apply hstep (i - j) (by omega) (by omega)
          have h1 := congrArg (rotPow (p - j)) heq
          rw [← rotPow_add, ← rotPow_add, Nat.add_sub_of_le (by omega)] at h1
          have heq_idx : i + (p - j) = p + (i - j) := by omega
          rw [heq_idx, rotPow_add, ← hlen, rotPow_len_eq_self] at h1
          exact h1
      · intro k hk
        rw [List.mem_range] at hk
        rw [List.mem_filter, List.mem_filter]
        refine ⟨⟨hrotPow_X k l hlX, ?_⟩, ?_⟩
        · simp only [decide_eq_true_eq]
          intro hfix
          -- If rot (rotPow k l) = rotPow k l, apply rotPow (p - k) to get rot l = l
          have h1 : rotPow (k + 1) l = rotPow k l := by
            rw [rotPow_add]; exact hfix
          have h2 := congrArg (rotPow (p - k)) h1
          rw [← rotPow_add, ← rotPow_add, Nat.add_sub_of_le (by omega)] at h2
          have heq_idx : k + 1 + (p - k) = p + 1 := by omega
          rw [heq_idx, rotPow_add, ← hlen, rotPow_len_eq_self] at h2
          exact hrot_ne h2
        · simp only [rel, List.any_eq_true, List.mem_range, decide_eq_true_eq]
          exact ⟨k, hk, rfl⟩
      · intro l₂ hl₂
        rw [List.mem_filter] at hl₂
        simp only [rel, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hl₂
        rcases hl₂.2 with ⟨k, hk, rfl⟩
        exact ⟨k, List.mem_range.mpr hk, rfl⟩
  -- p divides X.length = H.card^(p-1) (since p - 1 >= 1 and p | H.card)
  have hp_dvd_X : p ∣ X.length := by
    rw [hX_len]
    have hpm1 : p - 1 = (p - 2) + 1 := by omega
    rw [hpm1, Nat.pow_succ]
    exact Nat.dvd_mul_left_of_dvd hdvd _
  have hp_dvd_fixed : p ∣ fixed.length := by
    have hsub : fixed.length = X.length - nonfixed.length := by omega
    rw [hsub]
    exact Nat.dvd_sub hp_dvd_X hp_dvd_nf
  -- [1, 1, ..., 1] ∈ fixed
  let ones := List.replicate p (FinGroup.one : G)
  have hones_X : ones ∈ X := by
    rw [hmem_X]
    refine ⟨List.length_replicate, ?_, ?_⟩
    · intro x hx
      rw [List.mem_replicate] at hx
      exact hx.2 ▸ H.one_mem
    · rw [listProd_replicate, FinGroup.one_pow]
  have hones_fixed : ones ∈ fixed := by
    rw [List.mem_filter]
    refine ⟨hones_X, ?_⟩
    simp only [decide_eq_true_eq]
    exact (rot_eq_self_iff (by intro h; have := congrArg List.length h; simp [ones] at this; omega)).mpr
      ⟨FinGroup.one, by simp [ones]⟩
  have hfixed_pos : 0 < fixed.length := List.length_pos_of_mem hones_fixed
  have hfixed_ge_p : p ≤ fixed.length := Nat.le_of_dvd hfixed_pos hp_dvd_fixed
  -- So there exists another element l ∈ fixed with l ≠ ones!
  have hex_other : ∃ l ∈ fixed, l ≠ ones := by
    apply Classical.byContradiction
    intro hno
    have hsub : ∀ l ∈ fixed, l ∈ [ones] := by
      intro l hl
      rw [List.mem_singleton]
      apply Classical.byContradiction
      intro hne
      exact hno ⟨l, hl, hne⟩
    have hle : fixed.length ≤ ([ones] : List (List G)).length :=
      list_length_le_of_nodup_subset (nodup_filter _ hX_nd) hsub
    simp only [List.length_singleton] at hle
    omega
  rcases hex_other with ⟨l, hl_fix, hl_ne⟩
  have hlX : l ∈ X := (List.mem_filter.mp hl_fix).1
  have hl_rot : rot l = l := of_decide_eq_true (List.mem_filter.mp hl_fix).2
  rcases (hmem_X l).mp hlX with ⟨hlen, hmem, hprod⟩
  have hne_nil : l ≠ [] := by intro h; subst h; simp at hlen; omega
  rcases (rot_eq_self_iff hne_nil).mp hl_rot with ⟨y, hy⟩
  rw [hlen] at hy
  have hy_ne_one : y ≠ FinGroup.one := by
    intro hy1
    apply hl_ne
    rw [hy, hy1]
  have hy_mem : H.mem y = true := by
    apply hmem y
    rw [hy, List.mem_replicate]
    exact ⟨by omega, rfl⟩
  have hy_pow : FinGroup.pow y p = FinGroup.one := by
    rw [hy, listProd_replicate] at hprod
    exact hprod
  have hy_ord_dvd : FinGroup.ord y ∣ p := (FinGroup.ord_dvd_iff y p).mpr hy_pow
  rcases hp.2 _ hy_ord_dvd with h1 | hp_eq
  · exact absurd ((FinGroup.ord_eq_one_iff y).mp h1) hy_ne_one
  · exact ⟨y, hy_mem, hp_eq⟩

end GroupTheory

/-! ## Section 4: General Structural Obstructions for Kourovka 21.2 & Prime-Order Simple Groups -/

section GeneralObstructions

variable {G S : Type} [FinGroup G] [FinGroup S]

/-- 1. Equal group orders: |G| = |S|. -/
theorem strongDom_card_eq (h : StrongDom G S) : FinGroup.card G = FinGroup.card S := by
  exact list_length_eq_of_bij h.f FinGroup.elems_nodup FinGroup.elems_nodup
    (fun x _ y _ hxy => h.inj x y hxy)
    (fun x _ => FinGroup.elems_complete _)
    (fun y _ => by rcases h.surj y with ⟨x, rfl⟩; exact ⟨x, FinGroup.elems_complete x, rfl⟩)

/-- 2. Identity preservation: f(1_G) = 1_S. -/
theorem strongDom_map_one (h : StrongDom G S) : h.f FinGroup.one = FinGroup.one := by
  rcases h.surj FinGroup.one with ⟨z, hz⟩
  have hdvd : FinGroup.ord z ∣ FinGroup.ord (FinGroup.one : S) := hz ▸ h.ord_dvd z
  have hone : FinGroup.ord (FinGroup.one : S) = 1 := (FinGroup.ord_eq_one_iff _).mpr rfl
  rw [hone] at hdvd
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hpos := FinGroup.ord_pos z
  have hz1 : z = FinGroup.one := (FinGroup.ord_eq_one_iff z).mp (by omega)
  exact hz1 ▸ hz

/-- 3. Spectrum inclusion: every element order of G occurs in S (ω(G) ⊆ ω(S)). -/
theorem strongDom_spectrum_subset (h : StrongDom G S) (x : G) :
    ∃ y : S, FinGroup.ord y = FinGroup.ord x := by
  have hdvd := h.ord_dvd x
  exact ⟨FinGroup.pow (h.f x) (FinGroup.ord (h.f x) / FinGroup.ord x),
         FinGroup.ord_pow_dvd (h.f x) hdvd (FinGroup.ord_pos x)⟩

/-- 4. Prime set equality: π(G) = π(S). -/
theorem strongDom_prime_set_eq (h : StrongDom G S) (p : Nat) :
    (isPrime p ∧ p ∣ FinGroup.card G) ↔ (isPrime p ∧ p ∣ FinGroup.card S) := by
  rw [strongDom_card_eq h]

/-- 5. Gruenberg-Kegel prime graph inclusion: Γ(G) ⊆ Γ(S). -/
theorem strongDom_prime_graph_subgraph (h : StrongDom G S) {p q : Nat}
    (hex : ∃ x : G, FinGroup.ord x = p * q) :
    ∃ y : S, FinGroup.ord y = p * q := by
  rcases hex with ⟨x, hx⟩
  rcases strongDom_spectrum_subset h x with ⟨y, hy⟩
  exact ⟨y, hy.trans hx⟩

/-- 6. Upper-set counting bound: for any divisor-upward-closed predicate U,
       |{x ∈ G : U(|x|)}| ≤ |{y ∈ S : U(|y|)}|. -/
theorem strongDom_upper_set_bound (h : StrongDom G S) (U : Nat → Bool)
    (hup : ∀ a b : Nat, a ∣ b → U a = true → U b = true) :
    (FinGroup.elems.filter (fun x : G => U (FinGroup.ord x))).length ≤
    (FinGroup.elems.filter (fun y : S => U (FinGroup.ord y))).length := by
  apply list_length_le_of_inj h.f (nodup_filter _ FinGroup.elems_nodup)
    (fun x _ y _ hxy => h.inj x y hxy)
  intro x hx
  rw [List.mem_filter] at hx ⊢
  exact ⟨FinGroup.elems_complete _, hup _ _ (h.ord_dvd x) hx.2⟩

/-- 7. Torsion lower bound: for every d >= 1, |{x ∈ G : x^d = 1}| >= |{y ∈ S : y^d = 1}|. -/
theorem strongDom_torsion_ge (h : StrongDom G S) (d : Nat) :
    (FinGroup.elems.filter (fun y : S => decide (FinGroup.pow y d = FinGroup.one))).length ≤
    (FinGroup.elems.filter (fun x : G => decide (FinGroup.pow x d = FinGroup.one))).length := by
  -- Use inverse of f via Classical.choose on h.surj
  let g : S → G := fun y => Classical.choose (h.surj y)
  have hfg : ∀ y : S, h.f (g y) = y := fun y => Classical.choose_spec (h.surj y)
  apply list_length_le_of_inj g (nodup_filter _ FinGroup.elems_nodup)
  · intro y₁ _ y₂ _ hgy
    have := congrArg h.f hgy
    rw [hfg, hfg] at this
    exact this
  · intro y hy
    rw [List.mem_filter] at hy ⊢
    refine ⟨FinGroup.elems_complete _, ?_⟩
    simp only [decide_eq_true_eq] at hy ⊢
    rw [← FinGroup.ord_dvd_iff] at hy ⊢
    have hord : FinGroup.ord (g y) ∣ FinGroup.ord y := by
      have := h.ord_dvd (g y)
      rwa [hfg y] at this
    exact Nat.dvd_trans hord hy.2

/-- 8. Element-order power-sum dominance: ψ_k(G) ≤ ψ_k(S) for all k >= 1. -/
theorem strongDom_psi_pow_le (h : StrongDom G S) (k : Nat) :
    (FinGroup.elems.map (fun x : G => (FinGroup.ord x) ^ k)).sum ≤
    (FinGroup.elems.map (fun y : S => (FinGroup.ord y) ^ k)).sum := by
  have hle : (FinGroup.elems.map (fun x : G => (FinGroup.ord x) ^ k)).sum ≤
             (FinGroup.elems.map (fun x : G => (FinGroup.ord (h.f x)) ^ k)).sum := by
    apply list_sum_map_le
    intro x _
    exact Nat.pow_le_pow_left (Nat.le_of_dvd (FinGroup.ord_pos _) (h.ord_dvd x)) k
  have hsum_eq : (FinGroup.elems.map (fun x : G => (FinGroup.ord (h.f x)) ^ k)).sum =
                 (FinGroup.elems.map (fun y : S => (FinGroup.ord y) ^ k)).sum := by
    have hcomp : FinGroup.elems.map (fun x : G => (FinGroup.ord (h.f x)) ^ k) =
                 (FinGroup.elems.map h.f).map (fun y : S => (FinGroup.ord y) ^ k) := by
      rw [List.map_map]; rfl
    rw [hcomp]
    apply list_sum_map_eq_of_perm_nodup
      (nodup_map_of_inj h.f FinGroup.elems_nodup (fun x _ y _ hxy => h.inj x y hxy))
      FinGroup.elems_nodup
    intro y
    rw [List.mem_map]
    constructor
    · intro _; exact FinGroup.elems_complete y
    · intro _; rcases h.surj y with ⟨x, rfl⟩; exact ⟨x, FinGroup.elems_complete x, rfl⟩
  omega

/-- Theorem A: Complete resolution of Kourovka 21.2 for all abelian finite simple groups C_p (p prime). -/
theorem kourovka_21_2_prime_order (h : StrongDom G S) (hp : isPrime (FinGroup.card S)) :
    IsSimple G := by
  have hcard : FinGroup.card G = FinGroup.card S := strongDom_card_eq h
  refine ⟨by have := hp.1; omega, ?_⟩
  intro N
  have hdvd : N.toSubgroup.card ∣ FinGroup.card S := hcard ▸ lagrange_dvd N.toSubgroup
  rcases hp.2 _ hdvd with h1 | hfull
  · left
    intro x hx
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ N.toSubgroup.card := by
      have hsub : ∀ z ∈ [FinGroup.one, x], z ∈ N.toSubgroup.elems := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact (N.toSubgroup.mem_elems _).mpr N.one_mem
        · exact (N.toSubgroup.mem_elems _).mpr hx
      have hnd : ([FinGroup.one, x] : List G).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        exact ⟨by simp; intro h; exact hne h.symm, by simp, List.nodup_nil⟩
      exact list_length_le_of_nodup_subset hnd hsub
    omega
  · right
    intro x
    apply Classical.byContradiction
    intro hx
    have hne_mem : x ∉ N.toSubgroup.elems := by
      intro hmem
      exact hx ((N.toSubgroup.mem_elems x).mp hmem)
    have hlt : N.toSubgroup.card < FinGroup.card G := by
      have hsub : ∀ z ∈ N.toSubgroup.elems, z ∈ FinGroup.elems.filter (fun y => decide (y ≠ x)) := by
        intro z hz
        rw [List.mem_filter]
        refine ⟨FinGroup.elems_complete z, ?_⟩
        have hzx : z ≠ x := fun h => hne_mem (h ▸ hz)
        simp [hzx]
      have hle := list_length_le_of_nodup_subset N.toSubgroup.elems_nodup hsub
      have hlt' := list_filter_not_eq_length_lt (FinGroup.elems_complete x)
      exact Nat.lt_of_le_of_lt hle hlt'
    omega

end GeneralObstructions


/-! ## Section 5: Simplicity Theorem under the PSL(2, 2^f) Order Partition -/

section PSL2EvenSimplicity

/-- Exact order-partition signature of PSL(2, q) for q = 2^f (f >= 2). -/
structure PSL2EvenOrderPartition (S : Type) [FinGroup S] (f : Nat) : Prop where
  hf : 2 ≤ f
  card_eq : FinGroup.card S = 2 ^ f * (2 ^ f - 1) * (2 ^ f + 1)
  ord_cases : ∀ y : S, y ≠ FinGroup.one →
    FinGroup.ord y = 2 ∨
    (1 < FinGroup.ord y ∧ FinGroup.ord y ∣ 2 ^ f - 1) ∨
    (1 < FinGroup.ord y ∧ FinGroup.ord y ∣ 2 ^ f + 1)
  count_two : (FinGroup.elems.filter (fun y : S => decide (FinGroup.ord y = 2))).length =
    2 ^ f * 2 ^ f - 1

/-- Key arithmetic lemma: if k*r = q + a*(q+1) + b*(q-1) with k | (q+1), r | (q-1),
    q >= 4 even, k > 1, r >= 1, then k = q + 1 and r = q - 1. -/
theorem psl2_even_normal_arith {q k r a b : Nat}
    (hq : 4 ≤ q) (heven : 2 ∣ q)
    (hk_dvd : k ∣ q + 1) (hr_dvd : r ∣ q - 1)
    (hk_gt1 : 1 < k) (hr_pos : 0 < r)
    (heq : k * r = q + a * (q + 1) + b * (q - 1)) :
    k = q + 1 ∧ r = q - 1 := by
  have hk_odd : ¬ (2 ∣ k) := fun h => not_two_dvd_add_one heven (Nat.dvd_trans h hk_dvd)
  have hr_odd : ¬ (2 ∣ r) := fun h => not_two_dvd_sub_one (by omega) heven (Nat.dvd_trans h hr_dvd)
  -- Step 1: k | (2*b + 1), hence 2*b + 1 >= k
  have hk_dvd_2b1 : k ∣ 2 * b + 1 := by
    -- Note: k * r + (2*b + 1) = (a + b + 1) * (q + 1)
    have hid : k * r + (2 * b + 1) = (a + b + 1) * (q + 1) := by
      have h1 : b * (q - 1) + 2 * b = b * (q + 1) := by
        have : q - 1 + 2 = q + 1 := by omega
        calc b * (q - 1) + 2 * b = b * (q - 1) + b * 2 := by rw [Nat.mul_comm 2 b]
          _ = b * (q - 1 + 2) := (Nat.mul_add b (q - 1) 2).symm
          _ = b * (q + 1) := by rw [this]
      calc k * r + (2 * b + 1)
          = (q + a * (q + 1) + b * (q - 1)) + (2 * b + 1) := by rw [heq]
        _ = (q + 1) + a * (q + 1) + (b * (q - 1) + 2 * b) := by omega
        _ = 1 * (q + 1) + a * (q + 1) + b * (q + 1) := by rw [Nat.one_mul, h1]
        _ = (1 + a + b) * (q + 1) := by rw [Nat.add_mul, Nat.add_mul]
        _ = (a + b + 1) * (q + 1) := by congr 1; omega
    have hdiv_rhs : k ∣ (a + b + 1) * (q + 1) := Nat.dvd_mul_left_of_dvd hk_dvd (a + b + 1)
    have hdiv_kr : k ∣ k * r := Nat.dvd_mul_right k r
    have hsub : k ∣ ((a + b + 1) * (q + 1) - k * r) := Nat.dvd_sub hdiv_rhs hdiv_kr
    have hval : (a + b + 1) * (q + 1) - k * r = 2 * b + 1 := by omega
    rwa [hval] at hsub
  have h2b_ge : k ≤ 2 * b + 1 := Nat.le_of_dvd (by omega) hk_dvd_2b1
  -- Step 2: r | (2*a + 1), hence 2*a + 1 >= r
  have hr_dvd_2a1 : r ∣ 2 * a + 1 := by
    -- Note: k * r = (a + b + 1) * (q - 1) + (2*a + 1)
    have hid : k * r = (a + b + 1) * (q - 1) + (2 * a + 1) := by
      have h1 : a * (q + 1) = a * (q - 1) + 2 * a := by
        have : q + 1 = (q - 1) + 2 := by omega
        calc a * (q + 1) = a * ((q - 1) + 2) := by rw [this]
          _ = a * (q - 1) + a * 2 := Nat.mul_add a (q - 1) 2
          _ = a * (q - 1) + 2 * a := by rw [Nat.mul_comm a 2]
      calc k * r
          = q + a * (q + 1) + b * (q - 1) := heq
        _ = (q - 1) + 1 + (a * (q - 1) + 2 * a) + b * (q - 1) := by rw [h1]; omega
        _ = (1 * (q - 1) + a * (q - 1) + b * (q - 1)) + (2 * a + 1) := by rw [Nat.one_mul]; omega
        _ = (1 + a + b) * (q - 1) + (2 * a + 1) := by rw [Nat.add_mul, Nat.add_mul]
        _ = (a + b + 1) * (q - 1) + (2 * a + 1) := by congr 2; omega
    have hdiv_kr : r ∣ k * r := Nat.dvd_mul_left r k
    have hdiv_term : r ∣ (a + b + 1) * (q - 1) := Nat.dvd_mul_left_of_dvd hr_dvd (a + b + 1)
    have hsub : r ∣ (k * r - (a + b + 1) * (q - 1)) := Nat.dvd_sub hdiv_kr hdiv_term
    have hval : k * r - (a + b + 1) * (q - 1) = 2 * a + 1 := by omega
    rwa [hval] at hsub
  have h2a_ge : r ≤ 2 * a + 1 := Nat.le_of_dvd (by omega) hr_dvd_2a1
  -- Step 3: Multiply heq by 2 and substitute 2a >= r - 1 and 2b >= k - 1:
  -- 2*k*r = 2*q + 2*a*(q+1) + 2*b*(q-1) >= 2*q + (r-1)*(q+1) + (k-1)*(q-1)
  have h2kr : 2 * k * r ≥ 2 * q + (r - 1) * (q + 1) + (k - 1) * (q - 1) := by
    have h1 : (r - 1) * (q + 1) ≤ (2 * a) * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
    have h2 : (k - 1) * (q - 1) ≤ (2 * b) * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
    have h3 : 2 * k * r = 2 * q + 2 * a * (q + 1) + 2 * b * (q - 1) := by
      calc 2 * k * r = 2 * (k * r) := by rw [Nat.mul_assoc]
        _ = 2 * (q + a * (q + 1) + b * (q - 1)) := by rw [heq]
        _ = 2 * q + 2 * (a * (q + 1)) + 2 * (b * (q - 1)) := by rw [Nat.mul_add, Nat.mul_add]
        _ = 2 * q + 2 * a * (q + 1) + 2 * b * (q - 1) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  -- Simplify RHS: 2*q + (r-1)*(q+1) + (k-1)*(q-1) = r*(q+1) + k*(q-1)
  have hrhs_eq : 2 * q + (r - 1) * (q + 1) + (k - 1) * (q - 1) = r * (q + 1) + k * (q - 1) := by
    have hr1 : (r - 1) * (q + 1) + (q + 1) = r * (q + 1) := by
      calc (r - 1) * (q + 1) + (q + 1) = (r - 1) * (q + 1) + 1 * (q + 1) := by rw [Nat.one_mul]
        _ = (r - 1 + 1) * (q + 1) := (Nat.add_mul _ _ _).symm
        _ = r * (q + 1) := by rw [Nat.sub_add_cancel (by omega)]
    have hk1 : (k - 1) * (q - 1) + (q - 1) = k * (q - 1) := by
      calc (k - 1) * (q - 1) + (q - 1) = (k - 1) * (q - 1) + 1 * (q - 1) := by rw [Nat.one_mul]
        _ = (k - 1 + 1) * (q - 1) := (Nat.add_mul _ _ _).symm
        _ = k * (q - 1) := by rw [Nat.sub_add_cancel (by omega)]
    omega
  rw [hrhs_eq] at h2kr
  -- Now we have: r * (q + 1) + k * (q - 1) <= 2 * k * r
  have hk_eq : k = q + 1 := by
    rcases hk_dvd with ⟨u, hu⟩
    have hu_pos : 0 < u := by
      cases u with
      | zero => simp at hu
      | succ _ => exact Nat.succ_pos _
    have hu_odd : ¬ (2 ∣ u) := fun h => not_two_dvd_add_one heven (by rw [hu]; exact Nat.dvd_mul_left_of_dvd h k)
    by_cases hu1 : u = 1
    · rw [hu, hu1, Nat.mul_one]
    · -- Since u is odd and u >= 2, u >= 3, so q + 1 = k * u >= 3 * k!
      have hu3 : 3 ≤ u := by
        by_cases hu2 : u = 2
        · exfalso; exact hu_odd (hu2 ▸ Nat.dvd_refl 2)
        · omega
      have h3k : 3 * k ≤ q + 1 := by
        rw [hu]
        calc 3 * k = k * 3 := Nat.mul_comm 3 k
          _ ≤ k * u := Nat.mul_le_mul_left k hu3
      have hmul : r * (3 * k) ≤ r * (q + 1) := Nat.mul_le_mul_left r h3k
      have h3kr : r * (3 * k) = 2 * k * r + k * r := by
        calc r * (3 * k) = (2 + 1) * (k * r) := by rw [Nat.mul_comm r (3 * k), Nat.mul_assoc]
          _ = 2 * (k * r) + 1 * (k * r) := Nat.add_mul 2 1 (k * r)
          _ = 2 * k * r + k * r := by rw [Nat.one_mul, ← Nat.mul_assoc]
      have hkr_pos : 0 < k * r := Nat.mul_pos (by omega) hr_pos
      have hkqm1_pos : 0 < k * (q - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  have hr_eq : r = q - 1 := by
    rw [hk_eq] at h2kr
    -- h2kr : r * (q + 1) + (q + 1) * (q - 1) <= 2 * (q + 1) * r
    have h2eq : 2 * (q + 1) * r = r * (q + 1) + r * (q + 1) := by
      rw [Nat.mul_comm (2 * (q + 1)) r, Nat.mul_left_comm, Nat.two_mul, Nat.mul_add]
    rw [h2eq] at h2kr
    have hle1 : (q + 1) * (q - 1) ≤ r * (q + 1) := by omega
    rw [Nat.mul_comm r (q + 1)] at hle1
    have hge : q - 1 ≤ r := Nat.le_of_mul_le_mul_left hle1 (by omega)
    have hle2 : r ≤ q - 1 := Nat.le_of_dvd (by omega) hr_dvd
    omega
  exact ⟨hk_eq, hr_eq⟩

/-- Main Structural Engine: Any finite group G strongly dominated by a group S
    with the exact PSL(2, 2^f) order partition (f >= 2) MUST BE SIMPLE! -/
theorem kourovka_21_2_of_psl2_even_partition {G S : Type} [FinGroup G] [FinGroup S]
    {f : Nat} (hpart : PSL2EvenOrderPartition S f) (hdom : StrongDom G S) :
    IsSimple G := by
  let q := 2 ^ f
  have hf2 : 2 ≤ f := hpart.hf
  have hq4 : 4 ≤ q := pow_two_ge_four hf2
  have hq_even : 2 ∣ q := two_dvd_pow_two (by omega)
  have hcop_q_m : Nat.gcd q (q - 1) = 1 := pow_two_coprime_sub_one (by omega)
  have hcop_q_p : Nat.gcd q (q + 1) = 1 := pow_two_coprime_add_one
  have hcop_m_p : Nat.gcd (q - 1) (q + 1) = 1 := sub_one_coprime_add_one_of_even (by omega) hq_even
  have hcardG : FinGroup.card G = q * (q - 1) * (q + 1) :=
    (strongDom_card_eq hdom).trans hpart.card_eq
  -- Step 1: Classify every non-identity element order of G into D_2, D_-, D_+
  have hG_ord_cases : ∀ x : G, x ≠ FinGroup.one →
      FinGroup.ord x = 2 ∨
      (1 < FinGroup.ord x ∧ FinGroup.ord x ∣ q - 1) ∨
      (1 < FinGroup.ord x ∧ FinGroup.ord x ∣ q + 1) := by
    intro x hx
    have hfx_ne : hdom.f x ≠ FinGroup.one := by
      intro h1
      apply hx
      exact hdom.inj x FinGroup.one (h1.trans (strongDom_map_one hdom).symm)
    have hx_gt1 : 1 < FinGroup.ord x := by
      have hpos := FinGroup.ord_pos x
      have hne1 : FinGroup.ord x ≠ 1 := fun h1 => hx ((FinGroup.ord_eq_one_iff x).mp h1)
      omega
    have hdvd := hdom.ord_dvd x
    rcases hpart.ord_cases (hdom.f x) hfx_ne with h2 | ⟨_, hm⟩ | ⟨_, hp⟩
    · left
      rw [h2] at hdvd
      rcases isPrime_two.2 _ hdvd with h1 | h2'
      · omega
      · exact h2'
    · right; left; exact ⟨hx_gt1, Nat.dvd_trans hdvd hm⟩
    · right; right; exact ⟨hx_gt1, Nat.dvd_trans hdvd hp⟩
  -- Disjointness of the 3 order predicates on any natural number
  have hdisj_2m : ∀ d : Nat, d = 2 → ¬ (1 < d ∧ d ∣ q - 1) := by
    rintro d rfl ⟨_, hd⟩; exact not_two_dvd_sub_one (by omega) hq_even hd
  have hdisj_2p : ∀ d : Nat, d = 2 → ¬ (1 < d ∧ d ∣ q + 1) := by
    rintro d rfl ⟨_, hd⟩; exact not_two_dvd_add_one hq_even hd
  have hdisj_mp : ∀ d : Nat, (1 < d ∧ d ∣ q - 1) → ¬ (1 < d ∧ d ∣ q + 1) := by
    rintro d ⟨hd1, hdm⟩ ⟨_, hdp⟩
    have hdg : d ∣ Nat.gcd (q - 1) (q + 1) := Nat.dvd_gcd hdm hdp
    rw [hcop_m_p] at hdg
    have := Nat.le_of_dvd (by decide) hdg
    omega
  -- Step 2: Exact counts in G on the 3 buckets via strongDom_upper_set_bound + total count!
  let p2G : G → Bool := fun x => decide (FinGroup.ord x = 2)
  let pmG : G → Bool := fun x => decide (1 < FinGroup.ord x ∧ FinGroup.ord x ∣ q - 1)
  let ppG : G → Bool := fun x => decide (1 < FinGroup.ord x ∧ FinGroup.ord x ∣ q + 1)
  let p2S : S → Bool := fun y => decide (FinGroup.ord y = 2)
  let pmS : S → Bool := fun y => decide (1 < FinGroup.ord y ∧ FinGroup.ord y ∣ q - 1)
  let ppS : S → Bool := fun y => decide (1 < FinGroup.ord y ∧ FinGroup.ord y ∣ q + 1)
  have hle_2 : (FinGroup.elems.filter p2G).length ≤ (FinGroup.elems.filter p2S).length := by
    apply list_length_le_of_inj hdom.f (nodup_filter _ FinGroup.elems_nodup)
      (fun x _ y _ hxy => hdom.inj x y hxy)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    refine ⟨FinGroup.elems_complete _, ?_⟩
    have hox : FinGroup.ord x = 2 := of_decide_eq_true hx.2
    have hfx_ne : hdom.f x ≠ FinGroup.one := by
      intro h1
      have : FinGroup.ord x ∣ 1 := by
        have := hdom.ord_dvd x
        rw [h1, (FinGroup.ord_eq_one_iff _).mpr rfl] at this; exact this
      rw [hox] at this; have := Nat.le_of_dvd (by decide) this; omega
    have hdvd : 2 ∣ FinGroup.ord (hdom.f x) := hox ▸ hdom.ord_dvd x
    rcases hpart.ord_cases (hdom.f x) hfx_ne with h2 | ⟨_, hm⟩ | ⟨_, hp⟩
    · simp [p2S, h2]
    · exfalso; exact not_two_dvd_sub_one (by omega) hq_even (Nat.dvd_trans hdvd hm)
    · exfalso; exact not_two_dvd_add_one hq_even (Nat.dvd_trans hdvd hp)
  have hle_m : (FinGroup.elems.filter pmG).length ≤ (FinGroup.elems.filter pmS).length := by
    apply list_length_le_of_inj hdom.f (nodup_filter _ FinGroup.elems_nodup)
      (fun x _ y _ hxy => hdom.inj x y hxy)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    refine ⟨FinGroup.elems_complete _, ?_⟩
    rcases of_decide_eq_true hx.2 with ⟨hox1, hoxm⟩
    have hfx_ne : hdom.f x ≠ FinGroup.one := by
      intro h1
      have : FinGroup.ord x ∣ 1 := by
        have := hdom.ord_dvd x
        rw [h1, (FinGroup.ord_eq_one_iff _).mpr rfl] at this; exact this
      have := Nat.le_of_dvd (by decide) this; omega
    have hdvd := hdom.ord_dvd x
    rcases hpart.ord_cases (hdom.f x) hfx_ne with h2 | ⟨hm1, hmm⟩ | ⟨_, hpp⟩
    · exfalso
      rw [h2] at hdvd
      rcases isPrime_two.2 _ hdvd with h1 | h2'
      · omega
      · exact hdisj_2m _ h2' ⟨hox1, hoxm⟩
    · simp only [pmS, decide_eq_true_eq]; exact ⟨hm1, hmm⟩
    · exfalso
      exact hdisj_mp _ ⟨hox1, hoxm⟩ ⟨hox1, Nat.dvd_trans hdvd hpp⟩
  have hle_p : (FinGroup.elems.filter ppG).length ≤ (FinGroup.elems.filter ppS).length := by
    apply list_length_le_of_inj hdom.f (nodup_filter _ FinGroup.elems_nodup)
      (fun x _ y _ hxy => hdom.inj x y hxy)
    intro x hx
    rw [List.mem_filter] at hx ⊢
    refine ⟨FinGroup.elems_complete _, ?_⟩
    rcases of_decide_eq_true hx.2 with ⟨hox1, hoxp⟩
    have hfx_ne : hdom.f x ≠ FinGroup.one := by
      intro h1
      have : FinGroup.ord x ∣ 1 := by
        have := hdom.ord_dvd x
        rw [h1, (FinGroup.ord_eq_one_iff _).mpr rfl] at this; exact this
      have := Nat.le_of_dvd (by decide) this; omega
    have hdvd := hdom.ord_dvd x
    rcases hpart.ord_cases (hdom.f x) hfx_ne with h2 | ⟨_, hmm⟩ | ⟨hp1, hpp⟩
    · exfalso
      rw [h2] at hdvd
      rcases isPrime_two.2 _ hdvd with h1 | h2'
      · omega
      · exact hdisj_2p _ h2' ⟨hox1, hoxp⟩
    · exfalso
      exact hdisj_mp _ ⟨hox1, Nat.dvd_trans hdvd hmm⟩ ⟨hox1, hoxp⟩
    · simp only [ppS, decide_eq_true_eq]; exact ⟨hp1, hpp⟩
  -- Sum of 3 buckets in G equals card G - 1, and in S equals card S - 1!
  have hsum_G : (FinGroup.elems.filter p2G).length + (FinGroup.elems.filter pmG).length +
      (FinGroup.elems.filter ppG).length = FinGroup.card G - 1 := by
    have h1 := list_filter_disjoint_union_length (FinGroup.elems (G := G)) p2G pmG (by
      intro x _
      cases h2 : p2G x <;> cases hm : pmG x <;> simp
      exact hdisj_2m _ (of_decide_eq_true h2) (of_decide_eq_true hm))
    have h2 := list_filter_disjoint_union_length (FinGroup.elems (G := G)) (fun x => p2G x || pmG x) ppG (by
      intro x _
      cases h2 : p2G x <;> cases hm : pmG x <;> cases hp : ppG x <;> simp
      · exact hdisj_mp _ (of_decide_eq_true hm) (of_decide_eq_true hp)
      · exact hdisj_2p _ (of_decide_eq_true h2) (of_decide_eq_true hp)
      · exact hdisj_2p _ (of_decide_eq_true h2) (of_decide_eq_true hp))
    have hall : (FinGroup.elems.filter (fun x : G => (p2G x || pmG x) || ppG x)).length =
                (FinGroup.elems.filter (fun x : G => decide (x ≠ FinGroup.one))).length := by
      apply list_length_eq_of_nodup_equiv (nodup_filter _ FinGroup.elems_nodup)
        (nodup_filter _ FinGroup.elems_nodup)
      intro x
      simp only [List.mem_filter, FinGroup.elems_complete, true_and, Bool.or_eq_true,
                 decide_eq_true_eq, p2G, pmG, ppG]
      constructor
      · intro hcases h1
        subst h1
        have ho1 : FinGroup.ord (FinGroup.one : G) = 1 := (FinGroup.ord_eq_one_iff _).mpr rfl
        rcases hcases with (h2 | ⟨hgt, _⟩) | ⟨hgt, _⟩ <;> omega
      · intro hne
        rcases hG_ord_cases x hne with h2 | hm | hp
        · exact Or.inl (Or.inl h2)
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hp
    have hne1 : (FinGroup.elems.filter (fun x : G => decide (x ≠ FinGroup.one))).length = FinGroup.card G - 1 := by
      have hcompl := list_filter_compl_length (FinGroup.elems (G := G)) (fun x => decide (x = FinGroup.one))
      have heq1 : (FinGroup.elems.filter (fun x : G => decide (x = FinGroup.one))).length = 1 := by
        have : (FinGroup.elems.filter (fun x : G => decide (x = FinGroup.one))).length = ([FinGroup.one] : List G).length := by
          apply list_length_eq_of_nodup_equiv (nodup_filter _ FinGroup.elems_nodup) (by simp)
          intro x; simp [FinGroup.elems_complete]
        simpa using this
      have hnf : FinGroup.elems.filter (fun x : G => !decide (x = FinGroup.one)) =
                 FinGroup.elems.filter (fun x : G => decide (x ≠ FinGroup.one)) := by
        simp
      rw [heq1, hnf] at hcompl
      have : FinGroup.elems.length = FinGroup.card G := rfl
      omega
    omega
  have hsum_S : (FinGroup.elems.filter p2S).length + (FinGroup.elems.filter pmS).length +
      (FinGroup.elems.filter ppS).length = FinGroup.card S - 1 := by
    have h1 := list_filter_disjoint_union_length (FinGroup.elems (G := S)) p2S pmS (by
      intro y _
      cases h2 : p2S y <;> cases hm : pmS y <;> simp
      exact hdisj_2m _ (of_decide_eq_true h2) (of_decide_eq_true hm))
    have h2 := list_filter_disjoint_union_length (FinGroup.elems (G := S)) (fun y => p2S y || pmS y) ppS (by
      intro y _
      cases h2 : p2S y <;> cases hm : pmS y <;> cases hp : ppS y <;> simp
      · exact hdisj_mp _ (of_decide_eq_true hm) (of_decide_eq_true hp)
      · exact hdisj_2p _ (of_decide_eq_true h2) (of_decide_eq_true hp)
      · exact hdisj_2p _ (of_decide_eq_true h2) (of_decide_eq_true hp))
    have hall : (FinGroup.elems.filter (fun y : S => (p2S y || pmS y) || ppS y)).length =
                (FinGroup.elems.filter (fun y : S => decide (y ≠ FinGroup.one))).length := by
      apply list_length_eq_of_nodup_equiv (nodup_filter _ FinGroup.elems_nodup)
        (nodup_filter _ FinGroup.elems_nodup)
      intro y
      simp only [List.mem_filter, FinGroup.elems_complete, true_and, Bool.or_eq_true,
                 decide_eq_true_eq, p2S, pmS, ppS]
      constructor
      · intro hcases h1
        subst h1
        have ho1 : FinGroup.ord (FinGroup.one : S) = 1 := (FinGroup.ord_eq_one_iff _).mpr rfl
        rcases hcases with (h2 | ⟨hgt, _⟩) | ⟨hgt, _⟩ <;> omega
      · intro hne
        rcases hpart.ord_cases y hne with h2 | hm | hp
        · exact Or.inl (Or.inl h2)
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hp
    have hne1 : (FinGroup.elems.filter (fun y : S => decide (y ≠ FinGroup.one))).length = FinGroup.card S - 1 := by
      have hcompl := list_filter_compl_length (FinGroup.elems (G := S)) (fun y => decide (y = FinGroup.one))
      have heq1 : (FinGroup.elems.filter (fun y : S => decide (y = FinGroup.one))).length = 1 := by
        have : (FinGroup.elems.filter (fun y : S => decide (y = FinGroup.one))).length = ([FinGroup.one] : List S).length := by
          apply list_length_eq_of_nodup_equiv (nodup_filter _ FinGroup.elems_nodup) (by simp)
          intro y; simp [FinGroup.elems_complete]
        simpa using this
      have hnf : FinGroup.elems.filter (fun y : S => !decide (y = FinGroup.one)) =
                 FinGroup.elems.filter (fun y : S => decide (y ≠ FinGroup.one)) := by
        simp
      rw [heq1, hnf] at hcompl
      have : FinGroup.elems.length = FinGroup.card S := rfl
      omega
    omega
  have hcard_eq_GS := strongDom_card_eq hdom
  have hG_count_2 : (FinGroup.elems.filter p2G).length = q * q - 1 := by
    have := hpart.count_two
    change (FinGroup.elems.filter p2S).length = q * q - 1 at this
    omega
  -- Step 3: Centralizer & conjugacy class bounds for all 3 buckets in G!
  -- 3a. For x of order 2: |C_G(x)| | q, hence |x^G| >= q^2 - 1, hence |x^G| = q^2 - 1 and |C_G(x)| = q!
  have hcent2_dvd : ∀ x : G, FinGroup.ord x = 2 → (centralizer x).card ∣ q := by
    intro x hox
    have hcop_cent : Nat.gcd (centralizer x).card ((q - 1) * (q + 1)) = 1 := by
      apply coprime_of_no_common_prime (centralizer x).card_pos (Nat.mul_pos (by omega) (by omega))
      intro p hp hpc hpmp
      rcases cauchy_theorem (centralizer x) hp hpc with ⟨y, hyC, hoy⟩
      have hcomm : FinGroup.mul y x = FinGroup.mul x y := by
        simpa [centralizer] using hyC
      have hp_odd : p ≠ 2 := by
        intro hp2; subst hp2
        rcases prime_dvd_mul isPrime_two hpmp with h1 | h2
        · exact not_two_dvd_sub_one (by omega) hq_even h1
        · exact not_two_dvd_add_one hq_even h2
      have hcop_p2 : Nat.gcd (FinGroup.ord y) (FinGroup.ord x) = 1 := by
        rw [hoy, hox]
        rcases isPrime_two.2 _ (Nat.gcd_dvd_right p 2) with h1 | h2
        · exact h1
        · exfalso
          have h2p : 2 ∣ p := h2 ▸ Nat.gcd_dvd_left p 2
          rcases hp.2 2 h2p with h1 | h2'
          · omega
          · exact hp_odd h2'.symm
      have hord_yx : FinGroup.ord (FinGroup.mul y x) = p * 2 := by
        rw [FinGroup.ord_mul_of_comm_coprime hcomm hcop_p2, hoy, hox]
      have hyx_ne : FinGroup.mul y x ≠ FinGroup.one := by
        intro h1
        have := (FinGroup.ord_eq_one_iff _).mpr h1
        have := hp.1
        omega
      rcases hG_ord_cases _ hyx_ne with h2 | ⟨_, hm⟩ | ⟨_, hpp⟩
      · have := hp.1; omega
      · exact not_two_dvd_sub_one (by omega) hq_even (Nat.dvd_trans (by rw [hord_yx]; exact Nat.dvd_mul_left 2 p) hm)
      · exact not_two_dvd_add_one hq_even (Nat.dvd_trans (by rw [hord_yx]; exact Nat.dvd_mul_left 2 p) hpp)
    have hdvd_G : (centralizer x).card ∣ q * ((q - 1) * (q + 1)) := by
      have := lagrange_dvd (centralizer x)
      rw [hcardG, Nat.mul_assoc] at this
      exact this
    rw [Nat.mul_comm q ((q - 1) * (q + 1))] at hdvd_G
    exact dvd_of_dvd_mul_of_coprime hdvd_G hcop_cent
  have hconj2_eq : ∀ x : G, FinGroup.ord x = 2 →
      (conjClass x).length = q * q - 1 ∧ (centralizer x).card = q ∧
      ∀ y : G, FinGroup.ord y = 2 → y ∈ conjClass x := by
    intro x hox
    have hcdvd := hcent2_dvd x hox
    have hcle : (centralizer x).card ≤ q := Nat.le_of_dvd (pow_two_pos f) hcdvd
    have horb := orbit_stab_conj x
    rw [hcardG] at horb
    have hqq : (q - 1) * (q + 1) = q * q - 1 := by
      have : (q - 1) * (q + 1) + 1 = q * q := by
        calc (q - 1) * (q + 1) + 1
            = (q - 1) * q + (q - 1) * 1 + 1 := by rw [Nat.mul_add]
          _ = (q - 1) * q + q := by rw [Nat.mul_one]; omega
          _ = (q - 1) * q + 1 * q := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * q := (Nat.add_mul _ _ _).symm
          _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hsub_inv : ∀ y ∈ conjClass x, y ∈ FinGroup.elems.filter p2G := by
      intro y hy
      rcases (mem_conjClass x y).mp hy with ⟨g, rfl⟩
      rw [List.mem_filter]
      refine ⟨FinGroup.elems_complete _, ?_⟩
      simp [p2G, FinGroup.ord_conj, hox]
    have hcl_le : (conjClass x).length ≤ q * q - 1 := by
      rw [← hG_count_2]
      exact list_length_le_of_nodup_subset (conjClass_nodup x) hsub_inv
    have hprod_le : (conjClass x).length * (centralizer x).card ≤ (q * q - 1) * q :=
      Nat.mul_le_mul hcl_le hcle
    have hcard_eq_prod : q * (q - 1) * (q + 1) = (q * q - 1) * q := by
      rw [Nat.mul_assoc, hqq, Nat.mul_comm]
    rw [hcard_eq_prod] at horb
    have hcl_eq : (conjClass x).length = q * q - 1 := by
      have h1 : (conjClass x).length * q ≥ (q * q - 1) * q := by
        calc (conjClass x).length * q
            ≥ (conjClass x).length * (centralizer x).card := Nat.mul_le_mul_left _ hcle
          _ = (q * q - 1) * q := horb
      have hge := Nat.le_of_mul_le_mul_right h1 (pow_two_pos f)
      omega
    have hcent_eq : (centralizer x).card = q := by
      rw [hcl_eq] at horb
      have hqq_pos : 0 < q * q - 1 := by
        have : 16 ≤ q * q := Nat.mul_le_mul hq4 hq4
        omega
      exact Nat.eq_of_mul_eq_mul_left hqq_pos horb
    refine ⟨hcl_eq, hcent_eq, ?_⟩
    intro y hoy
    apply Classical.byContradiction
    intro hnot
    have hlt : (conjClass x).length < (FinGroup.elems.filter p2G).length := by
      have hsub' : ∀ z ∈ conjClass x, z ∈ (FinGroup.elems.filter p2G).filter (fun w => decide (w ≠ y)) := by
        intro z hz
        rw [List.mem_filter]
        refine ⟨hsub_inv z hz, ?_⟩
        have hzy : z ≠ y := fun h => hnot (h ▸ hz)
        simp [hzy]
      have hle := list_length_le_of_nodup_subset (conjClass_nodup x) hsub'
      have hy_in : y ∈ FinGroup.elems.filter p2G := by
        rw [List.mem_filter]; exact ⟨FinGroup.elems_complete y, by simp [p2G, hoy]⟩
      exact Nat.lt_of_le_of_lt hle (list_filter_not_eq_length_lt hy_in)
    omega
  -- 3b. For x in D_-: |C_G(x)| | (q - 1), hence q*(q+1) | |x^G|!
  have hconj_m_dvd : ∀ x : G, (1 < FinGroup.ord x ∧ FinGroup.ord x ∣ q - 1) →
      q * (q + 1) ∣ (conjClass x).length := by
    intro x ⟨hox1, hoxm⟩
    rcases exists_prime_dvd (by omega : 2 ≤ FinGroup.ord x) with ⟨r, hrp, hrd⟩
    have hrm : r ∣ q - 1 := Nat.dvd_trans hrd hoxm
    have hcop_cent : Nat.gcd (centralizer x).card (q * (q + 1)) = 1 := by
      apply coprime_of_no_common_prime (centralizer x).card_pos (Nat.mul_pos (pow_two_pos f) (by omega))
      intro p hp hpc hpqp
      rcases cauchy_theorem (centralizer x) hp hpc with ⟨y, hyC, hoy⟩
      have hcomm_yx : FinGroup.mul y x = FinGroup.mul x y := by simpa [centralizer] using hyC
      let xr := FinGroup.pow x (FinGroup.ord x / r)
      have hoxr : FinGroup.ord xr = r := FinGroup.ord_pow_dvd x hrd (by have := hrp.1; omega)
      have hcomm_yxr : FinGroup.mul y xr = FinGroup.mul xr y := FinGroup.comm_pow_right hcomm_yx _
      have hp_ne_r : p ≠ r := by
        intro hpr; subst hpr
        rcases prime_dvd_mul hrp hpqp with hq' | hqp'
        · have : p ∣ Nat.gcd q (q - 1) := Nat.dvd_gcd hq' hrm
          rw [hcop_q_m] at this; have := Nat.le_of_dvd (by decide) this; have := hrp.1; omega
        · have : p ∣ Nat.gcd (q - 1) (q + 1) := Nat.dvd_gcd hrm hqp'
          rw [hcop_m_p] at this; have := Nat.le_of_dvd (by decide) this; have := hrp.1; omega
      have hcop_pr : Nat.gcd p r = 1 := by
        rcases hp.2 _ (Nat.gcd_dvd_left p r) with h1 | h2
        · exact h1
        · exfalso
          have hpr_dvd : p ∣ r := h2 ▸ Nat.gcd_dvd_right p r
          rcases hrp.2 p hpr_dvd with h1 | h2'
          · have := hp.1; omega
          · exact hp_ne_r h2'
      have hord_prod : FinGroup.ord (FinGroup.mul y xr) = p * r := by
        rw [FinGroup.ord_mul_of_comm_coprime hcomm_yxr (by rw [hoy, hoxr]; exact hcop_pr), hoy, hoxr]
      have hne1 : FinGroup.mul y xr ≠ FinGroup.one := by
        intro h1
        have := (FinGroup.ord_eq_one_iff _).mpr h1
        have := hp.1; have := hrp.1
        have : 4 ≤ p * r := Nat.mul_le_mul hp.1 hrp.1
        omega
      rcases hG_ord_cases _ hne1 with h2 | ⟨_, hm⟩ | ⟨_, hpp⟩
      · have : 4 ≤ p * r := Nat.mul_le_mul hp.1 hrp.1; omega
      · have hpm : p ∣ q - 1 := Nat.dvd_trans (by rw [hord_prod]; exact Nat.dvd_mul_right p r) hm
        rcases prime_dvd_mul hp hpqp with hq' | hqp'
        · have : p ∣ Nat.gcd q (q - 1) := Nat.dvd_gcd hq' hpm
          rw [hcop_q_m] at this; have := Nat.le_of_dvd (by decide) this; have := hp.1; omega
        · have : p ∣ Nat.gcd (q - 1) (q + 1) := Nat.dvd_gcd hpm hqp'
          rw [hcop_m_p] at this; have := Nat.le_of_dvd (by decide) this; have := hp.1; omega
      · have hrp' : r ∣ q + 1 := Nat.dvd_trans (by rw [hord_prod]; exact Nat.dvd_mul_left r p) hpp
        have : r ∣ Nat.gcd (q - 1) (q + 1) := Nat.dvd_gcd hrm hrp'
        rw [hcop_m_p] at this; have := Nat.le_of_dvd (by decide) this; have := hrp.1; omega
    have hcdvd : (centralizer x).card ∣ q - 1 := by
      have hdvd_G := lagrange_dvd (centralizer x)
      rw [hcardG] at hdvd_G
      have hre : q * (q - 1) * (q + 1) = (q * (q + 1)) * (q - 1) := by
        rw [Nat.mul_right_comm q (q - 1) (q + 1)]
      rw [hre] at hdvd_G
      exact dvd_of_dvd_mul_of_coprime hdvd_G hcop_cent
    rcases hcdvd with ⟨t, ht⟩
    have horb := orbit_stab_conj x
    rw [hcardG] at horb
    refine ⟨t, ?_⟩
    have h1 : (conjClass x).length * (centralizer x).card = (q * (q + 1) * t) * (centralizer x).card := by
      rw [horb, Nat.mul_right_comm q (q - 1) (q + 1), ht, Nat.mul_comm (centralizer x).card t, ← Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right (centralizer x).card_pos h1
  -- 3c. For x in D_+: |C_G(x)| | (q + 1), hence q*(q-1) | |x^G|!
  have hconj_p_dvd : ∀ x : G, (1 < FinGroup.ord x ∧ FinGroup.ord x ∣ q + 1) →
      q * (q - 1) ∣ (conjClass x).length := by
    intro x ⟨hox1, hoxp⟩
    rcases exists_prime_dvd (by omega : 2 ≤ FinGroup.ord x) with ⟨r, hrp, hrd⟩
    have hrpp : r ∣ q + 1 := Nat.dvd_trans hrd hoxp
    have hcop_cent : Nat.gcd (centralizer x).card (q * (q - 1)) = 1 := by
      apply coprime_of_no_common_prime (centralizer x).card_pos (Nat.mul_pos (pow_two_pos f) (by omega))
      intro p hp hpc hpqm
      rcases cauchy_theorem (centralizer x) hp hpc with ⟨y, hyC, hoy⟩
      have hcomm_yx : FinGroup.mul y x = FinGroup.mul x y := by simpa [centralizer] using hyC
      let xr := FinGroup.pow x (FinGroup.ord x / r)
      have hoxr : FinGroup.ord xr = r := FinGroup.ord_pow_dvd x hrd (by have := hrp.1; omega)
      have hcomm_yxr : FinGroup.mul y xr = FinGroup.mul xr y := FinGroup.comm_pow_right hcomm_yx _
      have hp_ne_r : p ≠ r := by
        intro hpr; subst hpr
        rcases prime_dvd_mul hrp hpqm with hq' | hqm'
        · have : p ∣ Nat.gcd q (q + 1) := Nat.dvd_gcd hq' hrpp
          rw [hcop_q_p] at this; have := Nat.le_of_dvd (by decide) this; have := hrp.1; omega
        · have : p ∣ Nat.gcd (q - 1) (q + 1) := Nat.dvd_gcd hqm' hrpp
          rw [hcop_m_p] at this; have := Nat.le_of_dvd (by decide) this; have := hrp.1; omega
      have hcop_pr : Nat.gcd p r = 1 := by
        rcases hp.2 _ (Nat.gcd_dvd_left p r) with h1 | h2
        · exact h1
        · exfalso
          have hpr_dvd : p ∣ r := h2 ▸ Nat.gcd_dvd_right p r
          rcases hrp.2 p hpr_dvd with h1 | h2'
          · have := hp.1; omega
          · exact hp_ne_r h2'
      have hord_prod : FinGroup.ord (FinGroup.mul y xr) = p * r := by
        rw [FinGroup.ord_mul_of_comm_coprime hcomm_yxr (by rw [hoy, hoxr]; exact hcop_pr), hoy, hoxr]
      have hne1 : FinGroup.mul y xr ≠ FinGroup.one := by
        intro h1
        have := (FinGroup.ord_eq_one_iff _).mpr h1
        have : 4 ≤ p * r := Nat.mul_le_mul hp.1 hrp.1
        omega
      rcases hG_ord_cases _ hne1 with h2 | ⟨_, hm⟩ | ⟨_, hpp⟩
      · have : 4 ≤ p * r := Nat.mul_le_mul hp.1 hrp.1; omega
      · have hrm' : r ∣ q - 1 := Nat.dvd_trans (by rw [hord_prod]; exact Nat.dvd_mul_left r p) hm
        have : r ∣ Nat.gcd (q - 1) (q + 1) := Nat.dvd_gcd hrm' hrpp
        rw [hcop_m_p] at this; have := Nat.le_of_dvd (by decide) this; have := hrp.1; omega
      · have hpp' : p ∣ q + 1 := Nat.dvd_trans (by rw [hord_prod]; exact Nat.dvd_mul_right p r) hpp
        rcases prime_dvd_mul hp hpqm with hq' | hqm'
        · have : p ∣ Nat.gcd q (q + 1) := Nat.dvd_gcd hq' hpp'
          rw [hcop_q_p] at this; have := Nat.le_of_dvd (by decide) this; have := hp.1; omega
        · have : p ∣ Nat.gcd (q - 1) (q + 1) := Nat.dvd_gcd hqm' hpp'
          rw [hcop_m_p] at this; have := Nat.le_of_dvd (by decide) this; have := hp.1; omega
    have hcdvd : (centralizer x).card ∣ q + 1 := by
      have hdvd_G := lagrange_dvd (centralizer x)
      rw [hcardG] at hdvd_G
      exact dvd_of_dvd_mul_of_coprime hdvd_G hcop_cent
    rcases hcdvd with ⟨t, ht⟩
    have horb := orbit_stab_conj x
    rw [hcardG] at horb
    refine ⟨t, ?_⟩
    have h1 : (conjClass x).length * (centralizer x).card = (q * (q - 1) * t) * (centralizer x).card := by
      rw [horb, ht, Nat.mul_comm (centralizer x).card t, ← Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right (centralizer x).card_pos h1
  -- Step 4: Prove IsSimple G!
  have hcard_gt1 : 1 < FinGroup.card G := by
    rw [hcardG]
    have : 4 * 3 * 5 ≤ q * (q - 1) * (q + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hq4 (by omega)) (by omega)
    omega
  refine ⟨hcard_gt1, ?_⟩
  intro N
  -- Helper: conjugation equivalence relation for partitioning N ∩ D_- and N ∩ D_+
  let conjRel : G → G → Bool := fun x y => FinGroup.elems.any (fun g => decide (FinGroup.conj g x = y))
  have hconjRel_refl : ∀ x : G, conjRel x x = true := by
    intro x
    simp only [conjRel, List.any_eq_true, decide_eq_true_eq]
    exact ⟨FinGroup.one, FinGroup.elems_complete _, by simp [FinGroup.conj, FinGroup.one_mul, FinGroup.inv_one, FinGroup.mul_one]⟩
  have hconjRel_sym : ∀ x y : G, conjRel x y = true → conjRel y x = true := by
    intro x y hxy
    simp only [conjRel, List.any_eq_true, decide_eq_true_eq] at hxy ⊢
    rcases hxy with ⟨g, _, rfl⟩
    exact ⟨FinGroup.inv g, FinGroup.elems_complete _, FinGroup.conj_inv_cancel g x⟩
  have hconjRel_trans : ∀ x y z : G, conjRel x y = true → conjRel y z = true → conjRel x z = true := by
    intro x y z hxy hyz
    simp only [conjRel, List.any_eq_true, decide_eq_true_eq] at hxy hyz ⊢
    rcases hxy with ⟨g₁, _, rfl⟩
    rcases hyz with ⟨g₂, _, rfl⟩
    exact ⟨FinGroup.mul g₂ g₁, FinGroup.elems_complete _, (FinGroup.conj_conj g₂ g₁ x).symm⟩
  -- For any normal subgroup N, |N ∩ D_-| = a * q*(q+1) and |N ∩ D_+| = b * q*(q-1)
  have hNm_dvd : q * (q + 1) ∣ (N.toSubgroup.elems.filter pmG).length := by
    apply list_card_partition_dvd_of_class_dvd (nodup_filter _ N.toSubgroup.elems_nodup) conjRel
      (fun x _ => hconjRel_refl x) (fun x _ y _ => hconjRel_sym x y)
      (fun x _ y _ z _ => hconjRel_trans x y z)
    intro x hx
    rw [List.mem_filter] at hx
    have hxm : 1 < FinGroup.ord x ∧ FinGroup.ord x ∣ q - 1 := of_decide_eq_true hx.2
    have hxN : N.mem x = true := (N.toSubgroup.mem_elems x).mp hx.1
    have hlen_eq : ((N.toSubgroup.elems.filter pmG).filter (fun y => conjRel x y)).length = (conjClass x).length := by
      apply list_length_eq_of_nodup_equiv (nodup_filter _ (nodup_filter _ N.toSubgroup.elems_nodup)) (conjClass_nodup x)
      intro y
      rw [List.mem_filter, List.mem_filter, mem_conjClass]
      simp only [conjRel, List.any_eq_true, decide_eq_true_eq, FinGroup.elems_complete, true_and]
      constructor
      · rintro ⟨_, ⟨g, hg⟩⟩; exact ⟨g, hg⟩
      · rintro ⟨g, rfl⟩
        refine ⟨⟨(N.toSubgroup.mem_elems _).mpr (N.conj_mem g hxN), ?_⟩, ⟨g, rfl⟩⟩
        simp [pmG, FinGroup.ord_conj, hxm.1, hxm.2]
    rw [hlen_eq]
    exact hconj_m_dvd x hxm
  have hNp_dvd : q * (q - 1) ∣ (N.toSubgroup.elems.filter ppG).length := by
    apply list_card_partition_dvd_of_class_dvd (nodup_filter _ N.toSubgroup.elems_nodup) conjRel
      (fun x _ => hconjRel_refl x) (fun x _ y _ => hconjRel_sym x y)
      (fun x _ y _ z _ => hconjRel_trans x y z)
    intro x hx
    rw [List.mem_filter] at hx
    have hxp : 1 < FinGroup.ord x ∧ FinGroup.ord x ∣ q + 1 := of_decide_eq_true hx.2
    have hxN : N.mem x = true := (N.toSubgroup.mem_elems x).mp hx.1
    have hlen_eq : ((N.toSubgroup.elems.filter ppG).filter (fun y => conjRel x y)).length = (conjClass x).length := by
      apply list_length_eq_of_nodup_equiv (nodup_filter _ (nodup_filter _ N.toSubgroup.elems_nodup)) (conjClass_nodup x)
      intro y
      rw [List.mem_filter, List.mem_filter, mem_conjClass]
      simp only [conjRel, List.any_eq_true, decide_eq_true_eq, FinGroup.elems_complete, true_and]
      constructor
      · rintro ⟨_, ⟨g, hg⟩⟩; exact ⟨g, hg⟩
      · rintro ⟨g, rfl⟩
        refine ⟨⟨(N.toSubgroup.mem_elems _).mpr (N.conj_mem g hxN), ?_⟩, ⟨g, rfl⟩⟩
        simp [ppG, FinGroup.ord_conj, hxp.1, hxp.2]
    rw [hlen_eq]
    exact hconj_p_dvd x hxp
  rcases hNm_dvd with ⟨a, ha⟩
  rcases hNp_dvd with ⟨b, hb⟩
  -- Partition N.elems into {1}, N ∩ D_2, N ∩ D_-, N ∩ D_+
  have hN_sum : N.toSubgroup.card = 1 + (N.toSubgroup.elems.filter p2G).length +
      (N.toSubgroup.elems.filter pmG).length + (N.toSubgroup.elems.filter ppG).length := by
    have h1 := list_filter_disjoint_union_length N.toSubgroup.elems p2G pmG (by
      intro x _
      cases h2 : p2G x <;> cases hm : pmG x <;> simp
      exact hdisj_2m _ (of_decide_eq_true h2) (of_decide_eq_true hm))
    have h2 := list_filter_disjoint_union_length N.toSubgroup.elems (fun x => p2G x || pmG x) ppG (by
      intro x _
      cases h2 : p2G x <;> cases hm : pmG x <;> cases hp : ppG x <;> simp
      · exact hdisj_mp _ (of_decide_eq_true hm) (of_decide_eq_true hp)
      · exact hdisj_2p _ (of_decide_eq_true h2) (of_decide_eq_true hp)
      · exact hdisj_2p _ (of_decide_eq_true h2) (of_decide_eq_true hp))
    have hall : (N.toSubgroup.elems.filter (fun x => (p2G x || pmG x) || ppG x)).length =
                (N.toSubgroup.elems.filter (fun x => decide (x ≠ FinGroup.one))).length := by
      apply list_length_eq_of_nodup_equiv (nodup_filter _ N.toSubgroup.elems_nodup)
        (nodup_filter _ N.toSubgroup.elems_nodup)
      intro x
      simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, p2G, pmG, ppG]
      constructor
      · rintro ⟨hxN, hcases⟩
        refine ⟨hxN, ?_⟩
        intro h1; subst h1
        have ho1 : FinGroup.ord (FinGroup.one : G) = 1 := (FinGroup.ord_eq_one_iff _).mpr rfl
        rcases hcases with (h2 | ⟨hgt, _⟩) | ⟨hgt, _⟩ <;> omega
      · rintro ⟨hxN, hne⟩
        refine ⟨hxN, ?_⟩
        rcases hG_ord_cases x hne with h2 | hm | hp
        · exact Or.inl (Or.inl h2)
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hp
    have hcompl := list_filter_compl_length N.toSubgroup.elems (fun x => decide (x = FinGroup.one))
    have heq1 : (N.toSubgroup.elems.filter (fun x => decide (x = FinGroup.one))).length = 1 := by
      have : (N.toSubgroup.elems.filter (fun x => decide (x = FinGroup.one))).length = ([FinGroup.one] : List G).length := by
        apply list_length_eq_of_nodup_equiv (nodup_filter _ N.toSubgroup.elems_nodup) (by simp)
        intro x
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨(N.toSubgroup.mem_elems _).mpr N.one_mem, rfl⟩
      simpa using this
    have hnf : N.toSubgroup.elems.filter (fun x => !decide (x = FinGroup.one)) =
               N.toSubgroup.elems.filter (fun x => decide (x ≠ FinGroup.one)) := by simp
    rw [heq1, hnf] at hcompl
    have : N.toSubgroup.elems.length = N.toSubgroup.card := rfl
    omega
  -- Split into Case 1 (N contains no involution) vs Case 2 (N contains an involution, hence ALL q^2 - 1 involutions!)
  by_cases hex2 : ∃ x : G, N.mem x = true ∧ FinGroup.ord x = 2
  · -- CASE 2: N contains an involution x₀, hence ALL q^2 - 1 involutions!
    right
    rcases hex2 with ⟨x₀, hx₀N, hox₀⟩
    have hall_inv_in_N : ∀ y : G, FinGroup.ord y = 2 → N.mem y = true := by
      intro y hoy
      have hy_cl := (hconj2_eq x₀ hox₀).2.2 y hoy
      rcases (mem_conjClass x₀ y).mp hy_cl with ⟨g, rfl⟩
      exact N.conj_mem g hx₀N
    have hN2_eq : (N.toSubgroup.elems.filter p2G).length = q * q - 1 := by
      rw [← hG_count_2]
      apply list_length_eq_of_nodup_equiv (nodup_filter _ N.toSubgroup.elems_nodup)
        (nodup_filter _ FinGroup.elems_nodup)
      intro y
      simp only [List.mem_filter, N.toSubgroup.mem_elems, FinGroup.elems_complete, true_and, p2G, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hoy⟩; exact hoy
      · intro hoy; exact ⟨hall_inv_in_N y hoy, hoy⟩
    -- So |N| = q * (q + a*(q+1) + b*(q-1))!
    have hN_card_eq : N.toSubgroup.card = q * (q + a * (q + 1) + b * (q - 1)) := by
      rw [hN_sum, hN2_eq, ha, hb]
      have hqq_pos : 1 ≤ q * q := by have := Nat.mul_le_mul hq4 hq4; omega
      calc 1 + (q * q - 1) + q * (q + 1) * a + q * (q - 1) * b
          = q * q + q * (a * (q + 1)) + q * (b * (q - 1)) := by
            rw [Nat.add_comm 1 (q * q - 1), Nat.sub_add_cancel hqq_pos,
                Nat.mul_assoc, Nat.mul_comm (q + 1) a, Nat.mul_assoc, Nat.mul_comm (q - 1) b]
        _ = q * (q + a * (q + 1) + b * (q - 1)) := by
            rw [← Nat.mul_add, ← Nat.mul_add]
    -- Let P = C_G(x₀) (order q). Every non-identity element of P has order 2!
    let P := centralizer x₀
    have hP_card : P.card = q := (hconj2_eq x₀ hox₀).2.1
    have hP_ord2 : ∀ y : G, P.mem y = true → y ≠ FinGroup.one → FinGroup.ord y = 2 := by
      intro y hyP hyne
      have hdvd : FinGroup.ord y ∣ q := hP_card ▸ ord_dvd_subgroup_card P hyP
      rcases hG_ord_cases y hyne with h2 | ⟨hgt, hm⟩ | ⟨hgt, hpp⟩
      · exact h2
      · exfalso
        have : FinGroup.ord y ∣ Nat.gcd q (q - 1) := Nat.dvd_gcd hdvd hm
        rw [hcop_q_m] at this; have := Nat.le_of_dvd (by decide) this; omega
      · exfalso
        have : FinGroup.ord y ∣ Nat.gcd q (q + 1) := Nat.dvd_gcd hdvd hpp
        rw [hcop_q_p] at this; have := Nat.le_of_dvd (by decide) this; omega
    -- P is abelian (every element satisfies y^2 = 1)
    have hP_abelian : ∀ a b : G, P.mem a = true → P.mem b = true →
        FinGroup.mul a b = FinGroup.mul b a := by
      intro u v hu hv
      have hsq : ∀ z : G, P.mem z = true → FinGroup.mul z z = FinGroup.one := by
        intro z hz
        by_cases hz1 : z = FinGroup.one
        · subst hz1; exact FinGroup.one_mul FinGroup.one
        · have hoz := hP_ord2 z hz hz1
          have := FinGroup.pow_ord_eq_one z
          rw [hoz] at this
          simpa [FinGroup.pow, FinGroup.one_mul] using this
      have huv := hsq (FinGroup.mul u v) (P.mul_mem hu hv)
      have hu2 := hsq u hu
      have hv2 := hsq v hv
      -- (u * v) * (v * u) = u * (v * v) * u = u * u = 1 = (u * v) * (u * v)
      have h1 : FinGroup.mul (FinGroup.mul u v) (FinGroup.mul v u) = FinGroup.one := by
        rw [FinGroup.mul_assoc, ← FinGroup.mul_assoc v v u, hv2, FinGroup.one_mul, hu2]
      exact FinGroup.mul_left_cancel (a := FinGroup.mul u v) (huv.trans h1.symm)
    -- For every involution y ∈ P, C_G(y) = P!
    have hP_eq_cent : ∀ y : G, P.mem y = true → y ≠ FinGroup.one →
        ∀ g : G, (centralizer y).mem g = true ↔ P.mem g = true := by
      intro y hyP hyne
      have hoy := hP_ord2 y hyP hyne
      have hsub : ∀ z : G, P.mem z = true → (centralizer y).mem z = true := by
        intro z hzP
        simp only [centralizer, decide_eq_true_eq]
        exact hP_abelian z y hzP hyP
      have hcy_card : (centralizer y).card = q := (hconj2_eq y hoy).2.1
      intro g
      constructor
      · intro hg
        apply Classical.byContradiction
        intro hnotP
        have hlt : P.card < (centralizer y).card := by
          have hsub' : ∀ z ∈ P.elems, z ∈ (centralizer y).elems.filter (fun w => decide (w ≠ g)) := by
            intro z hz
            rw [List.mem_filter]
            have hzP := (P.mem_elems z).mp hz
            refine ⟨((centralizer y).mem_elems z).mpr (hsub z hzP), ?_⟩
            have hzg : z ≠ g := fun h => hnotP (h ▸ hzP)
            simp [hzg]
          have hle := list_length_le_of_nodup_subset P.elems_nodup hsub'
          exact Nat.lt_of_le_of_lt hle (list_filter_not_eq_length_lt (((centralizer y).mem_elems g).mpr hg))
        omega
      · exact hsub g
    -- Define normalizer M = N_G(P) := {g : G | P.mem (conj g x₀) = true}!
    let M : Subgroup G := {
      mem := fun g => P.mem (FinGroup.conj g x₀)
      one_mem := by
        have hx₀P : P.mem x₀ = true := by simp [P, centralizer]
        simpa [FinGroup.conj, FinGroup.one_mul, FinGroup.inv_one, FinGroup.mul_one] using hx₀P
      mul_mem := by
        intro g₁ g₂ hg₁ hg₂
        rw [← FinGroup.conj_conj]
        -- Since conj g₂ x₀ ∈ P \ {1}, we have conj g₁ (conj g₂ x₀) ∈ conj g₁ P = C_G(conj g₁ x₀) = P!
        have hg₁_ne : FinGroup.conj g₁ x₀ ≠ FinGroup.one := by
          intro h1
          have := FinGroup.ord_conj g₁ x₀
          rw [h1, (FinGroup.ord_eq_one_iff _).mpr rfl] at this; omega
        have hcomm : FinGroup.mul (FinGroup.conj g₂ x₀) x₀ = FinGroup.mul x₀ (FinGroup.conj g₂ x₀) := by
          simpa [P, centralizer] using hg₂
        have hcomm_conj : FinGroup.mul (FinGroup.conj g₁ (FinGroup.conj g₂ x₀)) (FinGroup.conj g₁ x₀) =
                          FinGroup.mul (FinGroup.conj g₁ x₀) (FinGroup.conj g₁ (FinGroup.conj g₂ x₀)) := by
          rw [← FinGroup.conj_mul, ← FinGroup.conj_mul, hcomm]
        exact (hP_eq_cent (FinGroup.conj g₁ x₀) hg₁ hg₁_ne _).mp (by simp [centralizer, hcomm_conj])
      inv_mem := by
        intro g hg
        have hg_ne : FinGroup.conj g x₀ ≠ FinGroup.one := by
          intro h1
          have := FinGroup.ord_conj g x₀
          rw [h1, (FinGroup.ord_eq_one_iff _).mpr rfl] at this; omega
        -- x₀ ∈ P = C_G(conj g x₀), conjugate by g⁻¹ => conj g⁻¹ x₀ ∈ C_G(x₀) = P!
        have hx₀P : P.mem x₀ = true := by simp [P, centralizer]
        have hcomm : FinGroup.mul x₀ (FinGroup.conj g x₀) = FinGroup.mul (FinGroup.conj g x₀) x₀ := by
          simpa [centralizer] using (hP_eq_cent (FinGroup.conj g x₀) hg hg_ne x₀).mpr hx₀P
        have hcomm_inv := congrArg (FinGroup.conj (FinGroup.inv g)) hcomm
        rw [FinGroup.conj_mul, FinGroup.conj_mul, FinGroup.conj_inv_cancel] at hcomm_inv
        simpa [P, centralizer] using hcomm_inv
    }
    -- Compute |M| = q * (q - 1) via fibers of g ↦ conj g x₀ over P \ {1}!
    have hM_card : M.card = q * (q - 1) := by
      let Pne := P.elems.filter (fun y => decide (y ≠ FinGroup.one))
      have hPne_len : Pne.length = q - 1 := by
        have hcompl := list_filter_compl_length P.elems (fun y => decide (y = FinGroup.one))
        have heq1 : (P.elems.filter (fun y => decide (y = FinGroup.one))).length = 1 := by
          have : (P.elems.filter (fun y => decide (y = FinGroup.one))).length = ([FinGroup.one] : List G).length := by
            apply list_length_eq_of_nodup_equiv (nodup_filter _ P.elems_nodup) (by simp)
            intro y
            simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
            constructor
            · rintro ⟨_, rfl⟩; rfl
            · rintro rfl; exact ⟨(P.mem_elems _).mpr P.one_mem, rfl⟩
          simpa using this
        have hnf : P.elems.filter (fun y => !decide (y = FinGroup.one)) = Pne := by simp [Pne]
        rw [heq1, hnf] at hcompl
        have : P.elems.length = q := hP_card
        omega
      have hfiber_M : ∀ y ∈ Pne,
          (FinGroup.elems.filter (fun g => decide (FinGroup.conj g x₀ = y))).length = q := by
        intro y hy
        rw [List.mem_filter] at hy
        have hyP := (P.mem_elems y).mp hy.1
        have hyne : y ≠ FinGroup.one := of_decide_eq_true hy.2
        have hoy := hP_ord2 y hyP hyne
        have hy_cl := (hconj2_eq x₀ hox₀).2.2 y hoy
        rcases (mem_conjClass x₀ y).mp hy_cl with ⟨g₀, hg₀⟩
        rw [← hP_card]
        symm
        apply list_length_eq_of_bij (fun c => FinGroup.mul g₀ c) P.elems_nodup
          (nodup_filter _ FinGroup.elems_nodup)
        · intro a _ b _ hab; exact FinGroup.mul_left_cancel hab
        · intro c hc
          have hcx : FinGroup.mul c x₀ = FinGroup.mul x₀ c := by
            simpa [P, centralizer] using (P.mem_elems c).mp hc
          rw [List.mem_filter]
          refine ⟨FinGroup.elems_complete _, ?_⟩
          simp only [decide_eq_true_eq]
          rw [← FinGroup.conj_conj, ← hg₀]
          congr 1
          simp only [FinGroup.conj, hcx, FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.mul_one]
        · intro g hg
          rw [List.mem_filter] at hg
          have hgx : FinGroup.conj g x₀ = FinGroup.conj g₀ x₀ := hg₀ ▸ (of_decide_eq_true hg.2)
          let c := FinGroup.mul (FinGroup.inv g₀) g
          have hc_mem : c ∈ P.elems := by
            rw [P.mem_elems]
            simp only [P, centralizer, decide_eq_true_eq]
            have h1 : FinGroup.conj c x₀ = x₀ := by
              simp only [c]; rw [← FinGroup.conj_conj, hgx, FinGroup.conj_inv_cancel]
            have h2 := congrArg (fun z => FinGroup.mul z c) h1
            simp only [FinGroup.conj, FinGroup.mul_assoc, FinGroup.inv_mul_cancel, FinGroup.mul_one] at h2
            exact h2
          refine ⟨c, hc_mem, ?_⟩
          simp only [c, ← FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.one_mul]
      let fibs := Pne.flatMap (fun y => FinGroup.elems.filter (fun g => decide (FinGroup.conj g x₀ = y)))
      have hfibs_len : fibs.length = (q - 1) * q := by
        rw [list_flatMap_length_const Pne _ q hfiber_M, hPne_len]
      have hfibs_nd : fibs.Nodup := by
        suffices hgen : ∀ (ys : List G), ys.Nodup →
            (ys.flatMap (fun y => FinGroup.elems.filter (fun g => decide (FinGroup.conj g x₀ = y)))).Nodup by
          exact hgen Pne (nodup_filter _ P.elems_nodup)
        intro ys hys
        induction ys with
        | nil => simp
        | cons y rest ih =>
          rw [List.nodup_cons] at hys
          simp only [List.flatMap_cons]
          rw [List.nodup_append]
          refine ⟨nodup_filter _ FinGroup.elems_nodup, ih hys.2, ?_⟩
          intro g₁ hg₁ g₂ hg₂ hEq
          subst hEq
          rw [List.mem_filter] at hg₁
          rw [List.mem_flatMap] at hg₂
          rcases hg₂ with ⟨y₂, hy₂, hg₂⟩
          rw [List.mem_filter] at hg₂
          have h1 : FinGroup.conj g₁ x₀ = y := of_decide_eq_true hg₁.2
          have h2 : FinGroup.conj g₁ x₀ = y₂ := of_decide_eq_true hg₂.2
          exact hys.1 (h1 ▸ h2 ▸ hy₂)
      have hfibs_eq : ∀ g : G, g ∈ fibs ↔ g ∈ M.elems := by
        intro g
        rw [M.mem_elems]
        simp only [fibs, Pne, List.mem_flatMap, List.mem_filter, P.mem_elems,
                   decide_eq_true_eq, FinGroup.elems_complete, true_and]
        constructor
        · rintro ⟨y, ⟨hyP, _⟩, rfl⟩; exact hyP
        · intro hgM
          refine ⟨FinGroup.conj g x₀, ⟨hgM, ?_⟩, rfl⟩
          intro h1
          have := FinGroup.ord_conj g x₀
          rw [h1, (FinGroup.ord_eq_one_iff _).mpr rfl] at this; omega
      have heq_len := list_length_eq_of_nodup_equiv hfibs_nd M.elems_nodup hfibs_eq
      rw [Subgroup.card, ← heq_len, hfibs_len, Nat.mul_comm]
    -- Now P <= N ∩ M <= M and N ∩ M <= N!
    let NM := interSubgroup N.toSubgroup M
    have hP_le_NM : ∀ y : G, P.mem y = true → NM.mem y = true := by
      intro y hyP
      simp only [NM, interSubgroup, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · by_cases hy1 : y = FinGroup.one
        · exact hy1 ▸ N.one_mem
        · exact hall_inv_in_N y (hP_ord2 y hyP hy1)
      · -- y ∈ P => conj y x₀ = x₀ ∈ P, so y ∈ M!
        have hyx : FinGroup.mul y x₀ = FinGroup.mul x₀ y := by simpa [P, centralizer] using hyP
        have hconj_eq : FinGroup.conj y x₀ = x₀ := by
          simp only [FinGroup.conj, hyx, FinGroup.mul_assoc, FinGroup.mul_inv_cancel, FinGroup.mul_one]
        simp only [M, hconj_eq]
        simp [P, centralizer]
    have hP_dvd_NM : q ∣ NM.card := hP_card ▸ lagrange_dvd_sub P NM hP_le_NM
    rcases hP_dvd_NM with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      have := NM.card_pos
      cases r with
      | zero => simp at hr; omega
      | succ _ => exact Nat.succ_pos _
    have hr_dvd : r ∣ q - 1 := by
      have hNM_dvd_M : NM.card ∣ M.card := lagrange_dvd_sub NM M (fun y hy => by
        simp only [NM, interSubgroup, Bool.and_eq_true] at hy; exact hy.2)
      rw [hr, hM_card] at hNM_dvd_M
      exact (Nat.mul_dvd_mul_iff_left (pow_two_pos f)).mp hNM_dvd_M
    have hNM_dvd_N : NM.card ∣ N.toSubgroup.card := lagrange_dvd_sub NM N.toSubgroup (fun y hy => by
      simp only [NM, interSubgroup, Bool.and_eq_true] at hy; exact hy.1)
    rcases hNM_dvd_N with ⟨k, hk⟩
    -- From product subgroup N * M <= G: |N * M| * |NM| = |N| * |M| => |N * M| = k * q * (q - 1)
    have hNM_prod_card : (prodSubgroup N M).card = k * (q * (q - 1)) := by
      have hpc := prodSubgroup_card N M
      change (prodSubgroup N M).card * NM.card = N.toSubgroup.card * M.card at hpc
      rw [hk, hM_card] at hpc
      have h1 : (prodSubgroup N M).card * NM.card = (k * (q * (q - 1))) * NM.card := by
        rw [hpc, Nat.mul_comm NM.card k, Nat.mul_assoc k NM.card, Nat.mul_comm NM.card (q * (q - 1)), ← Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right NM.card_pos h1
    have hk_dvd : k ∣ q + 1 := by
      have hdvd_G := lagrange_dvd (prodSubgroup N M)
      rw [hNM_prod_card, hcardG] at hdvd_G
      rw [Nat.mul_comm k (q * (q - 1))] at hdvd_G
      exact (Nat.mul_dvd_mul_iff_left (Nat.mul_pos (pow_two_pos f) (by omega))).mp hdvd_G
    have hk_gt1 : 1 < k := by
      -- If k <= 1, then |N| <= |NM| <= |M| = q*(q-1) < q^2 <= |N|, contradiction!
      have hN_ge_q2 : q * q ≤ N.toSubgroup.card := by
        rw [hN_card_eq]
        exact Nat.mul_le_mul_left q (by omega)
      have hNM_le_M : NM.card ≤ q * (q - 1) := by
        rw [← hM_card]
        exact Nat.le_of_dvd M.card_pos (lagrange_dvd_sub NM M (fun y hy => by
          simp only [NM, interSubgroup, Bool.and_eq_true] at hy; exact hy.2))
      have hqm1_lt : q * (q - 1) < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (pow_two_pos f)
      by_cases hk0 : k = 0
      · rw [hk0, Nat.mul_zero] at hk; have := N.toSubgroup.card_pos; omega
      · by_cases hk1 : k = 1
        · rw [hk1, Nat.mul_one] at hk; omega
        · omega
    -- Equate |N| = k * r * q = q * (q + a*(q+1) + b*(q-1))
    have hkr_eq : k * r = q + a * (q + 1) + b * (q - 1) := by
      have h1 : q * (k * r) = q * (q + a * (q + 1) + b * (q - 1)) := by
        calc q * (k * r) = q * r * k := by rw [Nat.mul_comm k r, ← Nat.mul_assoc]
          _ = NM.card * k := by rw [hr]
          _ = N.toSubgroup.card := hk.symm
          _ = q * (q + a * (q + 1) + b * (q - 1)) := hN_card_eq
      exact Nat.eq_of_mul_eq_mul_left (pow_two_pos f) h1
    rcases psl2_even_normal_arith hq4 hq_even hk_dvd hr_dvd hk_gt1 hr_pos hkr_eq with ⟨hk_full, hr_full⟩
    -- Therefore |N| = |G|, hence ∀ x, N.mem x = true!
    have hN_full : N.toSubgroup.card = FinGroup.card G := by
      rw [hk, hr, hk_full, hr_full, hcardG]
    intro x
    apply Classical.byContradiction
    intro hx
    have hne_mem : x ∉ N.toSubgroup.elems := fun hmem => hx ((N.toSubgroup.mem_elems x).mp hmem)
    have hlt : N.toSubgroup.card < FinGroup.card G := by
      have hsub : ∀ z ∈ N.toSubgroup.elems, z ∈ FinGroup.elems.filter (fun y => decide (y ≠ x)) := by
        intro z hz
        rw [List.mem_filter]
        refine ⟨FinGroup.elems_complete z, ?_⟩
        have hzx : z ≠ x := fun h => hne_mem (h ▸ hz)
        simp [hzx]
      exact Nat.lt_of_le_of_lt (list_length_le_of_nodup_subset N.toSubgroup.elems_nodup hsub)
        (list_filter_not_eq_length_lt (FinGroup.elems_complete x))
    omega
  · -- CASE 1: N contains NO involutions => 2 ∤ |N| => |N| | (q-1)*(q+1) = q^2 - 1 => |N| = 1!
    left
    have hN2_zero : (N.toSubgroup.elems.filter p2G).length = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [p2G, decide_eq_true_eq]
      intro hox
      exact hex2 ⟨x, (N.toSubgroup.mem_elems x).mp hx, hox⟩
    have hN_odd : ¬ (2 ∣ N.toSubgroup.card) := by
      intro h2
      rcases cauchy_theorem N.toSubgroup isPrime_two h2 with ⟨x, hxN, hox⟩
      exact hex2 ⟨x, hxN, hox⟩
    have hcop_Nq : Nat.gcd N.toSubgroup.card q = 1 := by
      apply coprime_of_no_common_prime N.toSubgroup.card_pos (pow_two_pos f)
      intro p hp hpN hpq
      have hp2 := prime_dvd_pow hp hpq
      rcases isPrime_two.2 p hp2 with h1 | rfl
      · have := hp.1; omega
      · exact hN_odd hpN
    have hN_dvd_qq : N.toSubgroup.card ∣ (q - 1) * (q + 1) := by
      have hdvd_G := lagrange_dvd N.toSubgroup
      rw [hcardG, Nat.mul_assoc] at hdvd_G
      exact dvd_of_dvd_mul_of_coprime hdvd_G hcop_Nq
    have hqq : (q - 1) * (q + 1) = q * q - 1 := by
      have : (q - 1) * (q + 1) + 1 = q * q := by
        calc (q - 1) * (q + 1) + 1
            = (q - 1) * q + (q - 1) * 1 + 1 := by rw [Nat.mul_add]
          _ = (q - 1) * q + q := by rw [Nat.mul_one]; omega
          _ = (q - 1) * q + 1 * q := by rw [Nat.one_mul]
          _ = (q - 1 + 1) * q := (Nat.add_mul _ _ _).symm
          _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [hqq] at hN_dvd_qq
    have hN_le : N.toSubgroup.card ≤ q * q - 1 := by
      have hpos_qq : 0 < q * q - 1 := by have := Nat.mul_le_mul hq4 hq4; omega
      exact Nat.le_of_dvd hpos_qq hN_dvd_qq
    have hN_eq : N.toSubgroup.card = 1 + q * (q + 1) * a + q * (q - 1) * b := by
      rw [hN_sum, hN2_zero, ha, hb, Nat.add_zero]
    -- If a >= 1: |N| >= 1 + q*(q+1) = q^2 + q + 1 > q^2 - 1, impossible!
    have ha0 : a = 0 := by
      apply Classical.byContradiction
      intro ha_ne
      have h1 : q * (q + 1) ≤ q * (q + 1) * a := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : q * (q + 1) = q * q + q := by rw [Nat.mul_add, Nat.mul_one]
      omega
    -- If b >= 2: |N| >= 1 + 2*q*(q-1) > q^2 - 1 (since q >= 4), impossible!
    -- If b = 1: |N| = q^2 - q + 1, which lies strictly between (q^2-1)/2 and q^2-1, cannot divide q^2-1!
    have hb0 : b = 0 := by
      rw [ha0, Nat.mul_zero, Nat.add_zero] at hN_eq
      by_cases hb1 : b = 1
      · exfalso
        rw [hb1, Nat.mul_one] at hN_eq
        rcases hN_dvd_qq with ⟨t, ht⟩
        -- q^2 - 1 = (1 + q*(q-1)) * t
        have hqm1 : q * (q - 1) = q * q - q := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hlt1 : 1 + q * (q - 1) < q * q - 1 := by
          have : q ≤ q * q := Nat.le_mul_of_pos_right q (by omega)
          omega
        have hgt_half : q * q - 1 < 2 * (1 + q * (q - 1)) := by
          have hq2_ge : 4 * q ≤ q * q := Nat.mul_le_mul_right q hq4
          omega
        rw [hN_eq] at ht
        by_cases ht0 : t = 0
        · rw [ht0, Nat.mul_zero] at ht; have := Nat.mul_le_mul hq4 hq4; omega
        · by_cases ht1 : t = 1
          · rw [ht1, Nat.mul_one] at ht; omega
          · have ht2 : 2 ≤ t := by omega
            have := Nat.mul_le_mul_left (1 + q * (q - 1)) ht2
            omega
      · apply Classical.byContradiction
        intro hb_ne
        have hb2 : 2 ≤ b := by omega
        have h1 : q * (q - 1) * 2 ≤ q * (q - 1) * b := Nat.mul_le_mul_left _ hb2
        have hqm1 : q * (q - 1) = q * q - q := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hq2_ge : 4 * q ≤ q * q := Nat.mul_le_mul_right q hq4
        omega
    have hN_one : N.toSubgroup.card = 1 := by
      rw [ha0, hb0] at hN_eq; simp at hN_eq; exact hN_eq
    intro x hx
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ N.toSubgroup.card := by
      have hsub : ∀ z ∈ [FinGroup.one, x], z ∈ N.toSubgroup.elems := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact (N.toSubgroup.mem_elems _).mpr N.one_mem
        · exact (N.toSubgroup.mem_elems _).mpr hx
      have hnd : ([FinGroup.one, x] : List G).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        exact ⟨by simp; intro h; exact hne h.symm, by simp, List.nodup_nil⟩
      exact list_length_le_of_nodup_subset hnd hsub
    omega

end PSL2EvenSimplicity



/-!
===============================================================================
SECTION 6: CONCRETE REALIZATION OF PSL(2, 2^f) = SL_2(F) FOR ALL FINITE
FIELDS F OF CHARACTERISTIC 2 AND CARDINALITY q = 2^f (f >= 2)
===============================================================================
-/

/-- A finite field of characteristic 2 and cardinality 2^exp with exp >= 2. -/
class FinField2 (F : Type) where
  exp : Nat
  exp_ge_two : 2 ≤ exp
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  inv : F → F
  decEq : DecidableEq F
  elems : List F
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : F, x ∈ elems
  card_eq : elems.length = 2 ^ exp
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_self : ∀ a : F, add a a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

instance instDecEqFinField2 (F : Type) [FinField2 F] : DecidableEq F := FinField2.decEq

namespace FinField2

variable {F : Type} [FinField2 F]

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = mul a zero := by
    rw [← left_distrib, zero_add]
  rw [add_self] at h
  exact h.symm

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h2 := congrArg (add a) h
  rw [← add_assoc, ← add_assoc, add_self, zero_add, zero_add] at h2
  exact h2

theorem add_right_cancel {a b c : F} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem add_eq_zero_iff (a b : F) : add a b = zero ↔ a = b := by
  constructor
  · intro h
    have h2 : add a b = add a a := by rw [h, add_self]
    exact (add_left_cancel h2).symm
  · rintro rfl; exact add_self a

theorem inv_mul_cancel {a : F} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem mul_eq_zero_iff (a b : F) : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    by_cases ha : a = zero
    · exact Or.inl ha
    · right
      have h2 := congrArg (mul (inv a)) h
      rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h2
      exact h2
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem mul_left_cancel {a b c : F} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  have h2 := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel ha, one_mul, one_mul] at h2
  exact h2

theorem inv_ne_zero {a : F} (ha : a ≠ zero) : inv a ≠ zero := by
  intro h0
  have h1 := mul_inv_cancel a ha
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

theorem mul_ne_zero {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h0
  rcases (mul_eq_zero_iff a b).mp h0 with h | h
  · exact ha h
  · exact hb h

def fpow (a : F) : Nat → F
  | 0 => one
  | n + 1 => mul a (fpow a n)

theorem fpow_add (a : F) (m n : Nat) : fpow a (m + n) = mul (fpow a m) (fpow a n) := by
  induction m with
  | zero => simp [fpow, one_mul]
  | succ m ih => rw [Nat.succ_add, fpow, fpow, ih, mul_assoc]

theorem fpow_mul_distrib (a b : F) (n : Nat) : fpow (mul a b) n = mul (fpow a n) (fpow b n) := by
  induction n with
  | zero => simp [fpow, one_mul]
  | succ n ih =>
    simp only [fpow, ih]
    rw [mul_assoc, ← mul_assoc b, mul_comm b (fpow a n), mul_assoc (fpow a n), ← mul_assoc]

theorem fpow_zero_of_pos {n : Nat} (hn : 0 < n) : fpow (zero : F) n = zero := by
  cases n with
  | zero => omega
  | succ k => simp [fpow, zero_mul]

theorem add_sq (a b : F) : mul (add a b) (add a b) = add (mul a a) (mul b b) := by
  rw [left_distrib, right_distrib, right_distrib]
  rw [mul_comm b a, add_assoc, ← add_assoc (mul a b), add_self, zero_add]

theorem fpow_two_pow_add (a b : F) (k : Nat) :
    fpow (add a b) (2 ^ k) = add (fpow a (2 ^ k)) (fpow b (2 ^ k)) := by
  induction k with
  | zero => simp [fpow, mul_one]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow, fpow_add, fpow_add, fpow_add, ih, add_sq]

/-- Multiplicative group F^\times as a FinGroup of order 2^exp - 1. -/
structure Units (F : Type) [FinField2 F] where
  val : F
  ne_zero : val ≠ zero

theorem Units.ext {u v : Units F} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

instance instDecEqUnits : DecidableEq (Units F) := fun u v =>
  if h : u.val = v.val then isTrue (Units.ext h) else isFalse (fun heq => h (congrArg Units.val heq))

def unitsElems (F : Type) [FinField2 F] : List (Units F) :=
  (elems (F := F)).filterMap (fun x => if h : x ≠ zero then some ⟨x, h⟩ else none)

theorem mem_unitsElems (u : Units F) : u ∈ unitsElems F := by
  unfold unitsElems
  rw [List.mem_filterMap]
  refine ⟨u.val, elems_complete u.val, ?_⟩
  simp [u.ne_zero]

theorem unitsElems_nodup : (unitsElems F).Nodup := by
  unfold unitsElems
  have haux : ∀ l : List F, l.Nodup →
      (l.filterMap (fun x => if h : x ≠ zero then some (⟨x, h⟩ : Units F) else none)).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
      by_cases h0 : a ≠ zero
      · rw [List.filterMap_cons, dif_pos h0]
        apply List.nodup_cons.mpr
        refine ⟨?_, ih ht⟩
        rw [List.mem_filterMap]
        rintro ⟨x, hx, hsome⟩
        by_cases hx0 : x ≠ zero
        · rw [dif_pos hx0] at hsome
          injection hsome with hsome
          have : x = a := congrArg Units.val hsome
          exact ha (this ▸ hx)
        · rw [dif_neg hx0] at hsome; cases hsome
      · rw [List.filterMap_cons, dif_neg h0]
        exact ih ht
  exact haux elems elems_nodup

theorem unitsElems_length : (unitsElems F).length = 2 ^ (exp (F := F)) - 1 := by
  have hmap : (unitsElems F).map Units.val = (elems (F := F)).filter (fun x => decide (x ≠ zero)) := by
    unfold unitsElems
    have haux : ∀ l : List F,
        (l.filterMap (fun x => if h : x ≠ zero then some (⟨x, h⟩ : Units F) else none)).map Units.val =
        l.filter (fun x => decide (x ≠ zero)) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        by_cases h0 : a ≠ zero
        · rw [List.filterMap_cons, dif_pos h0, List.map_cons, List.filter_cons, if_pos (decide_eq_true h0), ih]
        · rw [List.filterMap_cons, dif_neg h0, List.filter_cons, if_neg (by simp [h0]), ih]
    exact haux elems
  have hlen : (unitsElems F).length = ((elems (F := F)).filter (fun x => decide (x ≠ zero))).length := by
    rw [← List.length_map Units.val, hmap]
  rw [hlen]
  have hcompl := list_filter_compl_length (elems (F := F)) (fun x => decide (x = zero))
  have h1 : ((elems (F := F)).filter (fun x => decide (x = zero))).length = 1 := by
    have : ((elems (F := F)).filter (fun x => decide (x = zero))).length = ([zero] : List F).length := by
      apply list_length_eq_of_nodup_equiv (nodup_filter _ elems_nodup) (by simp)
      intro x
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨elems_complete zero, rfl⟩
    simpa using this
  have hnf : (elems (F := F)).filter (fun x => !decide (x = zero)) =
             (elems (F := F)).filter (fun x => decide (x ≠ zero)) := by simp
  rw [h1, hnf, card_eq] at hcompl
  omega

instance instFinGroupUnits : FinGroup (Units F) where
  mul u v := ⟨mul u.val v.val, mul_ne_zero u.ne_zero v.ne_zero⟩
  one := ⟨one, fun h => zero_ne_one h.symm⟩
  inv u := ⟨inv u.val, inv_ne_zero u.ne_zero⟩
  decEq := instDecEqUnits
  elems := unitsElems F
  elems_nodup := unitsElems_nodup
  elems_complete := mem_unitsElems
  mul_assoc a b c := Units.ext (mul_assoc a.val b.val c.val)
  one_mul a := Units.ext (one_mul a.val)
  mul_one a := Units.ext (mul_one a.val)
  inv_mul_cancel a := Units.ext (inv_mul_cancel a.ne_zero)

theorem units_pow_val (u : Units F) (n : Nat) : (FinGroup.pow u n).val = fpow u.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [FinGroup.pow, fpow]
    change mul (FinGroup.pow u n).val u.val = mul u.val (fpow u.val n)
    rw [mul_comm, ih]

/-- Fermat's Little Theorem in F^\times: a^(q - 1) = 1 for all a ≠ 0. -/
theorem fpow_sub_one_eq_one {a : F} (ha : a ≠ zero) : fpow a (2 ^ (exp (F := F)) - 1) = one := by
  let u : Units F := ⟨a, ha⟩
  have hdvd : FinGroup.ord u ∣ FinGroup.card (Units F) := ord_dvd_card u
  have hcard : FinGroup.card (Units F) = 2 ^ (exp (F := F)) - 1 := unitsElems_length
  rw [hcard] at hdvd
  have hpow1 : FinGroup.pow u (2 ^ (exp (F := F)) - 1) = FinGroup.one :=
    (FinGroup.ord_dvd_iff u _).mp hdvd
  have hval := congrArg Units.val hpow1
  rw [units_pow_val] at hval
  exact hval

/-- Frobenius identity in F: a^q = a for all a ∈ F. -/
theorem fpow_card_eq_self (a : F) : fpow a (2 ^ (exp (F := F))) = a := by
  by_cases ha : a = zero
  · subst ha
    exact fpow_zero_of_pos (pow_two_pos (exp (F := F)))
  · have hpos : 1 ≤ 2 ^ (exp (F := F)) := pow_two_pos (exp (F := F))
    have hsplit : 2 ^ (exp (F := F)) = 1 + (2 ^ (exp (F := F)) - 1) := by omega
    rw [hsplit, fpow_add, fpow_sub_one_eq_one ha]
    simp [fpow, mul_one]

end FinField2

/-- The special linear group SL_2(F) = PSL_2(F) over a finite field F of characteristic 2. -/
structure SL2 (F : Type) [FinField2 F] where
  a : F
  b : F
  c : F
  d : F
  det_eq : FinField2.add (FinField2.mul a d) (FinField2.mul b c) = FinField2.one

namespace SL2

open FinField2

variable {F : Type} [FinField2 F]

theorem ext {M N : SL2 F} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    M = N := by
  cases M; cases N; cases ha; cases hb; cases hc; cases hd; rfl

instance instDecEq : DecidableEq (SL2 F) := fun M N =>
  if h : M.a = N.a ∧ M.b = N.b ∧ M.c = N.c ∧ M.d = N.d then
    isTrue (ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    isFalse (fun heq => h ⟨congrArg SL2.a heq, congrArg SL2.b heq, congrArg SL2.c heq, congrArg SL2.d heq⟩)

def slOne : SL2 F := ⟨one, zero, zero, one, by rw [one_mul, mul_zero, add_zero]⟩

def slMul (M N : SL2 F) : SL2 F where
  a := add (mul M.a N.a) (mul M.b N.c)
  b := add (mul M.a N.b) (mul M.b N.d)
  c := add (mul M.c N.a) (mul M.d N.c)
  d := add (mul M.c N.b) (mul M.d N.d)
  det_eq := by
    -- det(MN) = det(M) * det(N) = 1 * 1 = 1 in characteristic 2
    have hdet :
        add (mul (add (mul M.a N.a) (mul M.b N.c)) (add (mul M.c N.b) (mul M.d N.d)))
            (mul (add (mul M.a N.b) (mul M.b N.d)) (add (mul M.c N.a) (mul M.d N.c))) =
        mul (add (mul M.a M.d) (mul M.b M.c)) (add (mul N.a N.d) (mul N.b N.c)) := by
      -- Expand both sides completely into sums of 4-fold products; cross terms cancel by add_self!
      simp only [left_distrib, right_distrib]
      -- LHS has 8 terms:
      -- t1 = (Ma*Na)*(Mc*Nb), t2 = (Ma*Na)*(Md*Nd), t3 = (Mb*Nc)*(Mc*Nb), t4 = (Mb*Nc)*(Md*Nd)
      -- t5 = (Ma*Nb)*(Mc*Na), t6 = (Ma*Nb)*(Md*Nc), t7 = (Mb*Nd)*(Mc*Na), t8 = (Mb*Nd)*(Md*Nc)
      -- Notice t1 = t5 and t4 = t8!
      have ht15 : mul (mul M.a N.a) (mul M.c N.b) = mul (mul M.a N.b) (mul M.c N.a) := by
        rw [mul_assoc, ← mul_assoc N.a, mul_comm N.a M.c, mul_assoc M.c, mul_comm N.a N.b,
            ← mul_assoc M.c, mul_comm M.c N.b, mul_assoc N.b, ← mul_assoc]
      have ht48 : mul (mul M.b N.c) (mul M.d N.d) = mul (mul M.b N.d) (mul M.d N.c) := by
        rw [mul_assoc, ← mul_assoc N.c, mul_comm N.c M.d, mul_assoc M.d, mul_comm N.c N.d,
            ← mul_assoc M.d, mul_comm M.d N.d, mul_assoc N.d, ← mul_assoc]
      have ht2 : mul (mul M.a N.a) (mul M.d N.d) = mul (mul M.a M.d) (mul N.a N.d) := by
        rw [mul_assoc, ← mul_assoc N.a, mul_comm N.a M.d, mul_assoc M.d, ← mul_assoc]
      have ht3 : mul (mul M.b N.c) (mul M.c N.b) = mul (mul M.b M.c) (mul N.b N.c) := by
        rw [mul_assoc, ← mul_assoc N.c, mul_comm N.c M.c, mul_assoc M.c, mul_comm N.c N.b, ← mul_assoc]
      have ht6 : mul (mul M.a N.b) (mul M.d N.c) = mul (mul M.a M.d) (mul N.b N.c) := by
        rw [mul_assoc, ← mul_assoc N.b, mul_comm N.b M.d, mul_assoc M.d, ← mul_assoc]
      have ht7 : mul (mul M.b N.d) (mul M.c N.a) = mul (mul M.b M.c) (mul N.a N.d) := by
        rw [mul_assoc, ← mul_assoc N.d, mul_comm N.d M.c, mul_assoc M.c, mul_comm N.d N.a, ← mul_assoc]
      rw [ht15, ht48, ht2, ht3, ht6, ht7]
      generalize mul (mul M.a N.b) (mul M.c N.a) = x1
      generalize mul (mul M.b N.d) (mul M.d N.c) = x4
      generalize mul (mul M.a M.d) (mul N.a N.d) = y1
      generalize mul (mul M.b M.c) (mul N.b N.c) = y2
      generalize mul (mul M.a M.d) (mul N.b N.c) = y3
      generalize mul (mul M.b M.c) (mul N.a N.d) = y4
      have hA : ∀ u v w z : F, add (add u v) (add w z) = add (add u w) (add v z) := by
        intro u v w z
        rw [add_assoc, ← add_assoc v, add_comm v w, add_assoc w, ← add_assoc]
      calc add (add (add x1 y2) (add y1 x4)) (add (add x1 y4) (add y3 x4))
          = add (add (add x1 y2) (add x1 y4)) (add (add y1 x4) (add y3 x4)) := hA _ _ _ _
        _ = add (add (add x1 x1) (add y2 y4)) (add (add y1 y3) (add x4 x4)) := by rw [hA x1 y2 x1 y4, hA y1 x4 y3 x4]
        _ = add (add zero (add y2 y4)) (add (add y1 y3) zero) := by rw [add_self, add_self]
        _ = add (add y1 y4) (add y3 y2) := by
            rw [zero_add, add_zero, add_comm (add y2 y4), hA, add_comm y3 y4, hA, add_comm y2 y3]
    rw [hdet, M.det_eq, N.det_eq, one_mul]

/-- In characteristic 2, the inverse of (a b; c d) with ad + bc = 1 is (d b; c a)! -/
def slInv (M : SL2 F) : SL2 F where
  a := M.d
  b := M.b
  c := M.c
  d := M.a
  det_eq := by rw [mul_comm M.d M.a]; exact M.det_eq

theorem slMul_assoc (A B C : SL2 F) : slMul (slMul A B) C = slMul A (slMul B C) := by
  have hA : ∀ u v w z : F, add (add u v) (add w z) = add (add u w) (add v z) := by
    intro u v w z
    rw [add_assoc, ← add_assoc v, add_comm v w, add_assoc w, ← add_assoc]
  apply ext <;> simp only [slMul, left_distrib, right_distrib, mul_assoc] <;> exact hA _ _ _ _

theorem slOne_mul (M : SL2 F) : slMul slOne M = M := by
  apply ext <;> simp [slMul, slOne, one_mul, zero_mul, add_zero, zero_add]

theorem slMul_one (M : SL2 F) : slMul M slOne = M := by
  apply ext <;> simp [slMul, slOne, mul_one, mul_zero, add_zero, zero_add]

theorem slMul_left_inv (M : SL2 F) : slMul (slInv M) M = slOne := by
  apply ext
  · simp only [slMul, slInv, slOne]; rw [mul_comm M.d M.a]; exact M.det_eq
  · simp only [slMul, slInv, slOne]; rw [mul_comm M.d M.b]; exact add_self _
  · simp only [slMul, slInv, slOne]; rw [mul_comm M.c M.a]; exact add_self _
  · simp only [slMul, slInv, slOne]; rw [mul_comm M.c M.b, add_comm]; exact M.det_eq

/-- Explicit enumeration of SL2 F: for every nonzero (a, b) ∈ F^2 and every free parameter t ∈ F,
    there is a unique matrix in SL2 F. -/
def mkFromRow (a b t : F) (hab : a ≠ zero ∨ b ≠ zero) : SL2 F :=
  if ha : a ≠ zero then
    ⟨a, b, t, mul (inv a) (add one (mul b t)), by
      rw [← mul_assoc, mul_inv_cancel a ha, one_mul, add_assoc, add_self, add_zero]⟩
  else
    have hb : b ≠ zero := hab.resolve_left ha
    ⟨a, b, inv b, t, by
      have ha0 : a = zero := Classical.byContradiction ha
      rw [ha0, zero_mul, zero_add, mul_inv_cancel b hb]⟩

def sl2Elems (F : Type) [FinField2 F] : List (SL2 F) :=
  (elems (F := F)).flatMap fun a =>
    (elems (F := F)).flatMap fun b =>
      if hab : a ≠ zero ∨ b ≠ zero then
        (elems (F := F)).map fun t => mkFromRow a b t hab
      else
        []

theorem mem_sl2Elems (M : SL2 F) : M ∈ sl2Elems F := by
  unfold sl2Elems
  rw [List.mem_flatMap]
  refine ⟨M.a, elems_complete M.a, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨M.b, elems_complete M.b, ?_⟩
  have hab : M.a ≠ zero ∨ M.b ≠ zero := by
    by_cases ha : M.a = zero
    · right
      intro hb
      have h := M.det_eq
      rw [ha, hb, zero_mul, zero_mul, add_zero] at h
      exact zero_ne_one h
    · exact Or.inl ha
  simp only [hab, ↓reduceDIte, List.mem_map]
  by_cases ha : M.a ≠ zero
  · refine ⟨M.c, elems_complete M.c, ?_⟩
    unfold mkFromRow; rw [dif_pos ha]
    apply ext
    · rfl
    · rfl
    · rfl
    · have hdet : mul M.a M.d = add one (mul M.b M.c) := by
        have := congrArg (fun x => add x (mul M.b M.c)) M.det_eq
        rw [add_assoc, add_self, add_zero] at this
        exact this
      have := congrArg (mul (inv M.a)) hdet
      rw [← mul_assoc, inv_mul_cancel ha, one_mul] at this
      exact this.symm
  · refine ⟨M.d, elems_complete M.d, ?_⟩
    unfold mkFromRow; rw [dif_neg ha]
    apply ext
    · rfl
    · rfl
    · have ha0 : M.a = zero := Classical.byContradiction ha
      have hb : M.b ≠ zero := hab.resolve_left ha
      have hdet := M.det_eq
      rw [ha0, zero_mul, zero_add] at hdet
      have := congrArg (mul (inv M.b)) hdet
      rw [← mul_assoc, inv_mul_cancel hb, one_mul, mul_one] at this
      exact this.symm
    · rfl

theorem mkFromRow_inj {a₁ b₁ t₁ a₂ b₂ t₂ : F} {h₁ : a₁ ≠ zero ∨ b₁ ≠ zero} {h₂ : a₂ ≠ zero ∨ b₂ ≠ zero}
    (heq : mkFromRow a₁ b₁ t₁ h₁ = mkFromRow a₂ b₂ t₂ h₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ t₁ = t₂ := by
  have ha : a₁ = a₂ := by
    have := congrArg SL2.a heq
    unfold mkFromRow at this
    split at this <;> split at this <;> exact this
  have hb : b₁ = b₂ := by
    have := congrArg SL2.b heq
    unfold mkFromRow at this
    split at this <;> split at this <;> exact this
  subst ha; subst hb
  refine ⟨rfl, rfl, ?_⟩
  by_cases ha1 : a₁ ≠ zero
  · have := congrArg SL2.c heq
    simpa [mkFromRow, ha1] using this
  · have := congrArg SL2.d heq
    simpa [mkFromRow, ha1] using this

theorem sl2Elems_nodup : (sl2Elems F).Nodup := by
  -- Use a clean helper: flatMap over Nodup lists with disjoint images is Nodup
  have hflat : ∀ {α β : Type} (l : List α) (g : α → List β),
      l.Nodup → (∀ x ∈ l, (g x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ g x → z ∉ g y) →
      (l.flatMap g).Nodup := by
    intro α β l g hl hgn hdisj
    induction l with
    | nil => simp
    | cons x t ih =>
      rcases List.nodup_cons.mp hl with ⟨hxt, htn⟩
      simp only [List.flatMap_cons]
      apply List.nodup_append.mpr
      refine ⟨hgn x (by simp), ih htn (fun y hy => hgn y (by simp [hy]))
        (fun a ha b hb hab => hdisj a (by simp [ha]) b (by simp [hb]) hab), ?_⟩
      intro z hz w hw hzw
      subst hzw
      rw [List.mem_flatMap] at hw
      rcases hw with ⟨y, hyt, hzy⟩
      have hxy : x ≠ y := fun h => hxt (h ▸ hyt)
      exact hdisj x (by simp) y (by simp [hyt]) hxy z hz hzy
  unfold sl2Elems
  apply hflat elems _ elems_nodup
  · intro a _
    apply hflat elems _ elems_nodup
    · intro b _
      by_cases hab : a ≠ zero ∨ b ≠ zero
      · simp only [hab, ↓reduceDIte]
        apply nodup_map_of_inj _ elems_nodup
        intro t₁ _ t₂ _ heq
        exact (mkFromRow_inj heq).2.2
      · simp [hab]
    · intro b₁ _ b₂ _ hbne M hM1 hM2
      by_cases h1 : a ≠ zero ∨ b₁ ≠ zero
      · simp only [h1, ↓reduceDIte, List.mem_map] at hM1
        by_cases h2 : a ≠ zero ∨ b₂ ≠ zero
        · simp only [h2, ↓reduceDIte, List.mem_map] at hM2
          rcases hM1 with ⟨t₁, _, rfl⟩
          rcases hM2 with ⟨t₂, _, heq⟩
          exact hbne (mkFromRow_inj heq).2.1.symm
        · simp [h2] at hM2
      · simp [h1] at hM1
  · intro a₁ _ a₂ _ hane M hM1 hM2
    rw [List.mem_flatMap] at hM1 hM2
    rcases hM1 with ⟨b₁, _, hM1⟩
    rcases hM2 with ⟨b₂, _, hM2⟩
    by_cases h1 : a₁ ≠ zero ∨ b₁ ≠ zero
    · simp only [h1, ↓reduceDIte, List.mem_map] at hM1
      by_cases h2 : a₂ ≠ zero ∨ b₂ ≠ zero
      · simp only [h2, ↓reduceDIte, List.mem_map] at hM2
        rcases hM1 with ⟨t₁, _, rfl⟩
        rcases hM2 with ⟨t₂, _, heq⟩
        exact hane (mkFromRow_inj heq).1.symm
      · simp [h2] at hM2
    · simp [h1] at hM1

theorem sl2Elems_length :
    (sl2Elems F).length = 2 ^ (exp (F := F)) * (2 ^ (exp (F := F)) - 1) * (2 ^ (exp (F := F)) + 1) := by
  let q := 2 ^ (exp (F := F))
  have hq4 : 4 ≤ q := by
    have hf := exp_ge_two (F := F)
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (exp (F := F)) := Nat.pow_le_pow_right (by decide) hf
  have hlen_flatMap : ∀ {α β : Type} (l : List α) (g : α → List β),
      (l.flatMap g).length = (l.map (fun x => (g x).length)).sum := by
    intro α β l g
    induction l with
    | nil => simp
    | cons x t ih => simp [List.flatMap_cons, List.length_append, ih]
  have hsum_const : ∀ {α : Type} (l : List α) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
    intro α l c
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [Nat.succ_mul, Nat.add_comm]
  unfold sl2Elems
  rw [hlen_flatMap]
  -- For a ≠ 0: inner sum is q * q. For a = 0: inner sum is (q - 1) * q.
  have hinner : ∀ a : F,
      ((elems (F := F)).flatMap (fun b =>
        if hab : a ≠ zero ∨ b ≠ zero then (elems (F := F)).map (fun t => mkFromRow a b t hab) else [])).length =
      if a = zero then (q - 1) * q else q * q := by
    intro a
    rw [hlen_flatMap]
    by_cases ha : a = zero
    · simp only [ha, ↓reduceIte]
      have hmap_eq : (elems (F := F)).map (fun b =>
          (if hab : (zero : F) ≠ zero ∨ b ≠ zero then (elems (F := F)).map (fun t => mkFromRow zero b t hab) else []).length) =
          (elems (F := F)).map (fun b => if b = zero then 0 else q) := by
        apply List.map_congr_left
        intro b _
        by_cases hb : b = zero
        · simp [hb]
        · have hab : (zero : F) ≠ zero ∨ b ≠ zero := Or.inr hb
          simp [hb, List.length_map, card_eq, q]
      rw [hmap_eq]
      -- Sum of (if b = zero then 0 else q) over elems = (q - 1) * q
      have hsum_skip : ∀ (l : List F), l.Nodup → zero ∈ l →
          (l.map (fun b => if b = zero then 0 else q)).sum = (l.length - 1) * q := by
        intro l hnd hmem
        induction l with
        | nil => simp at hmem
        | cons x t ih =>
          rcases List.nodup_cons.mp hnd with ⟨hxt, htn⟩
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          by_cases hx : x = zero
          · subst hx
            have hall : t.map (fun b => if b = zero then 0 else q) = t.map (fun _ => q) := by
              apply List.map_congr_left
              intro b hb
              have hbz : b ≠ zero := fun h => hxt (h ▸ hb)
              simp [hbz]
            rw [if_pos rfl, Nat.zero_add, hall, hsum_const]
            simp
          · simp only [hx, ↓reduceIte]
            have hzt : zero ∈ t := by
              rcases List.mem_cons.mp hmem with rfl | h
              · exact absurd rfl hx
              · exact h
            rw [ih htn hzt]
            have htpos : 1 ≤ t.length := by
              cases t with
              | nil => simp at hzt
              | cons _ _ => simp
            have : t.length + 1 - 1 = (t.length - 1) + 1 := by omega
            rw [this, Nat.succ_mul, Nat.add_comm]
      rw [hsum_skip elems elems_nodup (elems_complete zero), card_eq]
    · simp only [ha, ↓reduceIte]
      have hmap_eq : (elems (F := F)).map (fun b =>
          (if hab : a ≠ zero ∨ b ≠ zero then (elems (F := F)).map (fun t => mkFromRow a b t hab) else []).length) =
          (elems (F := F)).map (fun _ => q) := by
        apply List.map_congr_left
        intro b _
        have hab : a ≠ zero ∨ b ≠ zero := Or.inl ha
        simp [hab, List.length_map, card_eq, q]
      rw [hmap_eq, hsum_const, card_eq]
  have houter : (elems (F := F)).map (fun a =>
      ((elems (F := F)).flatMap (fun b =>
        if hab : a ≠ zero ∨ b ≠ zero then (elems (F := F)).map (fun t => mkFromRow a b t hab) else [])).length) =
      (elems (F := F)).map (fun a => if a = zero then (q - 1) * q else q * q) := by
    apply List.map_congr_left
    intro a _; exact hinner a
  rw [houter]
  have hsum_outer : ∀ (l : List F), l.Nodup → zero ∈ l →
      (l.map (fun a => if a = zero then (q - 1) * q else q * q)).sum =
      (q - 1) * q + (l.length - 1) * (q * q) := by
    intro l hnd hmem
    induction l with
    | nil => simp at hmem
    | cons x t ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxt, htn⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      by_cases hx : x = zero
      · subst hx
        have hall : t.map (fun a => if a = zero then (q - 1) * q else q * q) = t.map (fun _ => q * q) := by
          apply List.map_congr_left
          intro a ha
          have haz : a ≠ zero := fun h => hxt (h ▸ ha)
          simp [haz]
        rw [if_pos rfl, hall, hsum_const]
        simp
      · simp only [hx, ↓reduceIte]
        have hzt : zero ∈ t := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hx
          · exact h
        rw [ih htn hzt]
        have htpos : 1 ≤ t.length := by
          cases t with
          | nil => simp at hzt
          | cons _ _ => simp
        have : t.length + 1 - 1 = (t.length - 1) + 1 := by omega
        rw [this, Nat.succ_mul]
        omega
  rw [hsum_outer elems elems_nodup (elems_complete zero), card_eq]
  -- (q - 1) * q + (q - 1) * (q * q) = q * (q - 1) * (q + 1)
  calc (q - 1) * q + (q - 1) * (q * q)
      = (q - 1) * (q + q * q) := (Nat.mul_add (q - 1) q (q * q)).symm
    _ = (q - 1) * (q * 1 + q * q) := by rw [Nat.mul_one]
    _ = (q - 1) * (q * (1 + q)) := by rw [← Nat.mul_add]
    _ = q * (q - 1) * (q + 1) := by
        rw [Nat.add_comm 1 q, ← Nat.mul_assoc, Nat.mul_comm (q - 1) q]

instance instFinGroup : FinGroup (SL2 F) where
  mul := slMul
  one := slOne
  inv := slInv
  decEq := instDecEq
  elems := sl2Elems F
  elems_nodup := sl2Elems_nodup
  elems_complete := mem_sl2Elems
  mul_assoc := slMul_assoc
  one_mul := slOne_mul
  mul_one := slMul_one
  inv_mul_cancel := slMul_left_inv

end SL2


namespace SL2

open FinField2

variable {F : Type} [FinField2 F]

/-- Trace of a 2x2 matrix M ∈ SL2 F. -/
def trace (M : SL2 F) : F := add M.a M.d

/-- The 2-dimensional commutative F-algebra A_t = F[X] / (X^2 + t*X + 1) represented as F × F,
    where (u, v) represents u*α + v*1 with α^2 = t*α + 1. -/
structure QuadAlg (F : Type) (t : F) where
  u : F
  v : F

namespace QuadAlg

omit [FinField2 F] in
theorem ext {t : F} {x y : QuadAlg F t} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; cases hu; cases hv; rfl

def qzero (t : F) : QuadAlg F t := ⟨zero, zero⟩
def qone (t : F) : QuadAlg F t := ⟨zero, one⟩
def qgen (t : F) : QuadAlg F t := ⟨one, zero⟩

def qadd {t : F} (x y : QuadAlg F t) : QuadAlg F t := ⟨add x.u y.u, add x.v y.v⟩

/-- Multiplication in F[α]/(α^2 = t*α + 1):
    (u1 α + v1)(u2 α + v2) = (u1 v2 + v1 u2 + t u1 u2) α + (v1 v2 + u1 u2). -/
def qmul {t : F} (x y : QuadAlg F t) : QuadAlg F t :=
  ⟨add (add (mul x.u y.v) (mul x.v y.u)) (mul t (mul x.u y.u)),
   add (mul x.v y.v) (mul x.u y.u)⟩

def qpow {t : F} (x : QuadAlg F t) : Nat → QuadAlg F t
  | 0 => qone t
  | n + 1 => qmul (qpow x n) x

theorem qadd_comm {t : F} (x y : QuadAlg F t) : qadd x y = qadd y x :=
  ext (add_comm _ _) (add_comm _ _)

theorem qadd_assoc {t : F} (x y z : QuadAlg F t) : qadd (qadd x y) z = qadd x (qadd y z) :=
  ext (add_assoc _ _ _) (add_assoc _ _ _)

theorem qzero_add {t : F} (x : QuadAlg F t) : qadd (qzero t) x = x :=
  ext (zero_add _) (zero_add _)

theorem qadd_self {t : F} (x : QuadAlg F t) : qadd x x = qzero t :=
  ext (add_self _) (add_self _)

theorem qmul_comm {t : F} (x y : QuadAlg F t) : qmul x y = qmul y x := by
  apply ext
  · simp only [qmul]
    rw [mul_comm x.u y.v, mul_comm x.v y.u, add_comm (mul y.v x.u), mul_comm x.u y.u]
  · simp only [qmul]
    rw [mul_comm x.v y.v, mul_comm x.u y.u]

theorem qone_mul {t : F} (x : QuadAlg F t) : qmul (qone t) x = x := by
  apply ext
  · simp [qmul, qone, zero_mul, one_mul, mul_zero, zero_add, add_zero]
  · simp [qmul, qone, zero_mul, one_mul, add_zero]

theorem qmul_one {t : F} (x : QuadAlg F t) : qmul x (qone t) = x := by
  rw [qmul_comm]; exact qone_mul x

theorem qleft_distrib {t : F} (x y z : QuadAlg F t) :
    qmul x (qadd y z) = qadd (qmul x y) (qmul x z) := by
  have hA : ∀ a b c d : F, add (add a b) (add c d) = add (add a c) (add b d) := by
    intro a b c d; rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]
  apply ext
  · simp only [qmul, qadd, left_distrib]
    rw [hA (mul x.u y.v) (mul x.u z.v), hA]
  · simp only [qmul, qadd, left_distrib]
    exact hA _ _ _ _

theorem qmul_assoc {t : F} (x y z : QuadAlg F t) :
    qmul (qmul x y) z = qmul x (qmul y z) := by
  have hA : ∀ a b c d : F, add (add a b) (add c d) = add (add a c) (add b d) := by
    intro a b c d; rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]
  -- Helper: check u and v components directly by expanding
  apply ext
  · simp only [qmul, left_distrib, right_distrib, mul_assoc]
    -- Both sides are sums of 7 monomials in F; normalize all products to canonical order
    generalize x.u = xu; generalize x.v = xv
    generalize y.u = yu; generalize y.v = yv
    generalize z.u = zu; generalize z.v = zv
    -- Wait: LHS has 8 terms and RHS has 8 terms! Let's check RHS terms:
    -- RHS = ((xu*(yv*zv) + xu*(yu*zu)) + (xv*(yu*zv) + xv*(yv*zu) + xv*(t*(yu*zu)))) + (t*(xu*(yu*zv)) + t*(xu*(yv*zu)) + t*(xu*(t*(yu*zu))))
    have r1 : mul xv (mul t (mul yu zu)) = mul t (mul xv (mul yu zu)) := by rw [← mul_assoc, mul_comm xv t, mul_assoc]
    have r2 : mul t (mul xu (mul t (mul yu zu))) = mul t (mul t (mul xu (mul yu zu))) := by
      rw [← mul_assoc xu t, mul_comm xu t, mul_assoc t xu]
    rw [r1, r2]
    generalize mul xu (mul yv zv) = a1
    generalize mul xv (mul yu zv) = a2
    generalize mul t (mul xu (mul yu zv)) = a3
    generalize mul xv (mul yv zu) = a4
    generalize mul xu (mul yu zu) = a5
    generalize mul t (mul xu (mul yv zu)) = a6
    generalize mul t (mul xv (mul yu zu)) = a7
    generalize mul t (mul t a5) = a8
    calc add (add (add (add a1 a2) a3) (add a4 a5)) (add (add a6 a7) a8)
        = add (add (add a1 a2) (add a3 (add a4 a5))) (add (add a6 a7) a8) := by rw [add_assoc (add a1 a2)]
      _ = add (add (add a1 a2) (add (add a5 a4) a3)) (add (add a6 a7) a8) := by
            rw [add_comm a3 (add a4 a5), add_comm a4 a5]
      _ = add (add (add (add a1 a2) (add a5 a4)) a3) (add (add a6 a7) a8) := by
            rw [← add_assoc (add a1 a2) (add a5 a4) a3]
      _ = add (add (add a1 a5) (add a2 a4)) (add a3 (add (add a6 a7) a8)) := by
            rw [hA a1 a2 a5 a4, add_assoc]
      _ = add (add (add a1 a5) (add a2 a4)) (add (add a7 (add a3 a6)) a8) := by
            rw [← add_assoc a3 (add a6 a7) a8, add_comm a6 a7, ← add_assoc a3 a7 a6,
                add_comm a3 a7, add_assoc a7 a3 a6]
      _ = add (add (add a1 a5) (add (add a2 a4) a7)) (add (add a3 a6) a8) := by
            rw [add_assoc a7 (add a3 a6) a8, ← add_assoc (add (add a1 a5) (add a2 a4)) a7,
                add_assoc (add a1 a5) (add a2 a4) a7]
  · simp only [qmul, left_distrib, right_distrib, mul_assoc]
    generalize x.u = xu; generalize x.v = xv
    generalize y.u = yu; generalize y.v = yv
    generalize z.u = zu; generalize z.v = zv
    have s2 : mul xu (mul t (mul yu zu)) = mul t (mul xu (mul yu zu)) := by rw [← mul_assoc, mul_comm xu t, mul_assoc]
    rw [s2]
    generalize mul xv (mul yv zv) = b1
    generalize mul xu (mul yu zv) = b2
    generalize mul xu (mul yv zu) = b3
    generalize mul xv (mul yu zu) = b4
    generalize mul t (mul xu (mul yu zu)) = b5
    -- LHS: (b1 + b2) + ((b3 + b4) + b5)
    -- RHS: (b1 + b4) + ((b2 + b3) + b5)
    calc add (add b1 b2) (add (add b3 b4) b5)
        = add (add (add b1 b2) (add b3 b4)) b5 := (add_assoc _ _ _).symm
      _ = add (add (add b1 b2) (add b4 b3)) b5 := by rw [add_comm b3 b4]
      _ = add (add (add b1 b4) (add b2 b3)) b5 := by rw [hA b1 b2 b4 b3]
      _ = add (add b1 b4) (add (add b2 b3) b5) := add_assoc _ _ _

theorem qpow_add {t : F} (x : QuadAlg F t) (m n : Nat) :
    qpow x (m + n) = qmul (qpow x m) (qpow x n) := by
  induction n with
  | zero => simp [qpow, qmul_one]
  | succ n ih =>
    rw [Nat.add_succ, qpow, qpow, ih, qmul_assoc]

theorem qpow_mul_distrib {t : F} (x y : QuadAlg F t) (n : Nat) :
    qpow (qmul x y) n = qmul (qpow x n) (qpow y n) := by
  induction n with
  | zero => simp [qpow, qone_mul]
  | succ n ih =>
    simp only [qpow, ih]
    rw [qmul_assoc, ← qmul_assoc (qpow y n) x, qmul_comm (qpow y n) x, qmul_assoc x, ← qmul_assoc]

theorem qadd_sq {t : F} (x y : QuadAlg F t) :
    qmul (qadd x y) (qadd x y) = qadd (qmul x x) (qmul y y) := by
  rw [qleft_distrib, qmul_comm (qadd x y) x, qleft_distrib, qmul_comm (qadd x y) y, qleft_distrib]
  rw [qmul_comm y x, qadd_assoc, ← qadd_assoc (qmul x y), qadd_self, qzero_add]

theorem qpow_two_pow_add {t : F} (x y : QuadAlg F t) (k : Nat) :
    qpow (qadd x y) (2 ^ k) = qadd (qpow x (2 ^ k)) (qpow y (2 ^ k)) := by
  induction k with
  | zero => simp [qpow, qone_mul]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow, qpow_add, qpow_add, qpow_add, ih, qadd_sq]

/-- Scalar embedding F → QuadAlg F t: c ↦ (0, c). -/
def qscalar (t : F) (c : F) : QuadAlg F t := ⟨zero, c⟩

theorem qpow_qscalar (t c : F) (n : Nat) : qpow (qscalar t c) n = qscalar t (fpow c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qpow, ih]
    apply ext
    · simp [qmul, qscalar, zero_mul, mul_zero, add_zero]
    · simp [qmul, qscalar, fpow, zero_mul, add_zero, mul_comm]

/-- Cayley-Hamilton realization: evaluating (u, v) ∈ QuadAlg F (trace M) at M gives u*M + v*I. -/
def evalMat (M : SL2 F) (x : QuadAlg F (trace M)) : F × F × F × F :=
  (add (mul x.u M.a) x.v, mul x.u M.b, mul x.u M.c, add (mul x.u M.d) x.v)

/-- Cayley-Hamilton in char 2: M^2 = trace(M) * M + I, so evalMat is multiplicative! -/
theorem evalMat_qpow_eq_pow (M : SL2 F) (n : Nat) :
    evalMat M (qpow (qgen (trace M)) n) =
      ((FinGroup.pow M n).a, (FinGroup.pow M n).b, (FinGroup.pow M n).c, (FinGroup.pow M n).d) := by
  induction n with
  | zero =>
    simp only [qpow, qone, evalMat, FinGroup.pow]
    change (add (mul zero M.a) one, mul zero M.b, mul zero M.c, add (mul zero M.d) one) = (one, zero, zero, one)
    simp [zero_mul, zero_add]
  | succ n ih =>
    -- Let P = FinGroup.pow M n, and (u, v) = qpow (qgen t) n.
    -- By ih: P.a = u*M.a + v, P.b = u*M.b, P.c = u*M.c, P.d = u*M.d + v.
    -- Also qpow (qgen t) (n+1) = qmul (u, v) (1, 0) = (v + t*u, u).
    -- Compute (P * M) entries using M.a*M.a + M.b*M.c = t*M.a + 1, etc.
    have hpa : (FinGroup.pow M n).a = add (mul (qpow (qgen (trace M)) n).u M.a) (qpow (qgen (trace M)) n).v := by
      have := congrArg Prod.fst ih; exact this.symm
    have hpb : (FinGroup.pow M n).b = mul (qpow (qgen (trace M)) n).u M.b := by
      have := congrArg (fun p => p.2.1) ih; exact this.symm
    have hpc : (FinGroup.pow M n).c = mul (qpow (qgen (trace M)) n).u M.c := by
      have := congrArg (fun p => p.2.2.1) ih; exact this.symm
    have hpd : (FinGroup.pow M n).d = add (mul (qpow (qgen (trace M)) n).u M.d) (qpow (qgen (trace M)) n).v := by
      have := congrArg (fun p => p.2.2.2) ih; exact this.symm
    -- Four Cayley-Hamilton identities for M:
    have hCH_a : add (mul M.a M.a) (mul M.b M.c) = add (mul (trace M) M.a) one := by
      unfold trace
      rw [right_distrib, ← M.det_eq, mul_comm M.d M.a, ← add_assoc, add_assoc (mul M.a M.a), add_self, add_zero]
    have hCH_b : add (mul M.a M.b) (mul M.b M.d) = mul (trace M) M.b := by
      unfold trace
      rw [right_distrib, mul_comm M.b M.d]
    have hCH_c : add (mul M.c M.a) (mul M.d M.c) = mul (trace M) M.c := by
      unfold trace
      rw [right_distrib, mul_comm M.c M.a]
    have hCH_d : add (mul M.c M.b) (mul M.d M.d) = add (mul (trace M) M.d) one := by
      unfold trace
      rw [right_distrib, ← M.det_eq, mul_comm M.c M.b, add_comm (mul M.a M.d) (mul M.b M.c),
          add_comm (mul M.a M.d) (mul M.d M.d), ← add_assoc, add_assoc (mul M.d M.d),
          add_comm (mul M.a M.d) (mul M.b M.c), ← add_assoc (mul M.d M.d), add_assoc (add (mul M.d M.d) (mul M.b M.c)),
          add_self, add_zero, add_comm]
    let u := (qpow (qgen (trace M)) n).u
    let v := (qpow (qgen (trace M)) n).v
    have hqstep : qpow (qgen (trace M)) (n + 1) = ⟨add v (mul (trace M) u), u⟩ := by
      rw [qpow]
      apply ext
      · change add (add (mul u zero) (mul v one)) (mul (trace M) (mul u one)) = add v (mul (trace M) u)
        rw [mul_zero, mul_one, zero_add, mul_one]
      · change add (mul v zero) (mul u one) = u
        rw [mul_zero, mul_one, zero_add]
    rw [hqstep]
    simp only [evalMat, FinGroup.pow]
    change (add (mul (add v (mul (trace M) u)) M.a) u,
            mul (add v (mul (trace M) u)) M.b,
            mul (add v (mul (trace M) u)) M.c,
            add (mul (add v (mul (trace M) u)) M.d) u) =
           (add (mul (FinGroup.pow M n).a M.a) (mul (FinGroup.pow M n).b M.c),
            add (mul (FinGroup.pow M n).a M.b) (mul (FinGroup.pow M n).b M.d),
            add (mul (FinGroup.pow M n).c M.a) (mul (FinGroup.pow M n).d M.c),
            add (mul (FinGroup.pow M n).c M.b) (mul (FinGroup.pow M n).d M.d))
    rw [hpa, hpb, hpc, hpd]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only
      change add (mul (add v (mul (trace M) u)) M.a) u = add (mul (add (mul u M.a) v) M.a) (mul (mul u M.b) M.c)
      rw [right_distrib (mul u M.a) v M.a, mul_assoc u M.a M.a, mul_assoc u M.b M.c]
      rw [add_comm (mul u (mul M.a M.a)) (mul v M.a), add_assoc, ← left_distrib u, hCH_a]
      rw [left_distrib u, mul_one, right_distrib v, mul_comm (trace M) u, mul_assoc u (trace M) M.a, ← add_assoc]
    · dsimp only
      change mul (add v (mul (trace M) u)) M.b = add (mul (add (mul u M.a) v) M.b) (mul (mul u M.b) M.d)
      rw [right_distrib (mul u M.a) v M.b, mul_assoc u M.a M.b, mul_assoc u M.b M.d]
      rw [add_comm (mul u (mul M.a M.b)) (mul v M.b), add_assoc, ← left_distrib u, hCH_b]
      rw [right_distrib v, mul_comm (trace M) u, mul_assoc u (trace M) M.b]
    · dsimp only
      change mul (add v (mul (trace M) u)) M.c = add (mul (mul u M.c) M.a) (mul (add (mul u M.d) v) M.c)
      rw [right_distrib (mul u M.d) v M.c, mul_assoc u M.c M.a, mul_assoc u M.d M.c]
      rw [add_comm (mul u (mul M.d M.c)) (mul v M.c), ← add_assoc, add_comm (mul u (mul M.c M.a)) (mul v M.c),
          add_assoc, ← left_distrib u, hCH_c]
      rw [right_distrib v, mul_comm (trace M) u, mul_assoc u (trace M) M.c]
    · dsimp only
      change add (mul (add v (mul (trace M) u)) M.d) u = add (mul (mul u M.c) M.b) (mul (add (mul u M.d) v) M.d)
      rw [right_distrib (mul u M.d) v M.d, mul_assoc u M.c M.b, mul_assoc u M.d M.d]
      rw [add_comm (mul u (mul M.d M.d)) (mul v M.d), ← add_assoc, add_comm (mul u (mul M.c M.b)) (mul v M.d),
          add_assoc, ← left_distrib u, hCH_d]
      rw [left_distrib u, mul_one, right_distrib v, mul_comm (trace M) u, mul_assoc u (trace M) M.d, ← add_assoc]

/-- Corollary: if α^n = 1 in QuadAlg F (trace M), then M^n = I in SL2 F! -/
theorem pow_eq_one_of_qpow_eq_one (M : SL2 F) (n : Nat)
    (h : qpow (qgen (trace M)) n = qone (trace M)) :
    FinGroup.pow M n = FinGroup.one := by
  have hev := evalMat_qpow_eq_pow M n
  rw [h] at hev
  simp only [evalMat, qone, zero_mul, zero_add] at hev
  apply SL2.ext
  · exact (congrArg Prod.fst hev).symm
  · exact (congrArg (fun p => p.2.1) hev).symm
  · exact (congrArg (fun p => p.2.2.1) hev).symm
  · exact (congrArg (fun p => p.2.2.2) hev).symm

/-- Split case: if X^2 + t*X + 1 has a root λ ∈ F with t ≠ 0, then α^(q-1) = 1 in QuadAlg F t! -/
theorem qpow_sub_one_eq_one_of_root {t lam : F} (ht : t ≠ zero)
    (hroot : add (add (mul lam lam) (mul t lam)) one = zero) :
    qpow (qgen t) (2 ^ (exp (F := F)) - 1) = qone t := by
  have hlam_ne : lam ≠ zero := by
    intro h0; subst h0
    simp [mul_zero, zero_add] at hroot
    exact zero_ne_one hroot.symm
  let lam2 := add lam t
  have hlam2_ne : lam2 ≠ zero := by
    intro h0
    have hlt : lam = t := (add_eq_zero_iff lam t).mp h0
    rw [hlt, add_self, zero_add] at hroot
    exact zero_ne_one hroot.symm
  have hlam_ne_lam2 : lam ≠ lam2 := by
    intro h
    have : add lam lam = add lam (add lam t) := congrArg (add lam) h
    rw [add_self, ← add_assoc, add_self, zero_add] at this
    exact ht this.symm
  have hroot2 : add (add (mul lam2 lam2) (mul t lam2)) one = zero := by
    simp only [lam2]
    rw [add_sq, left_distrib, add_assoc (mul lam lam), ← add_assoc (mul t t), add_comm (mul t t),
        add_assoc (mul t lam), add_self, add_zero]
    exact hroot
  -- Evaluation homomorphisms φ_r(u, v) = u*r + v for r ∈ {lam, lam2}
  have heval_mul : ∀ (r : F), add (add (mul r r) (mul t r)) one = zero →
      ∀ x y : QuadAlg F t,
        add (mul (qmul x y).u r) (qmul x y).v =
        mul (add (mul x.u r) x.v) (add (mul y.u r) y.v) := by
    intro r hr x y
    have hrr : mul r r = add (mul t r) one := by
      have hr' : add (mul r r) (add (mul t r) one) = zero := by rw [← add_assoc]; exact hr
      exact (add_eq_zero_iff _ _).mp hr'
    simp only [qmul, left_distrib, right_distrib]
    have hprod : mul (mul x.u r) (mul y.u r) = add (mul (mul y.u x.u) (mul t r)) (mul x.u y.u) := by
      calc mul (mul x.u r) (mul y.u r)
          = mul (mul x.u y.u) (mul r r) := by
            rw [mul_assoc, ← mul_assoc r y.u, mul_comm r y.u, mul_assoc y.u, ← mul_assoc]
        _ = mul (mul x.u y.u) (add (mul t r) one) := by rw [hrr]
        _ = add (mul (mul y.u x.u) (mul t r)) (mul x.u y.u) := by
            rw [left_distrib, mul_one, mul_comm x.u y.u]
    rw [hprod]
    -- Both sides expand to the same 5 terms!
    have e1 : mul (mul x.u y.v) r = mul (mul x.u r) y.v := by rw [mul_assoc, mul_comm y.v r, ← mul_assoc]
    have e2 : mul (mul x.v y.u) r = mul x.v (mul y.u r) := mul_assoc _ _ _
    have e3 : mul (mul t (mul x.u y.u)) r = mul (mul y.u x.u) (mul t r) := by
      rw [mul_comm x.u y.u, mul_comm t (mul y.u x.u), mul_assoc]
    rw [e1, e2, e3]
    have hA : ∀ a b c d : F, add (add a b) (add c d) = add (add a c) (add b d) := by
      intro a b c d; rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]
    generalize mul (mul x.u r) y.v = s1
    generalize mul x.v (mul y.u r) = s2
    generalize mul (mul y.u x.u) (mul t r) = s3
    generalize mul x.v y.v = s4
    generalize mul x.u y.u = s5
    calc add (add (add s1 s2) s3) (add s4 s5)
        = add (add (add s1 s2) s3) (add s5 s4) := by rw [add_comm s4 s5]
      _ = add (add (add s1 s2) (add s3 s5)) s4 := by rw [← add_assoc (add (add s1 s2) s3), add_assoc (add s1 s2) s3 s5]
      _ = add (add (add s3 s5) (add s2 s1)) s4 := by rw [add_comm (add s1 s2) (add s3 s5), add_comm s1 s2]
      _ = add (add (add s3 s5) s2) (add s1 s4) := by rw [← add_assoc (add s3 s5) s2 s1, add_assoc]
  have heval_pow : ∀ (r : F), add (add (mul r r) (mul t r)) one = zero →
      ∀ n : Nat, add (mul (qpow (qgen t) n).u r) (qpow (qgen t) n).v = fpow r n := by
    intro r hr n
    induction n with
    | zero => simp [qpow, qone, fpow, zero_mul, zero_add]
    | succ n ih =>
      rw [qpow, heval_mul r hr, ih]
      simp only [qgen, one_mul, add_zero, fpow]; rw [mul_comm]
  have h1 := heval_pow lam hroot (2 ^ (exp (F := F)) - 1)
  have h2 := heval_pow lam2 hroot2 (2 ^ (exp (F := F)) - 1)
  rw [fpow_sub_one_eq_one hlam_ne] at h1
  rw [fpow_sub_one_eq_one hlam2_ne] at h2
  -- From u*lam + v = 1 and u*lam2 + v = 1, adding gives u*(lam + lam2) = 0 => u = 0 => v = 1!
  let u := (qpow (qgen t) (2 ^ (exp (F := F)) - 1)).u
  let v := (qpow (qgen t) (2 ^ (exp (F := F)) - 1)).v
  have hu_eq : mul u (add lam lam2) = zero := by
    rw [left_distrib]
    have hsum : add (add (mul u lam) v) (add (mul u lam2) v) = zero := by rw [h1, h2, add_self]
    have hA : ∀ a b c d : F, add (add a b) (add c d) = add (add a c) (add b d) := by
      intro a b c d; rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]
    rw [hA, add_self, add_zero] at hsum
    exact hsum
  have hdiff_ne : add lam lam2 ≠ zero := fun h => hlam_ne_lam2 ((add_eq_zero_iff lam lam2).mp h)
  have hu0 : u = zero := ((mul_eq_zero_iff u (add lam lam2)).mp hu_eq).resolve_right hdiff_ne
  have hv1 : v = one := by change add (mul u lam) v = one at h1; rw [hu0, zero_mul, zero_add] at h1; exact h1
  exact ext hu0 hv1

def evalPoly {t : F} (cs : List (QuadAlg F t)) (z : QuadAlg F t) : QuadAlg F t :=
  match cs with
  | [] => qzero t
  | c :: rest => qadd c (qmul z (evalPoly rest z))

def quotPoly {t : F} (cs : List (QuadAlg F t)) (a : QuadAlg F t) : List (QuadAlg F t) :=
  match cs with
  | [] => []
  | _ :: [] => []
  | _ :: c1 :: rest => evalPoly (c1 :: rest) a :: quotPoly (c1 :: rest) a

/-- Irreducible case: if X^2 + t*X + 1 has NO root in F, then QuadAlg F t is a field of size q^2,
    so Frobenius α^q = α + t = α^{-1} and α^(q+1) = 1! -/
theorem qpow_add_one_eq_one_of_irred {t : F}
    (hirred : ∀ lam : F, add (add (mul lam lam) (mul t lam)) one ≠ zero) :
    qpow (qgen t) (2 ^ (exp (F := F)) + 1) = qone t := by
  let q := 2 ^ (exp (F := F))
  have hq4 : 4 ≤ q := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (exp (F := F)) := Nat.pow_le_pow_right (by decide) (exp_ge_two (F := F))
  -- 1. QuadAlg F t is a field: every nonzero (u, v) has norm N = v^2 + t*u*v + u^2 ≠ 0 and inverse!
  have hnorm_ne : ∀ x : QuadAlg F t, x ≠ qzero t →
      add (add (mul x.v x.v) (mul t (mul x.u x.v))) (mul x.u x.u) ≠ zero := by
    intro x hx h0
    by_cases hu : x.u = zero
    · rw [hu, zero_mul, mul_zero, add_zero, zero_mul, add_zero] at h0
      have hv0 : x.v = zero := by
        rcases (mul_eq_zero_iff x.v x.v).mp h0 with h | h <;> exact h
      exact hx (ext hu hv0)
    · -- Divide by u^2: let lam = v * u^{-1}, then lam^2 + t*lam + 1 = 0!
      let lam := mul x.v (inv x.u)
      have hlam_eq : add (add (mul lam lam) (mul t lam)) one = zero := by
        have h1 : mul (mul (inv x.u) (inv x.u))
            (add (add (mul x.v x.v) (mul t (mul x.u x.v))) (mul x.u x.u)) = zero := by
          rw [h0, mul_zero]
        rw [left_distrib, left_distrib] at h1
        have t1 : mul (mul (inv x.u) (inv x.u)) (mul x.v x.v) = mul lam lam := by
          simp only [lam]
          rw [mul_assoc, ← mul_assoc (inv x.u) x.v, mul_comm (inv x.u) x.v, mul_assoc x.v,
              ← mul_assoc (inv x.u) x.v, mul_comm (inv x.u) x.v, mul_assoc]
        have t2 : mul (mul (inv x.u) (inv x.u)) (mul t (mul x.u x.v)) = mul t lam := by
          simp only [lam]
          rw [mul_comm t (mul x.u x.v), ← mul_assoc, mul_assoc (inv x.u) (inv x.u) (mul x.u x.v),
              ← mul_assoc (inv x.u) x.u x.v, inv_mul_cancel hu, one_mul,
              mul_comm (inv x.u) x.v, mul_comm (mul x.v (inv x.u)) t]
        have t3 : mul (mul (inv x.u) (inv x.u)) (mul x.u x.u) = one := by
          rw [mul_assoc, ← mul_assoc (inv x.u) x.u x.u, inv_mul_cancel hu, one_mul, inv_mul_cancel hu]
        rw [t1, t2, t3] at h1
        exact h1
      exact hirred lam hlam_eq
  let qinv : QuadAlg F t → QuadAlg F t := fun x =>
    let N := add (add (mul x.v x.v) (mul t (mul x.u x.v))) (mul x.u x.u)
    ⟨mul x.u (inv N), mul (add x.v (mul t x.u)) (inv N)⟩
  have hqmul_inv : ∀ x : QuadAlg F t, x ≠ qzero t → qmul x (qinv x) = qone t := by
    intro x hx
    let N := add (add (mul x.v x.v) (mul t (mul x.u x.v))) (mul x.u x.u)
    have hN : N ≠ zero := hnorm_ne x hx
    apply ext
    · simp only [qmul, qinv, qone]
      rw [← mul_assoc x.u, ← mul_assoc x.v, ← mul_assoc x.u x.u, ← mul_assoc t (mul x.u x.u),
          ← right_distrib, ← right_distrib]
      have hnum : add (add (mul x.u (add x.v (mul t x.u))) (mul x.v x.u)) (mul t (mul x.u x.u)) = zero := by
        rw [left_distrib, mul_comm x.v x.u, add_assoc (mul x.u x.v), add_comm (mul x.u (mul t x.u)),
            ← add_assoc (mul x.u x.v), add_self, zero_add, ← mul_assoc x.u t x.u,
            mul_comm x.u t, mul_assoc t x.u x.u, add_self]
      rw [hnum, zero_mul]
    · simp only [qmul, qinv, qone]
      rw [← mul_assoc x.v, ← mul_assoc x.u, ← right_distrib]
      have hnum : add (mul x.v (add x.v (mul t x.u))) (mul x.u x.u) = N := by
        rw [left_distrib, mul_comm x.v (mul t x.u), mul_assoc t x.u x.v]
      rw [hnum, mul_inv_cancel N hN]
  have hqmul_eq_zero : ∀ x y : QuadAlg F t, qmul x y = qzero t → x = qzero t ∨ y = qzero t := by
    intro x y hxy
    by_cases hx : x = qzero t
    · exact Or.inl hx
    · right
      have := congrArg (qmul (qinv x)) hxy
      rw [← qmul_assoc, qmul_comm (qinv x) x, hqmul_inv x hx, qone_mul] at this
      have h0 : qmul (qinv x) (qzero t) = qzero t := by
        apply ext <;> simp [qmul, qzero, mul_zero, add_zero]
      rw [h0] at this; exact this
  -- 2. Prove α^q satisfies (α^q)^2 + t*(α^q) + 1 = 0!
  let α : QuadAlg F t := qgen t
  let β : QuadAlg F t := qpow α q
  have hα_eq : qadd (qadd (qmul α α) (qmul (qscalar t t) α)) (qone t) = qzero t := by
    change qadd (qadd (qmul (qgen t) (qgen t)) (qmul (qscalar t t) (qgen t))) (qone t) = qzero t
    apply ext <;> simp [qadd, qmul, qgen, qscalar, qone, qzero, mul_zero, mul_one, zero_add, add_zero, add_self]

  have hβ_eq : qadd (qadd (qmul β β) (qmul (qscalar t t) β)) (qone t) = qzero t := by
    have hpow0 : qpow (qzero t) q = qzero t := by
      have hpos : 0 < q := pow_two_pos (exp (F := F))
      cases hq : q with
      | zero => omega
      | succ k =>
        rw [qpow]
        apply ext <;> simp [qmul, qzero, mul_zero, add_zero]
    have h1 := congrArg (fun z => qpow z q) hα_eq
    rw [hpow0, qpow_two_pow_add, qpow_two_pow_add, qpow_mul_distrib, qpow_mul_distrib,
        qpow_qscalar, fpow_card_eq_self] at h1
    have hone_pow : qpow (qone t) q = qone t := by
      have : qone t = qscalar t one := rfl
      rw [this, qpow_qscalar]
      have h1pow : ∀ n : Nat, fpow (one : F) n = one := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [fpow, one_mul, ih]
      rw [h1pow]
    rw [hone_pow] at h1
    exact h1
  -- 3. Factor (β + α)(β + α + t) = β^2 + t*β + 1 = 0!
  -- Wait: (β + α) * (β + (α + t)) = β^2 + β*(α + t) + α*β + α*(α + t) = β^2 + t*β + (α^2 + t*α) = β^2 + t*β + 1 = 0!
  have hfactor : qmul (qadd β α) (qadd β (qadd α (qscalar t t))) = qzero t := by
    have hright : ∀ a b c : QuadAlg F t, qmul (qadd a b) c = qadd (qmul a c) (qmul b c) := by
      intro a b c; rw [qmul_comm, qleft_distrib, qmul_comm c a, qmul_comm c b]
    rw [qleft_distrib, qleft_distrib, hright, hright, hright]
    have hαt : qadd (qmul α α) (qmul α (qscalar t t)) = qone t := by
      change qadd (qmul (qgen t) (qgen t)) (qmul (qgen t) (qscalar t t)) = qone t
      apply ext <;> simp [qadd, qmul, qgen, qscalar, qone, mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero, add_self]
    rw [qmul_comm β (qscalar t t), qmul_comm α β]
    -- Expand and cancel qmul β α + qmul β α = 0!
    have hA : ∀ a b c d : QuadAlg F t, qadd (qadd a b) (qadd c d) = qadd (qadd a c) (qadd b d) := by
      intro a b c d; rw [qadd_assoc, ← qadd_assoc b, qadd_comm b c, qadd_assoc c, ← qadd_assoc]
    calc qadd (qadd (qmul β β) (qmul β α))
              (qadd (qadd (qmul β α) (qmul α α)) (qadd (qmul (qscalar t t) β) (qmul α (qscalar t t))))
        = qadd (qadd (qmul β β) (qmul β α))
              (qadd (qadd (qmul β α) (qmul (qscalar t t) β)) (qadd (qmul α α) (qmul α (qscalar t t)))) := by
          rw [hA (qmul β α) (qmul α α) (qmul (qscalar t t) β) (qmul α (qscalar t t))]
      _ = qadd (qadd (qmul β β) (qmul β α))
              (qadd (qadd (qmul β α) (qmul (qscalar t t) β)) (qone t)) := by rw [hαt]
      _ = qadd (qadd (qadd (qmul β β) (qmul β α)) (qadd (qmul β α) (qmul (qscalar t t) β))) (qone t) :=
          (qadd_assoc _ _ _).symm
      _ = qadd (qadd (qadd (qmul β β) (qmul (qscalar t t) β)) (qadd (qmul β α) (qmul β α))) (qone t) := by
          rw [qadd_comm (qmul β α) (qmul (qscalar t t) β), hA]
      _ = qadd (qadd (qmul β β) (qmul (qscalar t t) β)) (qone t) := by
          rw [qadd_self, qadd_comm _ (qzero t), qzero_add]
      _ = qzero t := hβ_eq
  -- 4. Show β ≠ α! (If β = α, then EVERY x ∈ QuadAlg F t satisfies x^q + x = 0, contradicting Ruffini root bound!)
  have hβ_ne_α : β ≠ α := by
    intro hβα
    -- Every x = (u, v) = u*α + v satisfies x^q = x!
    have hall_fix : ∀ x : QuadAlg F t, qpow x q = x := by
      intro x
      have hx_eq : x = qadd (qmul (qscalar t x.u) α) (qscalar t x.v) := by
        apply ext <;> simp [α, qadd, qmul, qscalar, qgen, mul_zero, mul_one, zero_add, add_zero]
      have h1 := congrArg (fun z => qpow z q) hx_eq
      rw [qpow_two_pow_add, qpow_mul_distrib, qpow_qscalar, qpow_qscalar,
          fpow_card_eq_self, fpow_card_eq_self] at h1
      change qpow x q = qadd (qmul (qscalar t x.u) β) (qscalar t x.v) at h1
      rw [hβα, ← hx_eq] at h1
      exact h1
    -- Polynomial root bound over the field K = QuadAlg F t (characteristic 2):
    -- Wait: verify Ruffini identity directly: evalPoly cs z = evalPoly cs a + (z + a) * evalPoly (quotPoly cs a) z!
    have hruffini : ∀ (cs : List (QuadAlg F t)) (a z : QuadAlg F t),
        evalPoly cs z = qadd (evalPoly cs a) (qmul (qadd z a) (evalPoly (quotPoly cs a) z)) := by
      intro cs a z
      induction cs with
      | nil =>
        simp only [evalPoly, quotPoly]
        have h0 : qmul (qadd z a) (qzero t) = qzero t := by
          apply ext <;> simp [qmul, qzero, mul_zero, add_zero]
        rw [h0, qzero_add]
      | cons c0 rest ih =>
        cases rest with
        | nil =>
          simp only [evalPoly, quotPoly]
          have h0 : ∀ w : QuadAlg F t, qmul w (qzero t) = qzero t := fun w => by
            apply ext <;> simp [qmul, qzero, mul_zero, add_zero]
          rw [h0, h0, h0, qadd_comm c0 (qzero t), qzero_add, qadd_comm c0 (qzero t), qzero_add]
        | cons c1 rest' =>
          let R := evalPoly (c1 :: rest') a
          let Q := evalPoly (quotPoly (c1 :: rest') a) z
          have hlhs : evalPoly (c0 :: c1 :: rest') z = qadd c0 (qmul z (qadd R (qmul (qadd z a) Q))) := by
            rw [evalPoly, ih]
          have hrhs : qadd (evalPoly (c0 :: c1 :: rest') a) (qmul (qadd z a) (evalPoly (quotPoly (c0 :: c1 :: rest') a) z)) =
                      qadd (qadd c0 (qmul a R)) (qmul (qadd z a) (qadd R (qmul z Q))) := rfl
          rw [hlhs, hrhs]
          have hright : ∀ u v w : QuadAlg F t, qmul (qadd u v) w = qadd (qmul u w) (qmul v w) := by
            intro u v w; rw [qmul_comm, qleft_distrib, qmul_comm w u, qmul_comm w v]
          rw [qleft_distrib z R, qleft_distrib (qadd z a) R, hright z a R,
              ← qmul_assoc z (qadd z a) Q, qmul_comm z (qadd z a), qmul_assoc (qadd z a) z Q]
          -- Cancel a * R + a * R = 0!
          have hA : ∀ u v w y : QuadAlg F t, qadd (qadd u v) (qadd w y) = qadd (qadd u w) (qadd v y) := by
            intro u v w y; rw [qadd_assoc, ← qadd_assoc v, qadd_comm v w, qadd_assoc w, ← qadd_assoc]
          calc qadd c0 (qadd (qmul z R) (qmul (qadd z a) (qmul z Q)))
              = qadd (qadd c0 (qzero t)) (qadd (qmul z R) (qmul (qadd z a) (qmul z Q))) := by
                rw [qadd_comm c0 (qzero t), qzero_add]
            _ = qadd (qadd c0 (qadd (qmul a R) (qmul a R))) (qadd (qmul z R) (qmul (qadd z a) (qmul z Q))) := by
                rw [qadd_self]
            _ = qadd (qadd (qadd c0 (qmul a R)) (qmul a R)) (qadd (qmul z R) (qmul (qadd z a) (qmul z Q))) := by
                rw [← qadd_assoc c0 (qmul a R) (qmul a R)]
            _ = qadd (qadd c0 (qmul a R)) (qadd (qmul a R) (qadd (qmul z R) (qmul (qadd z a) (qmul z Q)))) := by
                rw [qadd_assoc]
            _ = qadd (qadd c0 (qmul a R)) (qadd (qadd (qmul z R) (qmul a R)) (qmul (qadd z a) (qmul z Q))) := by
                rw [← qadd_assoc (qmul a R), qadd_comm (qmul a R) (qmul z R)]
    have hquot_len : ∀ (cs : List (QuadAlg F t)) (a : QuadAlg F t),
        (quotPoly cs a).length = cs.length - 1 := by
      intro cs a
      induction cs with
      | nil => rfl
      | cons c0 rest ih =>
        cases rest with
        | nil => rfl
        | cons c1 rest' =>
          simp only [quotPoly, List.length_cons]
          rw [ih]; simp
    have hquot_last : ∀ (cs : List (QuadAlg F t)) (a : QuadAlg F t),
        2 ≤ cs.length → (quotPoly cs a).getLast? = cs.getLast? := by
      intro cs a hlen
      induction cs with
      | nil => simp at hlen
      | cons c0 rest ih =>
        cases rest with
        | nil => simp at hlen
        | cons c1 rest' =>
          cases rest' with
          | nil =>
            simp [quotPoly, evalPoly, qadd, qmul, qzero, mul_zero, add_zero]
          | cons c2 rest'' =>
            have hge2 : 2 ≤ (c1 :: c2 :: rest'').length := by simp
            have hih := ih hge2
            have hne : quotPoly (c1 :: c2 :: rest'') a ≠ [] := by
              intro hnil
              have := hquot_len (c1 :: c2 :: rest'') a
              rw [hnil] at this; simp at this
            rw [quotPoly, List.getLast?_cons_of_ne_nil hne, List.getLast?_cons_of_ne_nil (by simp)]
            exact hih
    -- Root count theorem: if cs.getLast? = some c with c ≠ 0, then any Nodup list L of roots has L.length < cs.length!
    have hroots_bound : ∀ (n : Nat) (cs : List (QuadAlg F t)) (L : List (QuadAlg F t)),
        cs.length = n → (∃ c, cs.getLast? = some c ∧ c ≠ qzero t) →
        L.Nodup → (∀ z ∈ L, evalPoly cs z = qzero t) → L.length < n := by
      intro n
      induction n with
      | zero =>
        intro cs _ hlen ⟨c, hlast, _⟩ _ _
        have : cs = [] := List.length_eq_zero_iff.mp hlen
        subst this; simp at hlast
      | succ n ih =>
        intro cs L hlen ⟨cLast, hlast, hcne⟩ hLnd hLroots
        cases L with
        | nil => simp
        | cons a rest =>
          rcases List.nodup_cons.mp hLnd with ⟨ha_not, hrest_nd⟩
          have ha_root : evalPoly cs a = qzero t := hLroots a (by simp)
          cases n with
          | zero =>
            -- cs has length 1, so cs = [c], evalPoly [c] a = c ≠ 0, contradiction!
            cases cs with
            | nil => simp at hlen
            | cons c0 t0 =>
              cases t0 with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast
                simp only [evalPoly] at ha_root
                have h0 : qmul a (qzero t) = qzero t := by apply ext <;> simp [qmul, qzero, mul_zero, add_zero]
                rw [h0, qadd_comm c0 (qzero t), qzero_add] at ha_root
                exact absurd ha_root hcne
              | cons _ _ => simp at hlen
          | succ m =>
            have hge2 : 2 ≤ cs.length := by omega
            have hq_len : (quotPoly cs a).length = m + 1 := by rw [hquot_len, hlen]; omega
            have hq_last : (quotPoly cs a).getLast? = some cLast := by rw [hquot_last cs a hge2, hlast]
            have hrest_roots : ∀ z ∈ rest, evalPoly (quotPoly cs a) z = qzero t := by
              intro z hz
              have hz_root := hLroots z (by simp [hz])
              rw [hruffini cs a z, ha_root, qzero_add] at hz_root
              rcases hqmul_eq_zero _ _ hz_root with hza | hqz
              · exfalso
                have hza_eq : z = a := by
                  have h1 := congrArg (qadd z) hza
                  rw [← qadd_assoc, qadd_self, qzero_add, qadd_comm z (qzero t), qzero_add] at h1
                  exact h1.symm
                exact ha_not (hza_eq ▸ hz)
              · exact hqz
            have hlt := ih (quotPoly cs a) rest hq_len ⟨cLast, hq_last, hcne⟩ hrest_nd hrest_roots
            simp only [List.length_cons]; omega
    -- Now construct P(X) = X^q + X of length q + 1 (last coeff = 1 ≠ 0), and all q^2 elements of QuadAlg F t are roots!
    -- P(X) = [0, 1, 0, ..., 0, 1] with q - 1 zeros between the two 1s (since q >= 4):
    let P : List (QuadAlg F t) := qzero t :: qone t :: (List.replicate (q - 2) (qzero t) ++ [qone t])
    have hP_len : P.length = q + 1 := by simp [P]; omega
    have hP_last : P.getLast? = some (qone t) := by
      have hlast_app : ∀ (l : List (QuadAlg F t)) (x : QuadAlg F t), (l ++ [x]).getLast? = some x := by
        intro l x
        induction l with
        | nil => rfl
        | cons a rest ih => simp [List.getLast?_cons_of_ne_nil, ih]
      simp only [P]
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_cons_of_ne_nil (by simp), hlast_app]
    have h1_ne_0 : qone t ≠ qzero t := by
      intro h; exact zero_ne_one (congrArg QuadAlg.v h).symm
    have heval_rep : ∀ (k : Nat) (z : QuadAlg F t),
        evalPoly (List.replicate k (qzero t) ++ [qone t]) z = qpow z k := by
      intro k z
      induction k with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, evalPoly, qpow]
        have h0 : qmul z (qzero t) = qzero t := by apply ext <;> simp [qmul, qzero, mul_zero, add_zero]
        rw [h0, qadd_comm _ (qzero t), qzero_add]
      | succ k ih =>
        simp only [List.replicate_succ, List.cons_append, evalPoly, ih, qzero_add, qpow, qmul_comm]
    have hP_eval : ∀ z : QuadAlg F t, evalPoly P z = qadd z (qpow z q) := by
      intro z
      simp only [P, evalPoly, qzero_add, heval_rep]
      rw [qleft_distrib, qmul_one]
      have hmul_pow : qmul z (qmul z (qpow z (q - 2))) = qpow z q := by
        have hq2 : (q - 2) + 2 = q := by omega
        calc qmul z (qmul z (qpow z (q - 2)))
            = qmul (qmul (qpow z (q - 2)) z) z := by rw [qmul_comm z (qpow z (q - 2)), qmul_comm z]
          _ = qpow z ((q - 2) + 2) := rfl
          _ = qpow z q := by rw [hq2]
      rw [hmul_pow]
    -- List all q^2 elements of QuadAlg F t!
    let allQ : List (QuadAlg F t) :=
      (elems (F := F)).flatMap (fun u => (elems (F := F)).map (fun v => ⟨u, v⟩))
    have hallQ_nd : allQ.Nodup := by
      have hflat : ∀ {α β : Type} (l : List α) (g : α → List β),
          l.Nodup → (∀ x ∈ l, (g x).Nodup) →
          (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ g x → z ∉ g y) →
          (l.flatMap g).Nodup := by
        intro α β l g hl hgn hdisj
        induction l with
        | nil => simp
        | cons x rest ih =>
          rcases List.nodup_cons.mp hl with ⟨hxt, htn⟩
          simp only [List.flatMap_cons]
          apply List.nodup_append.mpr
          refine ⟨hgn x (by simp), ih htn (fun y hy => hgn y (by simp [hy]))
            (fun a ha b hb hab => hdisj a (by simp [ha]) b (by simp [hb]) hab), ?_⟩
          intro z hz w hw hzw; subst hzw
          rw [List.mem_flatMap] at hw
          rcases hw with ⟨y, hyt, hzy⟩
          exact hdisj x (by simp) y (by simp [hyt]) (fun h => hxt (h ▸ hyt)) z hz hzy
      apply hflat elems _ elems_nodup
      · intro u _; apply nodup_map_of_inj _ elems_nodup
        intro v₁ _ v₂ _ heq; exact congrArg QuadAlg.v heq
      · intro u₁ _ u₂ _ hne z hz1 hz2
        rw [List.mem_map] at hz1 hz2
        rcases hz1 with ⟨v₁, _, rfl⟩
        rcases hz2 with ⟨v₂, _, heq⟩
        exact hne (congrArg QuadAlg.u heq).symm
    have hallQ_len : allQ.length = q * q := by
      have hlen_fm : ∀ (l : List F), (l.flatMap (fun u => (elems (F := F)).map (fun v => (⟨u, v⟩ : QuadAlg F t)))).length = l.length * q := by
        intro l
        induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih, card_eq, q]
          rw [Nat.succ_mul, Nat.add_comm]
      rw [hlen_fm elems, card_eq]
    have hlt := hroots_bound (q + 1) P allQ hP_len ⟨qone t, hP_last, h1_ne_0⟩ hallQ_nd (fun z _ => by
      rw [hP_eval, hall_fix z, qadd_self])
    rw [hallQ_len] at hlt
    have hq2_ge : q + 1 ≤ q * q := by
      have : 4 * q ≤ q * q := Nat.mul_le_mul_right q hq4
      omega
    omega
  -- 5. Since (β + α)(β + α + t) = 0 and β ≠ α, we must have β = α + t!
  have hβ_eq_inv : β = qadd α (qscalar t t) := by
    rcases hqmul_eq_zero _ _ hfactor with h1 | h2
    · exfalso
      have hEq : β = α := by
        have := congrArg (qadd β) h1
        rw [← qadd_assoc, qadd_self, qzero_add, qadd_comm β (qzero t), qzero_add] at this
        exact this.symm
      exact hβ_ne_α hEq
    · have := congrArg (qadd β) h2
      rw [← qadd_assoc, qadd_self, qzero_add, qadd_comm β (qzero t), qzero_add] at this
      exact this.symm
  -- 6. Therefore α^(q+1) = α^q * α = (α + t) * α = α^2 + t*α = 1!
  rw [qpow]
  change qmul β α = qone t
  rw [hβ_eq_inv]
  change qmul (qadd (qgen t) (qscalar t t)) (qgen t) = qone t
  apply ext <;> simp [qmul, qadd, qgen, qscalar, qone, mul_zero, mul_one, zero_add, add_zero, add_self]

end QuadAlg

/-- Exact count of involutions in SL2 F: there are exactly q^2 - 1 matrices of order 2. -/
theorem count_ord_2_eq :
    ((FinGroup.elems (G := SL2 F)).filter (fun M => decide (FinGroup.ord M = 2))).length =
      2 ^ (exp (F := F)) * 2 ^ (exp (F := F)) - 1 := by
  let q := 2 ^ (exp (F := F))
  have hq4 : 4 ≤ q := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (exp (F := F)) := Nat.pow_le_pow_right (by decide) (exp_ge_two (F := F))
  -- Characterization: for M ∈ SL2 F, ord M = 2 ↔ M ≠ I ∧ trace M = 0!
  have hord2_iff : ∀ M : SL2 F, FinGroup.ord M = 2 ↔ M ≠ FinGroup.one ∧ trace M = zero := by
    intro M
    constructor
    · intro ho2
      have hne : M ≠ FinGroup.one := by
        intro h1; rw [(FinGroup.ord_eq_one_iff M).mpr h1] at ho2; omega
      refine ⟨hne, ?_⟩
      have hsq : FinGroup.pow M 2 = FinGroup.one := by
        rw [← ho2]; exact FinGroup.pow_ord_eq_one M
      have hev := QuadAlg.evalMat_qpow_eq_pow M 2
      rw [hsq] at hev
      -- qpow (qgen t) 2 = (t, 1)
      have hq2 : QuadAlg.qpow (QuadAlg.qgen (trace M)) 2 = ⟨trace M, one⟩ := by
        apply QuadAlg.ext <;> simp [QuadAlg.qpow, QuadAlg.qmul, QuadAlg.qgen, QuadAlg.qone,
          mul_zero, mul_one, zero_add, add_zero]
      rw [hq2] at hev
      simp only [QuadAlg.evalMat] at hev
      change (add (mul (trace M) M.a) one, mul (trace M) M.b, mul (trace M) M.c, add (mul (trace M) M.d) one) =
             (one, zero, zero, one) at hev
      have ha : mul (trace M) M.a = zero := by
        have := congrArg Prod.fst hev
        have := congrArg (fun x => add x one) this
        rw [add_assoc, add_self, add_zero] at this; exact this
      have hb : mul (trace M) M.b = zero := congrArg (fun p => p.2.1) hev
      by_cases hta : M.a = zero
      · by_cases htb : M.b = zero
        · exfalso
          have hd := M.det_eq; rw [hta, htb, zero_mul, zero_mul, add_zero] at hd; exact zero_ne_one hd
        · exact ((mul_eq_zero_iff (trace M) M.b).mp hb).resolve_right htb
      · exact ((mul_eq_zero_iff (trace M) M.a).mp ha).resolve_right hta
    · rintro ⟨hne, ht0⟩
      have hsq : FinGroup.pow M 2 = FinGroup.one := by
        apply QuadAlg.pow_eq_one_of_qpow_eq_one M 2
        apply QuadAlg.ext <;> simp [QuadAlg.qpow, QuadAlg.qmul, QuadAlg.qgen, QuadAlg.qone, ht0,
          mul_zero, mul_one, zero_add, add_zero]
      have hdvd : FinGroup.ord M ∣ 2 := (FinGroup.ord_dvd_iff M 2).mpr hsq
      rcases isPrime_two.2 _ hdvd with h1 | h2
      · exfalso; exact hne ((FinGroup.ord_eq_one_iff M).mp h1)
      · exact h2
  -- Build an explicit Nodup list of all q^2 - 1 involutions:
  -- For a = 1: (1, 0, c, 1) for c ≠ 0 (q - 1 elements) and (1, b, 0, 1) for b ≠ 0 (q - 1 elements)
  -- For a ≠ 1: (a, b, inv b * (a+1)^2, a) for b ≠ 0 ((q - 1) * (q - 1) elements)
  let nz : List F := (elems (F := F)).filter (fun x => decide (x ≠ zero))
  let ne1 : List F := (elems (F := F)).filter (fun x => decide (x ≠ one))
  have hnz_len : nz.length = q - 1 := by
    have hcompl := list_filter_compl_length (elems (F := F)) (fun x => decide (x = zero))
    have h1 : ((elems (F := F)).filter (fun x => decide (x = zero))).length = 1 := by
      have : ((elems (F := F)).filter (fun x => decide (x = zero))).length = ([zero] : List F).length := by
        apply list_length_eq_of_nodup_equiv (nodup_filter _ elems_nodup) (by simp)
        intro x; simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨elems_complete zero, rfl⟩
      simpa using this
    have hnf : (elems (F := F)).filter (fun x => !decide (x = zero)) = nz := by simp [nz]
    rw [h1, hnf, card_eq] at hcompl; omega
  have hne1_len : ne1.length = q - 1 := by
    have hcompl := list_filter_compl_length (elems (F := F)) (fun x => decide (x = one))
    have h1 : ((elems (F := F)).filter (fun x => decide (x = one))).length = 1 := by
      have : ((elems (F := F)).filter (fun x => decide (x = one))).length = ([one] : List F).length := by
        apply list_length_eq_of_nodup_equiv (nodup_filter _ elems_nodup) (by simp)
        intro x; simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨elems_complete one, rfl⟩
      simpa using this
    have hnf : (elems (F := F)).filter (fun x => !decide (x = one)) = ne1 := by simp [ne1]
    rw [h1, hnf, card_eq] at hcompl; omega
  let listC : List (SL2 F) := nz.map (fun c => ⟨one, zero, c, one, by rw [one_mul, zero_mul, add_zero]⟩)
  let listB : List (SL2 F) := nz.map (fun b => ⟨one, b, zero, one, by rw [one_mul, mul_zero, add_zero]⟩)
  let mkGen : F → F → SL2 F := fun a b =>
    if hb : b ≠ zero then
      ⟨a, b, mul (inv b) (add (mul a a) one), a, by
        rw [← mul_assoc, mul_inv_cancel b hb, one_mul, ← add_assoc, add_self, zero_add]⟩
    else slOne
  let listG : List (SL2 F) := ne1.flatMap (fun a => nz.map (fun b => mkGen a b))
  let allInv : List (SL2 F) := listC ++ listB ++ listG
  -- Show allInv is Nodup
  have hlistC_nd : listC.Nodup := by
    apply nodup_map_of_inj _ (nodup_filter _ elems_nodup)
    intro c1 _ c2 _ h; exact congrArg SL2.c h
  have hlistB_nd : listB.Nodup := by
    apply nodup_map_of_inj _ (nodup_filter _ elems_nodup)
    intro b1 _ b2 _ h; exact congrArg SL2.b h
  have hlistG_nd : listG.Nodup := by
    have hflat : ∀ {α β : Type} (l : List α) (g : α → List β),
        l.Nodup → (∀ x ∈ l, (g x).Nodup) →
        (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ g x → z ∉ g y) →
        (l.flatMap g).Nodup := by
      intro α β l g hl hgn hdisj
      induction l with
      | nil => simp
      | cons x rest ih =>
        rcases List.nodup_cons.mp hl with ⟨hxt, htn⟩
        simp only [List.flatMap_cons]
        apply List.nodup_append.mpr
        refine ⟨hgn x (by simp), ih htn (fun y hy => hgn y (by simp [hy]))
          (fun a ha b hb hab => hdisj a (by simp [ha]) b (by simp [hb]) hab), ?_⟩
        intro z hz w hw hzw; subst hzw
        rw [List.mem_flatMap] at hw
        rcases hw with ⟨y, hyt, hzy⟩
        exact hdisj x (by simp) y (by simp [hyt]) (fun h => hxt (h ▸ hyt)) z hz hzy
    apply hflat ne1 _ (nodup_filter _ elems_nodup)
    · intro a _
      apply nodup_map_of_inj _ (nodup_filter _ elems_nodup)
      intro b1 hb1 b2 hb2 heq
      have hb1ne : b1 ≠ zero := of_decide_eq_true (List.mem_filter.mp hb1).2
      have hb2ne : b2 ≠ zero := of_decide_eq_true (List.mem_filter.mp hb2).2
      have := congrArg SL2.b heq
      simpa [mkGen, hb1ne, hb2ne] using this
    · intro a1 _ a2 _ hane z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨b1, hb1, rfl⟩
      rcases hz2 with ⟨b2, hb2, heq⟩
      have hb1ne : b1 ≠ zero := of_decide_eq_true (List.mem_filter.mp hb1).2
      have hb2ne : b2 ≠ zero := of_decide_eq_true (List.mem_filter.mp hb2).2
      have := congrArg SL2.a heq
      unfold mkGen at this; rw [dif_pos hb1ne, dif_pos hb2ne] at this
      exact hane this.symm
  have hallInv_nd : allInv.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨hlistC_nd, hlistB_nd, ?_⟩, hlistG_nd, ?_⟩
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨c, _, rfl⟩
      rcases hy with ⟨b, hb, heq⟩
      have hbne : b ≠ zero := of_decide_eq_true (List.mem_filter.mp hb).2
      have hbeq : b = zero := congrArg SL2.b heq; exact hbne hbeq
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨a, ha, hya⟩
      have hane1 : a ≠ one := of_decide_eq_true (List.mem_filter.mp ha).2
      rw [List.mem_map] at hya
      rcases hya with ⟨b, hb, heq⟩
      have hbne : b ≠ zero := of_decide_eq_true (List.mem_filter.mp hb).2
      have hxa : x.a = a := by
        have := congrArg SL2.a heq
        simpa [mkGen, hbne] using this.symm
      rw [List.mem_append] at hx
      rcases hx with hxC | hxB
      · rw [List.mem_map] at hxC; rcases hxC with ⟨_, _, rfl⟩; exact hane1 hxa.symm
      · rw [List.mem_map] at hxB; rcases hxB with ⟨_, _, rfl⟩; exact hane1 hxa.symm
  -- Show membership in allInv ↔ ord M = 2!
  have heq_len : ((FinGroup.elems (G := SL2 F)).filter (fun M => decide (FinGroup.ord M = 2))).length = allInv.length := by
    apply list_length_eq_of_nodup_equiv (nodup_filter _ FinGroup.elems_nodup) hallInv_nd
    intro M
    rw [List.mem_filter, decide_eq_true_eq, hord2_iff]
    constructor
    · rintro ⟨_, hne, ht0⟩
      have hda : M.d = M.a := ((add_eq_zero_iff M.a M.d).mp ht0).symm
      by_cases ha1 : M.a = one
      · have hbc : mul M.b M.c = zero := by
          have hd := M.det_eq
          rw [hda, ha1, one_mul] at hd
          have := congrArg (add one) hd
          rw [← add_assoc, add_self, zero_add] at this; exact this
        rcases (mul_eq_zero_iff M.b M.c).mp hbc with hb0 | hc0
        · have hcne : M.c ≠ zero := by
            intro hc0; exact hne (SL2.ext ha1 hb0 hc0 (hda.trans ha1))
          apply List.mem_append_left
          apply List.mem_append_left
          rw [List.mem_map]
          exact ⟨M.c, List.mem_filter.mpr ⟨elems_complete M.c, decide_eq_true hcne⟩,
                 SL2.ext ha1.symm hb0.symm rfl (hda.trans ha1).symm⟩
        · have hbne : M.b ≠ zero := by
            intro hb0; exact hne (SL2.ext ha1 hb0 hc0 (hda.trans ha1))
          apply List.mem_append_left
          apply List.mem_append_right
          rw [List.mem_map]
          exact ⟨M.b, List.mem_filter.mpr ⟨elems_complete M.b, decide_eq_true hbne⟩,
                 SL2.ext ha1.symm rfl hc0.symm (hda.trans ha1).symm⟩
      · have hbne : M.b ≠ zero := by
          intro hb0
          have hd := M.det_eq
          rw [hda, hb0, zero_mul, add_zero] at hd
          have hsq0 : mul (add M.a one) (add M.a one) = zero := by
            rw [add_sq, one_mul, hd, add_self]
          have ha_eq : add M.a one = zero := by
            rcases (mul_eq_zero_iff _ _).mp hsq0 with h | h <;> exact h
          exact ha1 ((add_eq_zero_iff M.a one).mp ha_eq)
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨M.a, List.mem_filter.mpr ⟨elems_complete M.a, decide_eq_true ha1⟩, ?_⟩
        rw [List.mem_map]
        refine ⟨M.b, List.mem_filter.mpr ⟨elems_complete M.b, decide_eq_true hbne⟩, ?_⟩
        unfold mkGen; rw [dif_pos hbne]
        apply SL2.ext
        · rfl
        · rfl
        · have hbc : mul M.b M.c = add (mul M.a M.a) one := by
            have hd := M.det_eq
            rw [hda] at hd
            have := congrArg (add (mul M.a M.a)) hd
            rw [← add_assoc, add_self, zero_add] at this
            exact this
          have := congrArg (mul (inv M.b)) hbc
          rw [← mul_assoc, inv_mul_cancel hbne, one_mul] at this
          exact this.symm
        · exact hda.symm
    · intro hmem
      refine ⟨FinGroup.elems_complete M, ?_⟩
      rw [List.mem_append, List.mem_append] at hmem
      rcases hmem with (hC | hB) | hG
      · rw [List.mem_map] at hC; rcases hC with ⟨c, hc, rfl⟩
        have hcne : c ≠ zero := of_decide_eq_true (List.mem_filter.mp hc).2
        exact ⟨fun h => hcne (congrArg SL2.c h), add_self one⟩
      · rw [List.mem_map] at hB; rcases hB with ⟨b, hb, rfl⟩
        have hbne : b ≠ zero := of_decide_eq_true (List.mem_filter.mp hb).2
        exact ⟨fun h => hbne (congrArg SL2.b h), add_self one⟩
      · rw [List.mem_flatMap] at hG; rcases hG with ⟨a, ha, hGb⟩
        rw [List.mem_map] at hGb; rcases hGb with ⟨b, hb, rfl⟩
        have hane1 : a ≠ one := of_decide_eq_true (List.mem_filter.mp ha).2
        have hbne : b ≠ zero := of_decide_eq_true (List.mem_filter.mp hb).2
        unfold mkGen; rw [dif_pos hbne]
        exact ⟨fun h => hane1 (congrArg SL2.a h), add_self a⟩
  -- Compute allInv.length = (q - 1) + (q - 1) + (q - 1) * (q - 1) = q * q - 1!
  rw [heq_len]
  have hlistG_len : listG.length = (q - 1) * (q - 1) := by
    have haux : ∀ l : List F, (l.flatMap (fun a => nz.map (fun b => mkGen a b))).length = l.length * (q - 1) := by
      intro l
      induction l with
      | nil => simp
      | cons x rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih, hnz_len]
        rw [Nat.succ_mul, Nat.add_comm]
    rw [haux ne1, hne1_len]
  have hall_len : allInv.length = (q - 1) + (q - 1) + (q - 1) * (q - 1) := by
    simp only [allInv, List.length_append, listC, listB, List.length_map, hnz_len, hlistG_len]
  rw [hall_len]
  have hid : (q - 1) + (q - 1) + (q - 1) * (q - 1) + 1 = q * q := by
    calc (q - 1) + (q - 1) + (q - 1) * (q - 1) + 1
        = (q - 1) * (q - 1) + (q - 1) * 1 + q := by rw [Nat.mul_one]; omega
      _ = (q - 1) * (q - 1 + 1) + q := by rw [← Nat.mul_add]
      _ = (q - 1) * q + 1 * q := by rw [Nat.sub_add_cancel (by omega), Nat.one_mul]
      _ = (q - 1 + 1) * q := (Nat.add_mul _ _ _).symm
      _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
  change (q - 1) + (q - 1) + (q - 1) * (q - 1) = q * q - 1; omega

/-- Every SL_2(F) over a finite field F of characteristic 2 and size q = 2^f (f >= 2)
    satisfies the exact PSL(2, 2^f) order partition! -/
theorem sl2_finfield2_order_partition (F : Type) [FinField2 F] :
    PSL2EvenOrderPartition (SL2 F) (FinField2.exp (F := F)) where
  hf := FinField2.exp_ge_two
  card_eq := sl2Elems_length
  ord_cases := by
    intro M hne
    by_cases ht0 : trace M = zero
    · left
      have hsq : FinGroup.pow M 2 = FinGroup.one := by
        apply QuadAlg.pow_eq_one_of_qpow_eq_one M 2
        apply QuadAlg.ext <;> simp [QuadAlg.qpow, QuadAlg.qmul, QuadAlg.qgen, QuadAlg.qone, ht0,
          mul_zero, mul_one, zero_add, add_zero]
      have hdvd : FinGroup.ord M ∣ 2 := (FinGroup.ord_dvd_iff M 2).mpr hsq
      rcases isPrime_two.2 _ hdvd with h1 | h2
      · exfalso; exact hne ((FinGroup.ord_eq_one_iff M).mp h1)
      · exact h2
    · right
      have ho_gt1 : 1 < FinGroup.ord M := by
        have hpos := FinGroup.ord_pos M
        have hne1 : FinGroup.ord M ≠ 1 := fun h => hne ((FinGroup.ord_eq_one_iff M).mp h)
        omega
      by_cases hroot : ∃ lam : F, add (add (mul lam lam) (mul (trace M) lam)) one = zero
      · left
        rcases hroot with ⟨lam, hlam⟩
        refine ⟨ho_gt1, (FinGroup.ord_dvd_iff M _).mpr ?_⟩
        exact QuadAlg.pow_eq_one_of_qpow_eq_one M _ (QuadAlg.qpow_sub_one_eq_one_of_root ht0 hlam)
      · right
        have hirred : ∀ lam : F, add (add (mul lam lam) (mul (trace M) lam)) one ≠ zero :=
          fun lam h => hroot ⟨lam, h⟩
        refine ⟨ho_gt1, (FinGroup.ord_dvd_iff M _).mpr ?_⟩
        exact QuadAlg.pow_eq_one_of_qpow_eq_one M _ (QuadAlg.qpow_add_one_eq_one_of_irred hirred)
  count_two := count_ord_2_eq

end SL2

/--
===============================================================================
MAIN THEOREM (Kourovka Notebook Problem 21.2 for the Infinite Family PSL(2, 2^f))
===============================================================================
For EVERY finite field F of characteristic 2 and cardinality q = 2^f (f >= 2),
and EVERY finite group G admitting a strong order-dividing bijection
f : G → SL_2(F) = PSL(2, 2^f) with |x| ∣ |f(x)| for all x ∈ G,
G is NECESSARILY SIMPLE.

Zero CFSG. Zero Sylow theory. Zero character theory. Zero Mathlib.
-/
theorem kourovka_21_2_psl2_even (F : Type) [FinField2 F] (G : Type) [FinGroup G]
    (hdom : StrongDom G (SL2 F)) : IsSimple G :=
  kourovka_21_2_of_psl2_even_partition
    (SL2.sl2_finfield2_order_partition F) hdom

/-!
===============================================================================
SECTION 7: CONCRETE NON-VACUITY INSTANTIATIONS: F_4 (PSL(2,4) ≅ A_5) AND F_8 (PSL(2,8))
===============================================================================
-/

/-- The finite field F_4 = F_2[x]/(x^2 + x + 1) represented on Fin 4. -/
abbrev F4 := Fin 4

def f4Add (a b : F4) : F4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

def f4Mul (a b : F4) : F4 :=
  match a.val, b.val with
  | 0, _ | _, 0 => ⟨0, by decide⟩
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => ⟨3, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | 3, 3 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

def f4Inv (a : F4) : F4 :=
  match a.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨2, by decide⟩
  | _ => ⟨0, by decide⟩

instance instFinField2F4 : FinField2 F4 where
  exp := 2
  exp_ge_two := by decide
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f4Add
  mul := f4Mul
  inv := f4Inv
  decEq := inferInstance
  elems := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  elems_nodup := by decide
  elems_complete := by decide
  card_eq := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := by decide

/-- Concrete Corollary 1: Kourovka Notebook Problem 21.2 holds for S = PSL(2, 4) ≅ A_5 (|S| = 60). -/
theorem kourovka_21_2_A5 (G : Type) [FinGroup G] (hdom : StrongDom G (SL2 F4)) : IsSimple G :=
  kourovka_21_2_psl2_even F4 G hdom

/-- The finite field F_8 = F_2[x]/(x^3 + x + 1) represented on Fin 8. -/
abbrev F8 := Fin 8

def f8Add (a b : F8) : F8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- Multiplication in F_2[x]/(x^3 + x + 1): bit 0 = 1, bit 1 = x, bit 2 = x^2. -/
def f8MulNat (a b : Nat) : Nat :=
  let p0 := if b &&& 1 != 0 then a else 0
  let a1 := let s := a <<< 1; if s >= 8 then s ^^^ 11 else s
  let p1 := if b &&& 2 != 0 then a1 else 0
  let a2 := let s := a1 <<< 1; if s >= 8 then s ^^^ 11 else s
  let p2 := if b &&& 4 != 0 then a2 else 0
  p0 ^^^ p1 ^^^ p2

def f8Mul (a b : F8) : F8 :=
  ⟨f8MulNat a.val b.val % 8, Nat.mod_lt _ (by decide)⟩

def f8Inv (a : F8) : F8 :=
  match a.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

instance instFinField2F8 : FinField2 F8 where
  exp := 3
  exp_ge_two := by decide
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f8Add
  mul := f8Mul
  inv := f8Inv
  decEq := inferInstance
  elems := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
            ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  elems_nodup := by decide
  elems_complete := by decide
  card_eq := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := by decide

/-- Concrete Corollary 2: Kourovka Notebook Problem 21.2 holds for S = PSL(2, 8) (|S| = 504). -/
theorem kourovka_21_2_PSL2_8 (G : Type) [FinGroup G] (hdom : StrongDom G (SL2 F8)) : IsSimple G :=
  kourovka_21_2_psl2_even F8 G hdom

end Kourovka21_2

-- ============================================================================
-- VERBATIM KERNEL AXIOM VERIFICATION
-- ============================================================================
#print axioms Kourovka21_2.kourovka_21_2_psl2_even
#print axioms Kourovka21_2.kourovka_21_2_of_psl2_even_partition
#print axioms Kourovka21_2.SL2.sl2_finfield2_order_partition
#print axioms Kourovka21_2.kourovka_21_2_prime_order
#print axioms Kourovka21_2.kourovka_21_2_A5
#print axioms Kourovka21_2.kourovka_21_2_PSL2_8
#print axioms Kourovka21_2.strongDom_card_eq
#print axioms Kourovka21_2.strongDom_map_one
#print axioms Kourovka21_2.strongDom_spectrum_subset
#print axioms Kourovka21_2.strongDom_prime_set_eq
#print axioms Kourovka21_2.strongDom_prime_graph_subgraph
#print axioms Kourovka21_2.strongDom_upper_set_bound
#print axioms Kourovka21_2.strongDom_torsion_ge
#print axioms Kourovka21_2.strongDom_psi_pow_le
