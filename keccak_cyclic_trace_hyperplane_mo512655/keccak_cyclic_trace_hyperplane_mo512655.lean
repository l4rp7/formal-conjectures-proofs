/-
  Keccak Cyclic Trace Hyperplane Theorem (MathOverflow #512655)
  =============================================================
  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
  Source: https://mathoverflow.net/questions/512655/does-the-support-of-a-cyclic-trace-of-2-times2-sign-matrices-always-span-a-hyp

  Pure Lean 4 (v4.33.1, zero external imports, standard axioms only).

  Main Theorem (`mathoverflow_512655`):
  For every odd integer n >= 1 and every nonzero b in Z_2^n (indices mod n),
  defining for each a in Z_2^n and k in Z/nZ:
    g_k = a_{k-1},  h_k = a_k + a_{k-2} + b_k  (mod 2),
    A_k(a)[s, t] = (-1)^(h_k * s + g_k * s * t)  for s, t in {0, 1},
    W_b(a) = Tr(A_0(a) * A_1(a) * ... * A_{n-1}(a)) in Z,
    Supp(b) = { a in Z_2^n : W_b(a) != 0 },
  we have:
    (1) Supp(b) is nonempty, and
    (2) Supp(b) is contained in no affine subspace of Z_2^n of codimension >= 2
        (i.e. there do not exist linearly independent c1, c2 in Z_2^n and
        e1, e2 in Z_2 such that c1 . a = e1 and c2 . a = e2 for all a in Supp(b)).
  Equivalently, the affine hull of Supp(b) has dimension >= n - 1.
-/

namespace KeccakCyclicTrace

/-! ### Section 1: Vectors over F_2, Cyclic Shifts, and XOR-Fold -/

abbrev Vec (n : Nat) := Fin n → Bool

def vzero {n : Nat} : Vec n := fun _ => false
def vone  {n : Nat} : Vec n := fun _ => true
def vadd  {n : Nat} (u v : Vec n) : Vec n := fun i => xor (u i) (v i)
def vunit {n : Nat} (j : Fin n) : Vec n := fun i => decide (i = j)

def vcons {n : Nat} (x : Bool) (v : Vec n) : Vec (n + 1) :=
  fun i => if h : i.val = 0 then x else v ⟨i.val - 1, by omega⟩

def vsnoc {n : Nat} (v : Vec n) (x : Bool) : Vec (n + 1) :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else x

theorem vcons_zero {n : Nat} (x : Bool) (v : Vec n) :
    vcons x v ⟨0, Nat.zero_lt_succ n⟩ = x := by simp [vcons]

theorem vcons_succ {n : Nat} (x : Bool) (v : Vec n) (i : Fin n) :
    vcons x v i.succ = v i := by simp [vcons]

theorem vcons_eta {n : Nat} (v : Vec (n + 1)) :
    v = vcons (v ⟨0, Nat.zero_lt_succ n⟩) (fun i => v i.succ) := by
  funext i
  by_cases h : i.val = 0
  · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h
    rw [hi, vcons_zero]
  · simp only [vcons, h, dite_false]
    congr 1; apply Fin.ext; simp; omega

theorem vsnoc_castSucc {n : Nat} (v : Vec n) (x : Bool) (i : Fin n) :
    vsnoc v x i.castSucc = v i := by simp [vsnoc, i.isLt]

theorem vsnoc_last {n : Nat} (v : Vec n) (x : Bool) :
    vsnoc v x ⟨n, Nat.lt_succ_self n⟩ = x := by simp [vsnoc]

theorem vadd_comm {n : Nat} (u v : Vec n) : vadd u v = vadd v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

theorem vadd_assoc {n : Nat} (u v w : Vec n) : vadd (vadd u v) w = vadd u (vadd v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

theorem vadd_self {n : Nat} (u : Vec n) : vadd u u = vzero := by
  funext i; simp [vadd, vzero]

theorem vadd_vzero {n : Nat} (u : Vec n) : vadd u vzero = u := by
  funext i; simp [vadd, vzero]

theorem vadd_eq_zero_iff {n : Nat} (u v : Vec n) : vadd u v = vzero ↔ u = v := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    simp [vadd, vzero] at hi
    exact hi
  · intro h; subst h; exact vadd_self u

def shift {n : Nat} (hn : 0 < n) (i : Fin n) (d : Nat) : Fin n :=
  ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩

def prev1 {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

def prev2 {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 2 * n - 2) % n, Nat.mod_lt _ hn⟩

theorem shift_zero {n : Nat} (hn : 0 < n) (i : Fin n) : shift hn i 0 = i := by
  apply Fin.ext; simp [shift, Nat.mod_eq_of_lt i.isLt]

theorem shift_add {n : Nat} (hn : 0 < n) (i : Fin n) (a b : Nat) :
    shift hn (shift hn i a) b = shift hn i (a + b) := by
  apply Fin.ext
  simp only [shift]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem shift_n {n : Nat} (hn : 0 < n) (i : Fin n) : shift hn i n = i := by
  apply Fin.ext; simp [shift, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem shift_prev1 {n : Nat} (hn : 0 < n) (i : Fin n) :
    shift hn (prev1 hn i) 1 = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [shift, prev1]
  have hmod : ((i.val + n - 1) % n + 1) % n = (i.val + n - 1 + 1) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod, show i.val + n - 1 + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem prev1_shift {n : Nat} (hn : 0 < n) (i : Fin n) :
    prev1 hn (shift hn i 1) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [shift, prev1]
  have h1 : (i.val + 1) % n + n - 1 = (i.val + 1) % n + (n - 1) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + 1 + (n - 1) = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem shift_prev2 {n : Nat} (hn : 0 < n) (i : Fin n) :
    shift hn (prev2 hn i) 2 = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [shift, prev2]
  have hmod : ((i.val + 2 * n - 2) % n + 2) % n = (i.val + 2 * n - 2 + 2) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod, show i.val + 2 * n - 2 + 2 = i.val + n * 2 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem prev2_shift {n : Nat} (hn : 0 < n) (i : Fin n) :
    prev2 hn (shift hn i 2) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [shift, prev2]
  have h1 : (i.val + 2) % n + 2 * n - 2 = (i.val + 2) % n + (2 * n - 2) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + 2 + (2 * n - 2) = i.val + n * 2 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem shift_prev1_prev1 {n : Nat} (hn : 0 < n) (i : Fin n) :
    prev1 hn (prev1 hn i) = prev2 hn i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [prev1, prev2]
  have h1 : (i.val + n - 1) % n + n - 1 = (i.val + n - 1) % n + (n - 1) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + n - 1 + (n - 1) = i.val + 2 * n - 2 by omega]

theorem shift_inj {n : Nat} (hn : 0 < n) (d : Nat) {i j : Fin n}
    (h : shift hn i d = shift hn j d) : i = j := by
  have hback : shift hn (shift hn i d) (n - d % n) = shift hn (shift hn j d) (n - d % n) :=
    congrArg (fun k => shift hn k (n - d % n)) h
  have hsimp : ∀ k : Fin n, shift hn (shift hn k d) (n - d % n) = k := by
    intro k
    apply Fin.ext
    simp only [shift]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hd : (d + (n - d % n)) % n = 0 := by
      have hdiv : n * (d / n) + d % n = d := Nat.div_add_mod d n
      have hlt : d % n < n := Nat.mod_lt d hn
      have hmul : n * (d / n + 1) = n * (d / n) + n := Nat.mul_succ n (d / n)
      have heq : d + (n - d % n) = n * (d / n + 1) := by omega
      rw [heq, Nat.mul_mod_right]
    rw [Nat.add_mod, hd, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt k.isLt]
  rw [hsimp, hsimp] at hback
  exact hback

theorem shift_eq_iff {n : Nat} (hn : 0 < n) (m : Fin n) {r s : Nat} (hr : r < n) (hs : s < n) :
    shift hn m r = shift hn m s ↔ r = s := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [shift] at hv
    have hm := m.isLt
    have hnorm : ∀ t, t < n → ((m.val + t) % n + n - m.val) % n = t := by
      intro t ht
      have h1 : (m.val + t) % n + n - m.val = (m.val + t) % n + (n - m.val) := by omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show m.val + t + (n - m.val) = t + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    rw [← hnorm r hr, ← hnorm s hs, hv]
  · intro h; subst h; rfl

def xorList (l : List Bool) : Bool := l.foldr xor false

theorem shift_ne_self {n : Nat} (hn : 0 < n) (m : Fin n) {d : Nat}
    (hd0 : 0 < d) (hdn : d < n) : shift hn m d ≠ m := fun h => by
  have := (shift_eq_iff hn m hdn hn).mp (h.trans (shift_zero hn m).symm)
  omega

theorem sub_mod_eq_zero_iff {n : Nat} (a b : Fin n)
    (h0 : (a.val + n - b.val) % n = 0) : a = b := by
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext
  have hdiv := Nat.div_add_mod (a.val + n - b.val) n
  rw [h0, Nat.add_zero] at hdiv
  have hq : (a.val + n - b.val) / n = 1 := by
    have hge : 1 ≤ (a.val + n - b.val) / n := by
      by_cases hq0 : (a.val + n - b.val) / n = 0
      · rw [hq0, Nat.mul_zero] at hdiv; omega
      · exact Nat.pos_of_ne_zero hq0
    have hle : (a.val + n - b.val) / n ≤ 1 := by
      by_cases hq2 : 2 ≤ (a.val + n - b.val) / n
      · have hmul := Nat.mul_le_mul_left n hq2
        have h2 : n * 2 = n + n := by omega
        omega
      · omega
    omega
  rw [hq, Nat.mul_one] at hdiv; omega

theorem xorList_nil : xorList [] = false := rfl
theorem xorList_cons (a : Bool) (l : List Bool) : xorList (a :: l) = xor a (xorList l) := rfl

theorem xorList_append (l1 l2 : List Bool) :
    xorList (l1 ++ l2) = xor (xorList l1) (xorList l2) := by
  induction l1 with
  | nil => simp [xorList]
  | cons a t ih =>
    simp only [List.cons_append, xorList_cons, ih]
    cases a <;> cases xorList t <;> cases xorList l2 <;> rfl

theorem xorList_map_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorList (l.map (fun x => xor (f x) (g x))) = xor (xorList (l.map f)) (xorList (l.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, xorList_cons, ih]
    cases f a <;> cases g a <;> cases xorList (t.map f) <;> cases xorList (t.map g) <;> rfl

def xorFin {n : Nat} (f : Fin n → Bool) : Bool :=
  xorList ((List.finRange n).map f)

def dot {n : Nat} (u v : Vec n) : Bool :=
  xorFin (fun i => u i && v i)

theorem xorFin_xor {n : Nat} (f g : Fin n → Bool) :
    xorFin (fun i => xor (f i) (g i)) = xor (xorFin f) (xorFin g) :=
  xorList_map_xor (List.finRange n) f g

theorem xorFin_false {n : Nat} : xorFin (fun _ : Fin n => false) = false := by
  unfold xorFin
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons _ t ih => simp [xorList_cons, ih]

theorem xorFin_const_true (n : Nat) : xorFin (fun _ : Fin n => true) = decide (n % 2 = 1) := by
  unfold xorFin
  have hlen : ((List.finRange n).map (fun _ : Fin n => true)).length = n := by
    simp [List.length_finRange]
  have hall : ∀ b ∈ (List.finRange n).map (fun _ : Fin n => true), b = true := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨_, _, h⟩
    exact h.symm
  generalize (List.finRange n).map (fun _ : Fin n => true) = l at hlen hall
  induction l generalizing n with
  | nil =>
    simp at hlen; subst hlen; rfl
  | cons a t ih =>
    have ha : a = true := hall a (by simp)
    subst ha
    simp only [List.length_cons] at hlen
    have ht : ∀ b ∈ t, b = true := fun b hb => hall b (by simp [hb])
    have ih' := ih t.length rfl ht
    rw [xorList_cons, ih', ← hlen]
    cases h : t.length % 2 with
    | zero =>
      have : (t.length + 1) % 2 = 1 := by omega
      simp [this]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      have : (t.length + 1) % 2 = 0 := by omega
      simp [this]

def xorRange (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xor (xorRange f k) (f k)

theorem xorRange_congr {f g : Nat → Bool} {m : Nat} (h : ∀ k < m, f k = g k) :
    xorRange f m = xorRange g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

theorem xorRange_add (f : Nat → Bool) (a b : Nat) :
    xorRange f (a + b) = xor (xorRange f a) (xorRange (fun k => f (a + k)) b) := by
  induction b with
  | zero => simp [xorRange]
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    simp only [xorRange, ih]
    cases xorRange f a <;> cases xorRange (fun j => f (a + j)) k <;> cases f (a + k) <;> rfl

theorem xorRange_false (m : Nat) : xorRange (fun _ => false) m = false := by
  induction m with
  | zero => rfl
  | succ k ih => simp [xorRange, ih]

theorem xorFin_eq_xorRange {n : Nat} (f : Fin n → Bool) :
    xorFin f = xorRange (fun k => if h : k < n then f ⟨k, h⟩ else false) n := by
  unfold xorFin
  suffices ∀ (m : Nat) (hm : m ≤ n),
      xorList (((List.finRange n).take m).map f) =
      xorRange (fun k => if h : k < n then f ⟨k, h⟩ else false) m by
    have h := this n (Nat.le_refl n)
    rw [List.take_of_length_le (by simp [List.length_finRange])] at h
    exact h
  intro m hm
  induction m with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := by omega
    have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
      have hlen : k < (List.finRange n).length := by simp [List.length_finRange]; exact hk
      rw [List.take_add_one, List.getElem?_eq_getElem hlen]
      simp [List.getElem_finRange]
    rw [htake, List.map_append, xorList_append, ih (by omega)]
    simp [xorRange, xorList, hk]

theorem xorFin_shift1 {n : Nat} (hn : 0 < n) (f : Fin n → Bool) :
    xorFin (fun i => f (shift hn i 1)) = xorFin f := by
  rw [xorFin_eq_xorRange, xorFin_eq_xorRange]
  have hn1 : n = (n - 1) + 1 := by omega
  have hL : xorRange (fun k => if h : k < n then f (shift hn ⟨k, h⟩ 1) else false) n =
      xor (xorRange (fun k => if h : k + 1 < n then f ⟨k + 1, h⟩ else false) (n - 1))
          (f ⟨0, hn⟩) := by
    have hstep : xorRange (fun k => if h : k < n then f (shift hn ⟨k, h⟩ 1) else false) n =
        xorRange (fun k => if h : k < n then f (shift hn ⟨k, h⟩ 1) else false) ((n - 1) + 1) :=
      congrArg _ hn1
    rw [hstep]
    simp only [xorRange]
    have hlast : (if h : n - 1 < n then f (shift hn ⟨n - 1, h⟩ 1) else false) = f ⟨0, hn⟩ := by
      have hlt : n - 1 < n := by omega
      simp only [dif_pos hlt]
      congr 1; apply Fin.ext; simp only [shift]
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [hlast]
    congr 1
    apply xorRange_congr
    intro k hk
    have h1 : k < n := by omega
    have h2 : k + 1 < n := by omega
    simp only [dif_pos h1, dif_pos h2]
    congr 1; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt h2]
  have hn2 : n = 1 + (n - 1) := by omega
  have hR : xorRange (fun k => if h : k < n then f ⟨k, h⟩ else false) n =
      xor (f ⟨0, hn⟩)
          (xorRange (fun k => if h : k + 1 < n then f ⟨k + 1, h⟩ else false) (n - 1)) := by
    have hstep : xorRange (fun k => if h : k < n then f ⟨k, h⟩ else false) n =
        xorRange (fun k => if h : k < n then f ⟨k, h⟩ else false) (1 + (n - 1)) :=
      congrArg _ hn2
    rw [hstep, xorRange_add]
    have h0 : xorRange (fun k => if h : k < n then f ⟨k, h⟩ else false) 1 = f ⟨0, hn⟩ := by
      simp [xorRange, hn]
    rw [h0]
    congr 1
    apply xorRange_congr
    intro k hk
    have h2 : k + 1 < n := by omega
    have h3 : 1 + k < n := by omega
    simp only [dif_pos h2, dif_pos h3]
    congr 1; apply Fin.ext; simp; omega
  rw [hL, hR]
  cases xorRange (fun k => if h : k + 1 < n then f ⟨k + 1, h⟩ else false) (n - 1) <;>
  cases f ⟨0, hn⟩ <;> rfl

theorem xorFin_shift {n : Nat} (hn : 0 < n) (d : Nat) (f : Fin n → Bool) :
    xorFin (fun i => f (shift hn i d)) = xorFin f := by
  induction d generalizing f with
  | zero =>
    have : (fun i => f (shift hn i 0)) = f := funext fun i => by rw [shift_zero]
    rw [this]
  | succ k ih =>
    have h1 : (fun i => f (shift hn i (k + 1))) = (fun i => f (shift hn (shift hn i k) 1)) :=
      funext fun i => by rw [shift_add]
    rw [h1, ih (fun i => f (shift hn i 1)), xorFin_shift1]

theorem xorFin_single {n : Nat} (j : Fin n) (f : Fin n → Bool)
    (h : ∀ i, i ≠ j → f i = false) : xorFin f = f j := by
  rw [xorFin_eq_xorRange]
  have hsplit : n = j.val + 1 + (n - j.val - 1) := by omega
  have hstep : xorRange (fun k => if hk : k < n then f ⟨k, hk⟩ else false) n =
      xorRange (fun k => if hk : k < n then f ⟨k, hk⟩ else false) (j.val + 1 + (n - j.val - 1)) :=
    congrArg _ hsplit
  rw [hstep, xorRange_add, xorRange_add]
  have hpre : xorRange (fun k => if hk : k < n then f ⟨k, hk⟩ else false) j.val = false := by
    rw [xorRange_congr (g := fun _ => false), xorRange_false]
    intro k hk
    have hkn : k < n := by omega
    simp only [dif_pos hkn]
    exact h ⟨k, hkn⟩ (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
  have hpost : xorRange (fun k => if hk : j.val + 1 + k < n then f ⟨j.val + 1 + k, hk⟩ else false)
      (n - j.val - 1) = false := by
    rw [xorRange_congr (g := fun _ => false), xorRange_false]
    intro k hk
    have hkn : j.val + 1 + k < n := by omega
    simp only [dif_pos hkn]
    exact h ⟨j.val + 1 + k, hkn⟩ (by intro heq; have := congrArg Fin.val heq; simp at this; omega)
  have hmid : xorRange (fun k => if hk : j.val + k < n then f ⟨j.val + k, hk⟩ else false) 1 = f j := by
    simp only [xorRange, Nat.add_zero, dif_pos j.isLt, Bool.false_xor]
  rw [hpre, hmid, hpost]
  simp

theorem dot_vunit {n : Nat} (b : Vec n) (j : Fin n) : dot b (vunit j) = b j := by
  unfold dot
  rw [xorFin_single j]
  · simp [vunit]
  · intro i hi; simp [vunit, hi]

theorem dot_vone {n : Nat} (b : Vec n) : dot b vone = xorFin b := by
  unfold dot vone; congr 1; funext i; simp

theorem dot_vadd_right {n : Nat} (a u v : Vec n) :
    dot a (vadd u v) = xor (dot a u) (dot a v) := by
  unfold dot vadd
  rw [← xorFin_xor]
  congr 1; funext i
  cases a i <;> cases u i <;> cases v i <;> rfl

theorem dot_vadd_left {n : Nat} (u v a : Vec n) :
    dot (vadd u v) a = xor (dot u a) (dot v a) := by
  unfold dot vadd
  rw [← xorFin_xor]
  congr 1; funext i
  cases u i <;> cases v i <;> cases a i <;> rfl

theorem dot_comm {n : Nat} (u v : Vec n) : dot u v = dot v u := by
  unfold dot; congr 1; funext i; exact Bool.and_comm (u i) (v i)

theorem dot_vzero_right {n : Nat} (u : Vec n) : dot u vzero = false := by
  unfold dot vzero
  have : (fun i => u i && false) = fun _ => false := funext fun i => by simp
  rw [this, xorFin_false]

/-! ### Section 2: Exact MO #512655 Definitions (2×2 Sign Matrices, Trace, and χ) -/

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

structure Mat2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int

def Mat2.entry (M : Mat2) (s t : Bool) : Int :=
  match s, t with
  | false, false => M.m00
  | false, true  => M.m01
  | true,  false => M.m10
  | true,  true  => M.m11

def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10,
   A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10,
   A.m10 * B.m01 + A.m11 * B.m11⟩

def Mat2.trace (A : Mat2) : Int := A.m00 + A.m11

theorem Mat2.mul_entry (A B : Mat2) (s t : Bool) :
    (Mat2.mul A B).entry s t =
      A.entry s false * B.entry false t + A.entry s true * B.entry true t := by
  cases s <;> cases t <;> rfl

def Ak {n : Nat} (hn : 0 < n) (b a : Vec n) (k : Fin n) : Mat2 :=
  let g := a (prev1 hn k)
  let h := xor (xor (a k) (a (prev2 hn k))) (b k)
  let e := fun s t => sign (xor (h && s) (g && s && t))
  ⟨e false false, e false true, e true false, e true true⟩

theorem Ak_entry {n : Nat} (hn : 0 < n) (b a : Vec n) (k : Fin n) (s t : Bool) :
    (Ak hn b a k).entry s t =
      sign (xor (xor (xor (a k) (a (prev2 hn k))) (b k) && s) (a (prev1 hn k) && s && t)) := by
  cases s <;> cases t <;> rfl

def matProdAux {n : Nat} (M : Fin n → Mat2) : (m : Nat) → m ≤ n → Mat2
  | 0, _ => Mat2.id
  | m + 1, hm => Mat2.mul (matProdAux M m (Nat.le_of_succ_le hm)) (M ⟨m, hm⟩)

/-- The cyclic matrix trace W_b(a) = Tr(A_0(a) A_1(a) ... A_{n-1}(a)) from MO #512655. -/
def W {n : Nat} (hn : 0 < n) (b a : Vec n) : Int :=
  (matProdAux (Ak hn b a) n (Nat.le_refl n)).trace

/-- The Keccak-style nonlinear map chi_i(s) = s_i + s_{i+2} + s_{i+1} * s_{i+2} (mod 2). -/
def chi {n : Nat} (hn : 0 < n) (s : Vec n) : Vec n :=
  fun i => xor (s i) (xor (s (shift hn i 2)) (s (shift hn i 1) && s (shift hn i 2)))

/-! ### Section 3: Finite Sums over F_2^n and Trace = Walsh Sum -/

def sumVec : (n : Nat) → (Vec n → Int) → Int
  | 0, F => F Fin.elim0
  | n + 1, F =>
      sumVec n (fun v => F (vcons false v)) +
      sumVec n (fun v => F (vcons true v))

theorem sumVec_congr {n : Nat} {F G : Vec n → Int} (h : ∀ v, F v = G v) :
    sumVec n F = sumVec n G := by
  induction n with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [sumVec]
    rw [ih (fun v => h (vcons false v)), ih (fun v => h (vcons true v))]

theorem sumVec_add {n : Nat} (F G : Vec n → Int) :
    sumVec n (fun v => F v + G v) = sumVec n F + sumVec n G := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumVec, ih]; omega

theorem sumVec_sub {n : Nat} (F G : Vec n → Int) :
    sumVec n (fun v => F v - G v) = sumVec n F - sumVec n G := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumVec, ih]; omega

theorem sumVec_mul_left {n : Nat} (c : Int) (F : Vec n → Int) :
    sumVec n (fun v => c * F v) = c * sumVec n F := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumVec, ih, Int.mul_add]

theorem sumVec_mul_right {n : Nat} (F : Vec n → Int) (c : Int) :
    sumVec n (fun v => F v * c) = sumVec n F * c := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumVec, ih, Int.add_mul]

theorem sumVec_const {n : Nat} (c : Int) :
    sumVec n (fun _ => c) = (2 : Int) ^ n * c := by
  induction n with
  | zero => simp [sumVec]
  | succ k ih =>
    simp only [sumVec, ih, Int.pow_succ]
    have hmul : (2 : Int) ^ k * 2 * c = (2 : Int) ^ k * c + (2 : Int) ^ k * c := by
      rw [Int.mul_assoc, show (2 : Int) * c = c + c by omega, Int.mul_add]
    omega

theorem sumVec_comm {n m : Nat} (F : Vec n → Vec m → Int) :
    sumVec n (fun u => sumVec m (fun v => F u v)) =
    sumVec m (fun v => sumVec n (fun u => F u v)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumVec, ih, sumVec_add]

theorem sumVec_nonneg {n : Nat} {F : Vec n → Int} (h : ∀ v, 0 ≤ F v) :
    0 ≤ sumVec n F := by
  induction n with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [sumVec]
    have h0 := ih (fun v => h (vcons false v))
    have h1 := ih (fun v => h (vcons true v))
    omega

theorem sumVec_eq_zero_of_nonneg {n : Nat} {F : Vec n → Int} (h : ∀ v, 0 ≤ F v)
    (hsum : sumVec n F = 0) : ∀ v, F v = 0 := by
  induction n with
  | zero =>
    intro v
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    rw [hv]; exact hsum
  | succ k ih =>
    simp only [sumVec] at hsum
    have h0 := sumVec_nonneg (fun v => h (vcons false v))
    have h1 := sumVec_nonneg (fun v => h (vcons true v))
    have hz0 : sumVec k (fun v => F (vcons false v)) = 0 := by omega
    have hz1 : sumVec k (fun v => F (vcons true v)) = 0 := by omega
    intro v
    rw [vcons_eta v]
    cases h0v : v ⟨0, Nat.zero_lt_succ k⟩
    · exact ih (fun w => h (vcons false w)) hz0 _
    · exact ih (fun w => h (vcons true w)) hz1 _

theorem sumVec_single {n : Nat} (u : Vec n) (F : Vec n → Int)
    (h : ∀ v, v ≠ u → F v = 0) : sumVec n F = F u := by
  induction n with
  | zero =>
    have hu : u = Fin.elim0 := funext fun i => i.elim0
    rw [hu]; rfl
  | succ k ih =>
    simp only [sumVec]
    have hu := vcons_eta u
    cases h0 : u ⟨0, Nat.zero_lt_succ k⟩
    · have h1zero : sumVec k (fun v => F (vcons true v)) = 0 := by
        rw [sumVec_congr (G := fun _ => 0)]
        · rw [sumVec_const]; simp
        · intro v; apply h; intro heq
          have := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
          rw [vcons_zero, h0] at this; exact Bool.noConfusion this
      rw [h1zero, Int.add_zero]
      rw [ih (fun i => u i.succ) (fun v => F (vcons false v))]
      · rw [← h0, ← hu]
      · intro v hv; apply h; intro heq
        apply hv; funext i
        have := congrFun heq i.succ
        rw [vcons_succ] at this; exact this
    · have h0zero : sumVec k (fun v => F (vcons false v)) = 0 := by
        rw [sumVec_congr (G := fun _ => 0)]
        · rw [sumVec_const]; simp
        · intro v; apply h; intro heq
          have := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
          rw [vcons_zero, h0] at this; exact Bool.noConfusion this
      rw [h0zero, Int.zero_add]
      rw [ih (fun i => u i.succ) (fun v => F (vcons true v))]
      · rw [← h0, ← hu]
      · intro v hv; apply h; intro heq
        apply hv; funext i
        have := congrFun heq i.succ
        rw [vcons_succ] at this; exact this

theorem dot_vcons {n : Nat} (a0 d0 : Bool) (a d : Vec n) :
    dot (vcons a0 a) (vcons d0 d) = xor (a0 && d0) (dot a d) := by
  unfold dot xorFin
  rw [List.finRange_succ]
  simp only [List.map_cons, xorList_cons, List.map_map]
  have h0 : vcons a0 a 0 = a0 := rfl
  have hd0 : vcons d0 d 0 = d0 := rfl
  rw [h0, hd0]
  congr 1

theorem two_pow_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; omega

open Classical in
theorem sumVec_char_orthog {n : Nat} (d : Vec n) :
    sumVec n (fun a => sign (dot a d)) = if d = vzero then (2 : Int) ^ n else 0 := by
  induction n with
  | zero =>
    have hd : d = vzero := funext fun i => i.elim0
    simp [sumVec, dot, xorFin, xorList, sign, hd]
  | succ k ih =>
    simp only [sumVec]
    have hcons : ∀ b (a : Vec k),
        sign (dot (vcons b a) d) =
        sign (b && d ⟨0, Nat.zero_lt_succ k⟩) * sign (dot a (fun i => d i.succ)) := by
      intro b a
      have hd := vcons_eta d
      conv => lhs; arg 1; arg 2; rw [hd]
      rw [dot_vcons, sign_xor]
    rw [sumVec_congr (fun a => hcons false a), sumVec_congr (fun a => hcons true a)]
    rw [sumVec_mul_left, sumVec_mul_left]
    rw [ih (fun i => d i.succ)]
    cases hd0 : d ⟨0, Nat.zero_lt_succ k⟩
    · simp only [Bool.and_false]
      have hs1 : sign false = 1 := rfl
      rw [hs1, Int.one_mul]
      by_cases htail : (fun i : Fin k => d i.succ) = vzero
      · have hall : d = vzero := by
          rw [vcons_eta d, hd0]
          funext i
          by_cases hi : i.val = 0
          · simp [vcons, hi, vzero]
          · simp only [vcons, hi, dite_false, vzero]
            exact congrFun htail ⟨i.val - 1, by omega⟩
        rw [if_pos htail, if_pos hall, Int.pow_succ]
        omega
      · have hall : d ≠ vzero := by
          intro h; apply htail; funext j; exact congrFun h j.succ
        simp [htail, hall]
    · have hall : d ≠ vzero := by
        intro h; have := congrFun h ⟨0, Nat.zero_lt_succ k⟩
        rw [hd0] at this; exact Bool.noConfusion this
      have hs0 : sign false = 1 := rfl
      have hs1 : sign true = -1 := rfl
      simp only [Bool.and_true, hs0, hs1, hall, ite_false]
      split <;> omega

theorem sumVec_vsnoc {n : Nat} (F : Vec (n + 1) → Int) :
    sumVec (n + 1) F =
      sumVec n (fun v => F (vsnoc v false)) +
      sumVec n (fun v => F (vsnoc v true)) := by
  induction n with
  | zero =>
    simp only [sumVec]
    have h0 : vcons false (Fin.elim0 : Vec 0) = vsnoc (Fin.elim0 : Vec 0) false := by
      funext i; have : i.val = 0 := by omega
      simp [vcons, vsnoc]
    have h1 : vcons true (Fin.elim0 : Vec 0) = vsnoc (Fin.elim0 : Vec 0) true := by
      funext i; have : i.val = 0 := by omega
      simp [vcons, vsnoc]
    rw [h0, h1]
  | succ k ih =>
    have h1 := ih (fun v => F (vcons false v))
    have h2 := ih (fun v => F (vcons true v))
    have hcs : ∀ (a b : Bool) (v : Vec k),
        vcons a (vsnoc v b) = vsnoc (vcons a v) b := by
      intro a b v; funext i
      by_cases hi0 : i.val = 0
      · simp [vcons, vsnoc, hi0]
      · by_cases hil : i.val < k + 1
        · have h1' : i.val - 1 < k := by omega
          simp [vcons, vsnoc, hi0, hil, h1']
        · have h1' : ¬ (i.val - 1 < k) := by omega
          simp [vcons, vsnoc, hi0, hil, h1']
    change sumVec (k + 1) (fun v => F (vcons false v)) +
           sumVec (k + 1) (fun v => F (vcons true v)) =
           (sumVec k (fun v => F (vsnoc (vcons false v) false)) +
            sumVec k (fun v => F (vsnoc (vcons true v) false))) +
           (sumVec k (fun v => F (vsnoc (vcons false v) true)) +
            sumVec k (fun v => F (vsnoc (vcons true v) true)))
    rw [h1, h2]
    rw [sumVec_congr (fun v => congrArg F (hcs false false v)),
        sumVec_congr (fun v => congrArg F (hcs false true v)),
        sumVec_congr (fun v => congrArg F (hcs true false v)),
        sumVec_congr (fun v => congrArg F (hcs true true v))]
    omega

def chainProd {n : Nat} (M : Fin n → Mat2) : (m : Nat) → (hm : m ≤ n) → Bool → Vec m → Int
  | 0, _, _, _ => 1
  | k + 1, hk, s0, v =>
      let prev := if h : k = 0 then s0 else v ⟨k - 1, by omega⟩
      chainProd M k (Nat.le_of_succ_le hk) s0 (fun i => v i.castSucc) *
        (M ⟨k, hk⟩).entry prev (v ⟨k, by omega⟩)

theorem matProdAux_entry_eq_sumVec {n : Nat} (M : Fin n → Mat2) :
    ∀ (m : Nat) (hm : m + 1 ≤ n) (s0 sm : Bool),
      (matProdAux M (m + 1) hm).entry s0 sm =
      sumVec m (fun v =>
        chainProd M m (Nat.le_of_succ_le hm) s0 v *
        (M ⟨m, hm⟩).entry (if h : m = 0 then s0 else v ⟨m - 1, by omega⟩) sm) := by
  intro m
  induction m with
  | zero =>
    intro hm s0 sm
    simp only [matProdAux, sumVec, chainProd, dite_true, Int.one_mul]
    rw [Mat2.mul_entry]
    cases s0 <;> cases sm <;> simp [Mat2.id, Mat2.entry]
  | succ k ih =>
    intro hm s0 sm
    have hprev := ih (Nat.le_of_succ_le hm) s0
    change (Mat2.mul (matProdAux M (k + 1) (Nat.le_of_succ_le hm)) (M ⟨k + 1, hm⟩)).entry s0 sm = _
    rw [Mat2.mul_entry, hprev false, hprev true, sumVec_vsnoc, ← sumVec_mul_right, ← sumVec_mul_right]
    have hbranch : ∀ (b : Bool) (v : Vec k),
        chainProd M k (Nat.le_of_succ_le (Nat.le_of_succ_le hm)) s0 v *
          (M ⟨k, Nat.le_of_succ_le hm⟩).entry (if h : k = 0 then s0 else v ⟨k - 1, by omega⟩) b *
          (M ⟨k + 1, hm⟩).entry b sm =
        chainProd M (k + 1) (Nat.le_of_succ_le hm) s0 (vsnoc v b) *
          (M ⟨k + 1, hm⟩).entry (if h : k + 1 = 0 then s0 else vsnoc v b ⟨k + 1 - 1, by omega⟩) sm := by
      intro b v
      simp only [chainProd, show k + 1 ≠ 0 by omega, dite_false]
      have hcast : (fun i : Fin k => vsnoc v b i.castSucc) = v := by
        funext i; exact vsnoc_castSucc v b i
      have hlast1 : vsnoc v b ⟨k, Nat.lt_succ_self k⟩ = b := vsnoc_last v b
      have hlast2 : vsnoc v b ⟨k + 1 - 1, by omega⟩ = b := vsnoc_last v b
      have hprev_eq : (if h : k = 0 then s0 else vsnoc v b ⟨k - 1, by omega⟩) =
          (if h : k = 0 then s0 else v ⟨k - 1, by omega⟩) := by
        split
        · rfl
        · rename_i hk0
          exact vsnoc_castSucc v b ⟨k - 1, by omega⟩
      rw [hcast, hlast1, hlast2, hprev_eq]
    rw [sumVec_congr (hbranch false), sumVec_congr (hbranch true)]

def traceExp {n : Nat} (hn : 0 < n) (b a s : Vec n) (k : Fin n) : Bool :=
  xor (xor (xor (a k) (a (prev2 hn k))) (b k) && s k)
      (a (prev1 hn k) && s k && s (shift hn k 1))

theorem chainProd_Ak {n : Nat} (hn : 0 < n) (b a s : Vec n) :
    ∀ (m : Nat) (hm : m < n),
      chainProd (Ak hn b a) m (Nat.le_of_lt hm) (s ⟨0, hn⟩) (fun i => s ⟨i.val + 1, by omega⟩) =
      sign (xorRange (fun k => if hk : k < n then traceExp hn b a s ⟨k, hk⟩ else false) m) := by
  intro m hm
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [chainProd, xorRange]
    have hcast : (fun i : Fin k => s ⟨i.castSucc.val + 1, by omega⟩) =
                 (fun i : Fin k => s ⟨i.val + 1, by omega⟩) := rfl
    rw [hcast, ih (by omega), sign_xor]
    congr 1
    have hkn : k < n := by omega
    have hk1 : k + 1 < n := by omega
    simp only [dif_pos hkn, Ak_entry, traceExp]
    have hs1 : (if h : k = 0 then s ⟨0, hn⟩ else s ⟨k - 1 + 1, by omega⟩) = s ⟨k, hkn⟩ := by
      split
      · subst_vars; rfl
      · congr 1; apply Fin.ext; simp; omega
    have hs2 : s ⟨k + 1, hk1⟩ = s (shift hn ⟨k, hkn⟩ 1) := by
      congr 1; apply Fin.ext; simp [shift, Nat.mod_eq_of_lt hk1]
    rw [hs1, hs2]

theorem xorFin_traceExp {n : Nat} (hn : 0 < n) (b a s : Vec n) :
    xorFin (traceExp hn b a s) = xor (dot a (chi hn s)) (dot b s) := by
  have h1 : traceExp hn b a s = fun k =>
      xor (xor (a k && s k) (a (prev2 hn k) && s k))
          (xor (b k && s k) (a (prev1 hn k) && s k && s (shift hn k 1))) := by
    funext k; unfold traceExp
    cases a k <;> cases a (prev2 hn k) <;> cases b k <;> cases s k <;>
    cases a (prev1 hn k) <;> cases s (shift hn k 1) <;> rfl
  rw [h1, xorFin_xor, xorFin_xor, xorFin_xor]
  have hshift2 : xorFin (fun k => a (prev2 hn k) && s k) =
      xorFin (fun i => a i && s (shift hn i 2)) := by
    rw [← xorFin_shift hn 2 (fun k => a (prev2 hn k) && s k)]
    congr 1; funext i; rw [prev2_shift]
  have hshift1 : xorFin (fun k => a (prev1 hn k) && s k && s (shift hn k 1)) =
      xorFin (fun i => a i && (s (shift hn i 1) && s (shift hn i 2))) := by
    rw [← xorFin_shift hn 1 (fun k => a (prev1 hn k) && s k && s (shift hn k 1))]
    congr 1; funext i
    rw [prev1_shift, shift_add]
    cases a i <;> cases s (shift hn i 1) <;> cases s (shift hn i 2) <;> rfl
  rw [hshift2, hshift1]
  unfold dot chi
  have hchi : (fun i => a i && xor (s i) (xor (s (shift hn i 2)) (s (shift hn i 1) && s (shift hn i 2)))) =
      fun i => xor (xor (a i && s i) (a i && s (shift hn i 2)))
                   (a i && (s (shift hn i 1) && s (shift hn i 2))) := by
    funext i
    cases a i <;> cases s i <;> cases s (shift hn i 1) <;> cases s (shift hn i 2) <;> rfl
  rw [hchi, xorFin_xor, xorFin_xor]
  cases xorFin (fun i => a i && s i) <;>
  cases xorFin (fun i => a i && s (shift hn i 2)) <;>
  cases xorFin (fun i => b i && s i) <;>
  cases xorFin (fun i => a i && (s (shift hn i 1) && s (shift hn i 2))) <;> rfl

/-- Exact Matrix-Trace to Walsh-Sum Identity for MO #512655 (all n >= 1). -/
theorem W_eq_walsh {n : Nat} (hn : 0 < n) (b a : Vec n) :
    W hn b a = sumVec n (fun s => sign (xor (dot a (chi hn s)) (dot b s))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold W Mat2.trace
  have h0 : (matProdAux (Ak hn b a) (m + 1) (Nat.le_refl _)).m00 =
      (matProdAux (Ak hn b a) (m + 1) (Nat.le_refl _)).entry false false := rfl
  have h1 : (matProdAux (Ak hn b a) (m + 1) (Nat.le_refl _)).m11 =
      (matProdAux (Ak hn b a) (m + 1) (Nat.le_refl _)).entry true true := rfl
  rw [h0, h1, matProdAux_entry_eq_sumVec, matProdAux_entry_eq_sumVec]
  simp only [sumVec]
  have hterm : ∀ (s0 : Bool) (v : Vec m),
      chainProd (Ak hn b a) m (Nat.le_of_succ_le (Nat.le_refl (m + 1))) s0 v *
        (Ak hn b a ⟨m, Nat.lt_succ_self m⟩).entry
          (if h : m = 0 then s0 else v ⟨m - 1, by omega⟩) s0 =
      sign (xor (dot a (chi hn (vcons s0 v))) (dot b (vcons s0 v))) := by
    intro s0 v
    let s : Vec (m + 1) := vcons s0 v
    have hs0 : s ⟨0, hn⟩ = s0 := vcons_zero s0 v
    have hsv : (fun i : Fin m => s ⟨i.val + 1, by omega⟩) = v := by
      funext i; exact vcons_succ s0 v i
    have hcp := chainProd_Ak hn b a s m (Nat.lt_succ_self m)
    rw [hs0, hsv] at hcp
    rw [hcp, Ak_entry, ← sign_xor]
    congr 1
    rw [← xorFin_traceExp hn b a s, xorFin_eq_xorRange]
    simp only [xorRange, dif_pos (Nat.lt_succ_self m), traceExp]
    congr 1
    have hprev : (if h : m = 0 then s0 else v ⟨m - 1, by omega⟩) = s ⟨m, Nat.lt_succ_self m⟩ := by
      split
      · subst_vars; exact hs0.symm
      · simp [s, vcons, *]
    have hnext : s0 = s (shift hn ⟨m, Nat.lt_succ_self m⟩ 1) := by
      have : shift hn ⟨m, Nat.lt_succ_self m⟩ 1 = ⟨0, hn⟩ := by
        apply Fin.ext; simp [shift]
      rw [this, hs0]
    rw [hprev, hnext]
  rw [sumVec_congr (hterm false), sumVec_congr (hterm true)]

/-! ### Section 4: Elementary Bijectivity of χ for Odd n ≥ 1 -/

theorem chi_injective_step1 {n : Nat} (hn : 0 < n) {x y : Vec n}
    (hchi : chi hn x = chi hn y) (i : Fin n)
    (hi : xor (x i) (y i) = true) : xor (x (shift hn i 2)) (y (shift hn i 2)) = true := by
  have heq0 := congrFun hchi i
  have heq1 := congrFun hchi (shift hn i 1)
  simp only [chi, shift_add] at heq0 heq1
  cases hx0 : x i <;> cases hy0 : y i <;>
  cases hx1 : x (shift hn i 1) <;> cases hy1 : y (shift hn i 1) <;>
  cases hx2 : x (shift hn i 2) <;> cases hy2 : y (shift hn i 2) <;>
  cases hx3 : x (shift hn i 3) <;> cases hy3 : y (shift hn i 3) <;>
  simp_all

theorem chi_injective {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1) :
    Function.Injective (chi hn) := by
  intro x y hchi
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    have hex : ∃ i0 : Fin n, xor (x i0) (y i0) = true :=
      Classical.byContradiction fun hall => by
        apply hxy; funext i
        have hni : ¬ (xor (x i) (y i) = true) := fun h => hall ⟨i, h⟩
        cases hx : x i <;> cases hy : y i <;> simp_all
    obtain ⟨i0, hi0⟩ := hex
    have hstep1 : ∀ i : Fin n, xor (x i) (y i) = true →
        xor (x (shift hn i 1)) (y (shift hn i 1)) = true := by
      intro i hi
      have hk : ∀ k : Nat, xor (x (shift hn i (2 * k))) (y (shift hn i (2 * k))) = true := by
        intro k
        induction k with
        | zero => simpa [shift_zero] using hi
        | succ k ih =>
          have h := chi_injective_step1 hn hchi (shift hn i (2 * k)) ih
          rw [shift_add] at h; simpa [Nat.mul_succ] using h
      have h := hk ((n + 1) / 2)
      have hmod : shift hn i (2 * ((n + 1) / 2)) = shift hn i 1 := by
        apply Fin.ext; simp only [shift]
        have h2 : 2 * ((n + 1) / 2) = n + 1 := by omega
        rw [h2, show i.val + (n + 1) = (i.val + 1) + n by omega, Nat.add_mod_right]
      rw [hmod] at h
      exact h
    have hall1 : ∀ j : Fin n, xor (x j) (y j) = true := by
      have hiter : ∀ k : Nat, xor (x (shift hn i0 k)) (y (shift hn i0 k)) = true := by
        intro k
        induction k with
        | zero => simpa [shift_zero] using hi0
        | succ k ih =>
          have h := hstep1 (shift hn i0 k) ih
          rw [shift_add] at h; exact h
      intro j
      have hj : shift hn i0 (n + j.val - i0.val) = j := by
        apply Fin.ext; simp only [shift]
        have := i0.isLt; have := j.isLt
        rw [show i0.val + (n + j.val - i0.val) = j.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← hj]
      exact hiter (n + j.val - i0.val)
    have hpar : ∀ j : Fin n, xor (x (shift hn j 1)) (x (shift hn j 2)) = true := by
      intro j
      have heq := congrFun hchi j
      simp only [chi] at heq
      have h0 := hall1 j
      have h1 := hall1 (shift hn j 1)
      have h2 := hall1 (shift hn j 2)
      cases hx0 : x j <;> cases hy0 : y j <;>
      cases hx1 : x (shift hn j 1) <;> cases hy1 : y (shift hn j 1) <;>
      cases hx2 : x (shift hn j 2) <;> cases hy2 : y (shift hn j 2) <;> simp_all
    have hfold : xorFin (fun j => xor (x (shift hn j 1)) (x (shift hn j 2))) =
                 xorFin (fun _ : Fin n => true) := by
      congr 1; funext j; exact hpar j
    rw [xorFin_xor, xorFin_shift hn 1 x, xorFin_shift hn 2 x, Bool.xor_self,
        xorFin_const_true] at hfold
    simp [hodd] at hfold

open Classical in
theorem chi_surjective {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1) :
    Function.Surjective (chi hn) := by
  intro y
  exact Classical.byContradiction fun hnone => by
    let count (z : Vec n) : Int := sumVec n (fun x => if chi hn x = z then 1 else 0)
    have hle1 : ∀ z, count z ≤ 1 := by
      intro z
      by_cases hex : ∃ x, chi hn x = z
      · obtain ⟨x0, hx0⟩ := hex
        have hsingle : count z = 1 := by
          dsimp [count]
          rw [sumVec_single x0]
          · simp [hx0]
          · intro x hx
            have hne : chi hn x ≠ z := fun h => hx (chi_injective hn hodd (h.trans hx0.symm))
            simp [hne]
        omega
      · have hzero : count z = 0 := by
          dsimp [count]
          rw [sumVec_congr (G := fun _ => 0)]
          · rw [sumVec_const]; simp
          · intro x; have hne : chi hn x ≠ z := fun h => hex ⟨x, h⟩; simp [hne]
        omega
    have hy0 : count y = 0 := by
      dsimp [count]
      rw [sumVec_congr (G := fun _ => 0)]
      · rw [sumVec_const]; simp
      · intro x; have hne : chi hn x ≠ y := fun h => hnone ⟨x, h⟩; simp [hne]
    have htotal : sumVec n count = (2 : Int) ^ n := by
      dsimp [count]
      rw [sumVec_comm]
      rw [sumVec_congr (G := fun _ => 1)]
      · rw [sumVec_const]; simp
      · intro x
        rw [sumVec_single (chi hn x)]
        · simp
        · intro z hz; simp [Ne.symm hz]
    have hdiff_nonneg : ∀ z, 0 ≤ (1 - count z) := fun z => by have := hle1 z; omega
    have hdiff_sum : sumVec n (fun z => 1 - count z) = 0 := by
      rw [sumVec_sub, sumVec_const, htotal]; simp
    have hdiff_all := sumVec_eq_zero_of_nonneg hdiff_nonneg hdiff_sum y
    omega

/-! ### Section 5: Parseval, Nonemptiness of Supp(b), and Orthogonality to U_c -/

open Classical in
theorem parseval_W {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1) (b : Vec n) :
    sumVec n (fun a => W hn b a * W hn b a) = (2 : Int) ^ n * (2 : Int) ^ n := by
  have hexp : ∀ a, W hn b a * W hn b a =
      sumVec n (fun x => sumVec n (fun y =>
        sign (dot a (vadd (chi hn x) (chi hn y))) * sign (dot b (vadd x y)))) := by
    intro a
    rw [W_eq_walsh hn b a]
    rw [← sumVec_mul_right]
    apply sumVec_congr; intro x
    rw [← sumVec_mul_left]
    apply sumVec_congr; intro y
    rw [← sign_xor, ← sign_xor, dot_vadd_right, dot_vadd_right]
    congr 1
    cases dot a (chi hn x) <;> cases dot b x <;>
    cases dot a (chi hn y) <;> cases dot b y <;> rfl
  rw [sumVec_congr hexp, sumVec_comm]
  have hinner : ∀ x,
      sumVec n (fun a => sumVec n (fun y =>
        sign (dot a (vadd (chi hn x) (chi hn y))) * sign (dot b (vadd x y)))) =
      (2 : Int) ^ n := by
    intro x
    rw [sumVec_comm]
    rw [sumVec_single x]
    · simp only [vadd_self, dot_vzero_right]
      have hs : sign false = 1 := rfl
      rw [hs, Int.one_mul, sumVec_const, Int.mul_one]
    · intro y hy
      rw [sumVec_mul_right, sumVec_char_orthog]
      have hne : vadd (chi hn x) (chi hn y) ≠ vzero := by
        intro h; rw [vadd_eq_zero_iff] at h
        exact hy (chi_injective hn hodd h).symm
      simp [hne]
  rw [sumVec_congr hinner, sumVec_const]

theorem supp_nonempty {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1) (b : Vec n) :
    ∃ a : Vec n, W hn b a ≠ 0 :=
  Classical.byContradiction fun hnone => by
    have hall : ∀ a, W hn b a * W hn b a = 0 := by
      intro a
      have h0 : W hn b a = 0 := Classical.byContradiction fun hne => hnone ⟨a, hne⟩
      simp [h0]
    have hp := parseval_W hn hodd b
    rw [sumVec_congr hall, sumVec_const] at hp
    simp only [Int.mul_zero] at hp
    have hpos := two_pow_pos n
    have hpos2 : (0 : Int) < (2 : Int) ^ n * (2 : Int) ^ n := Int.mul_pos hpos hpos
    omega

open Classical in
theorem dot_orthog_Uc {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1) (b c : Vec n)
    (hvanish : ∀ a, W hn b a ≠ 0 → dot c a = false) :
    ∀ x u : Vec n, vadd (chi hn (vadd x u)) (chi hn x) = c → dot b u = false := by
  have hterm : ∀ a, sign (dot a c) * (W hn b a * W hn b a) = W hn b a * W hn b a := by
    intro a
    by_cases hw : W hn b a = 0
    · simp [hw]
    · have hc := hvanish a hw
      rw [dot_comm, hc]; simp [sign]
  have hsum_eq : sumVec n (fun a => sign (dot a c) * (W hn b a * W hn b a)) =
      (2 : Int) ^ n * (2 : Int) ^ n := by
    rw [sumVec_congr hterm, parseval_W hn hodd b]
  have hexp : ∀ a, sign (dot a c) * (W hn b a * W hn b a) =
      sumVec n (fun x => sumVec n (fun y =>
        sign (dot a (vadd c (vadd (chi hn x) (chi hn y)))) * sign (dot b (vadd x y)))) := by
    intro a
    rw [W_eq_walsh hn b a, ← sumVec_mul_right, ← sumVec_mul_left]
    apply sumVec_congr; intro x
    rw [← sumVec_mul_left, ← sumVec_mul_left]
    apply sumVec_congr; intro y
    rw [← Int.mul_assoc, ← sign_xor, ← sign_xor, ← sign_xor,
        dot_vadd_right, dot_vadd_right, dot_vadd_right]
    congr 1
    cases dot a c <;> cases dot a (chi hn x) <;> cases dot b x <;>
    cases dot a (chi hn y) <;> cases dot b y <;> rfl
  rw [sumVec_congr hexp, sumVec_comm] at hsum_eq
  let yOf (x : Vec n) : Vec n := Classical.choose (chi_surjective hn hodd (vadd (chi hn x) c))
  have hyOf : ∀ x, chi hn (yOf x) = vadd (chi hn x) c :=
    fun x => Classical.choose_spec (chi_surjective hn hodd (vadd (chi hn x) c))
  have hinner : ∀ x,
      sumVec n (fun a => sumVec n (fun y =>
        sign (dot a (vadd c (vadd (chi hn x) (chi hn y)))) * sign (dot b (vadd x y)))) =
      (2 : Int) ^ n * sign (dot b (vadd x (yOf x))) := by
    intro x
    rw [sumVec_comm, sumVec_single (yOf x)]
    · rw [sumVec_mul_right, sumVec_char_orthog]
      have hz : vadd c (vadd (chi hn x) (chi hn (yOf x))) = vzero := by
        rw [hyOf x]
        funext i; simp only [vadd, vzero]
        cases c i <;> cases chi hn x i <;> rfl
      simp [hz]
    · intro y hy
      rw [sumVec_mul_right, sumVec_char_orthog]
      have hne : vadd c (vadd (chi hn x) (chi hn y)) ≠ vzero := by
        intro hz
        apply hy
        apply chi_injective hn hodd
        rw [hyOf x]
        funext i
        have hi := congrFun hz i
        simp only [vadd, vzero] at hi ⊢
        cases hc_i : c i <;> cases hx_i : chi hn x i <;> cases hy_i : chi hn y i <;>
        simp_all
      simp [hne]
  rw [sumVec_congr hinner, sumVec_mul_left] at hsum_eq
  have hpos := two_pow_pos n
  have hsum_sign : sumVec n (fun x => sign (dot b (vadd x (yOf x)))) = (2 : Int) ^ n := by
    have hmul : (2 : Int) ^ n *
        (sumVec n (fun x => sign (dot b (vadd x (yOf x)))) - (2 : Int) ^ n) = 0 := by
      rw [Int.mul_sub, hsum_eq]; omega
    rcases Int.mul_eq_zero.mp hmul with h0 | h1
    · omega
    · omega
  have hdiff_zero : sumVec n (fun x => 1 - sign (dot b (vadd x (yOf x)))) = 0 := by
    rw [sumVec_sub, sumVec_const, hsum_sign]; simp
  have hdiff_nonneg : ∀ x, 0 ≤ 1 - sign (dot b (vadd x (yOf x))) := by
    intro x; unfold sign; split <;> omega
  have hall1 := sumVec_eq_zero_of_nonneg hdiff_nonneg hdiff_zero
  intro x u hxu
  have hy_eq : vadd x u = yOf x := by
    apply chi_injective hn hodd
    rw [hyOf x]
    funext i
    have hi := congrFun hxu i
    simp only [vadd] at hi ⊢
    cases h1 : chi hn (vadd x u) i <;> cases h2 : chi hn x i <;> cases h3 : c i <;>
    simp_all
  have h1 := hall1 x
  rw [← hy_eq, ← vadd_assoc, vadd_self, vadd_comm, vadd_vzero] at h1
  cases hbu : dot b u
  · rfl
  · simp [hbu, sign] at h1

/-! ### Section 6: The 4-Rule R_1(c) Spanning Proof for All Odd n ≥ 3 -/

theorem chi_diff_eq {n : Nat} (hn : 0 < n) (x u : Vec n) (i : Fin n) :
    vadd (chi hn (vadd x u)) (chi hn x) i =
      xor (xor (u i) (xor (u (shift hn i 2)) (u (shift hn i 1) && u (shift hn i 2))))
          (xor (u (shift hn i 2) && x (shift hn i 1))
               (u (shift hn i 1) && x (shift hn i 2))) := by
  simp only [vadd, chi]
  cases x i <;> cases u i <;>
  cases x (shift hn i 1) <;> cases u (shift hn i 1) <;>
  cases x (shift hn i 2) <;> cases u (shift hn i 2) <;> rfl

-- Rule (D): If xorFin c = true (wt(c) odd), then vone ∈ U_c
theorem rule_D {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1) (c : Vec n)
    (hwt : xorFin c = true) :
    ∃ x : Vec n, vadd (chi hn (vadd x vone)) (chi hn x) = c := by
  let x : Vec n := fun j =>
    xorRange (fun k => if hk : k < n then xor (c (prev1 hn ⟨k, hk⟩)) true else false) j.val
  refine ⟨x, ?_⟩
  funext i
  rw [chi_diff_eq]
  have h1 : ∀ k (hk : k + 1 < n),
      xor (x ⟨k, by omega⟩) (x ⟨k + 1, hk⟩) = xor (c (prev1 hn ⟨k, by omega⟩)) true := by
    intro k hk
    simp only [x, xorRange, dif_pos (show k < n by omega)]
    cases xorRange (fun m => if hm : m < n then xor (c (prev1 hn ⟨m, hm⟩)) true else false) k <;>
    cases c (prev1 hn ⟨k, by omega⟩) <;> rfl
  have hwrap : xor (x ⟨n - 1, by omega⟩) (x ⟨0, hn⟩) = xor (c (prev1 hn ⟨n - 1, by omega⟩)) true := by
    have hx0 : x ⟨0, hn⟩ = false := rfl
    rw [hx0, Bool.xor_false]
    have htotal : xorRange (fun k => if hk : k < n then xor (c (prev1 hn ⟨k, hk⟩)) true else false) n = false := by
      rw [← xorFin_eq_xorRange (fun j : Fin n => xor (c (prev1 hn j)) true)]
      rw [xorFin_xor, xorFin_const_true]
      have hsh : xorFin (fun j : Fin n => c (prev1 hn j)) = xorFin c := by
        rw [← xorFin_shift hn 1 (fun j => c (prev1 hn j))]
        congr 1; funext j; rw [prev1_shift]
      rw [hsh, hwt, hodd]; rfl
    have hn1 : n = (n - 1) + 1 := by omega
    have hstep := congrArg (xorRange (fun k => if hk : k < n then xor (c (prev1 hn ⟨k, hk⟩)) true else false)) hn1
    rw [hstep] at htotal
    simp only [xorRange, dif_pos (show n - 1 < n by omega)] at htotal
    have hval : xor (x ⟨n - 1, by omega⟩) (xor (c (prev1 hn ⟨n - 1, by omega⟩)) true) = false := htotal
    revert hval
    cases x ⟨n - 1, by omega⟩ <;> cases c (prev1 hn ⟨n - 1, by omega⟩) <;> decide
  have hpair : xor (x (shift hn i 1)) (x (shift hn i 2)) = xor (c i) true := by
    let p := shift hn i 1
    have hp2 : shift hn i 2 = shift hn p 1 := by rw [shift_add]
    have hci : prev1 hn p = i := prev1_shift hn i
    change xor (x p) (x (shift hn i 2)) = xor (c i) true
    rw [hp2, ← hci]
    by_cases hlt : p.val + 1 < n
    · have hs : shift hn p 1 = ⟨p.val + 1, hlt⟩ := by
        apply Fin.ext; simp [shift, Nat.mod_eq_of_lt hlt]
      rw [hs]; exact h1 p.val hlt
    · have hpv : p.val = n - 1 := by have := p.isLt; omega
      have hpeq : p = ⟨n - 1, by omega⟩ := Fin.ext hpv
      have hs : shift hn ⟨n - 1, by omega⟩ 1 = ⟨0, hn⟩ := by
        apply Fin.ext; simp only [shift]
        rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [hpeq, hs]; exact hwrap
  simp only [vone, Bool.true_and]
  rw [hpair]
  cases c i <;> rfl

def pathVal {n : Nat} (hn : 0 < n) (start : Fin n) (rhs : Fin n → Bool) (j : Fin n) : Bool :=
  let r := (j.val + n - start.val) % n
  xorRange (fun t => rhs (shift hn start t)) r

theorem pathVal_step {n : Nat} (hn : 0 < n) (start : Fin n) (rhs : Fin n → Bool)
    (t : Nat) (ht : t + 1 < n) :
    xor (pathVal hn start rhs (shift hn start t))
        (pathVal hn start rhs (shift hn start (t + 1))) = rhs (shift hn start t) := by
  have hr : ∀ s, s < n → ((shift hn start s).val + n - start.val) % n = s := by
    intro s hs
    simp only [shift]
    have h1 : (start.val + s) % n + n - start.val = (start.val + s) % n + (n - start.val) := by
      have := start.isLt; omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have := start.isLt
    rw [show start.val + s + (n - start.val) = s + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  simp only [pathVal, hr t (by omega), hr (t + 1) ht, xorRange]
  cases xorRange (fun k => rhs (shift hn start k)) t <;> cases rhs (shift hn start t) <;> rfl

-- Rule (A): For n >= 3, if c (prev2 j) ≠ c (prev1 j), then vadd vone (vunit j) ∈ U_c
theorem rule_A {n : Nat} (hn : 3 ≤ n) (c : Vec n) (j : Fin n)
    (hne : c (prev2 (by omega) j) ≠ c (prev1 (by omega) j)) :
    ∃ x : Vec n, vadd (chi (by omega) (vadd x (vadd vone (vunit j)))) (chi (by omega) x) = c := by
  have hn0 : 0 < n := by omega
  let u : Vec n := vadd vone (vunit j)
  let start : Fin n := shift hn0 j 1
  let rhs : Fin n → Bool := fun p => xor (c (prev1 hn0 p)) (u (prev1 hn0 p))
  let x : Vec n := fun k =>
    if k = j then c (prev1 hn0 j) else pathVal hn0 start rhs k
  refine ⟨x, ?_⟩
  funext i
  rw [chi_diff_eq]
  change xor (xor (u i) (xor (u (shift hn0 i 2)) (u (shift hn0 i 1) && u (shift hn0 i 2))))
             (xor (u (shift hn0 i 2) && x (shift hn0 i 1))
                  (u (shift hn0 i 1) && x (shift hn0 i 2))) = c i
  have hu : ∀ k, u k = !decide (k = j) := by
    intro k; simp [u, vadd, vone, vunit]
  by_cases h1 : shift hn0 i 1 = j
  · have hi : i = prev1 hn0 j := by rw [← h1, prev1_shift]
    have hi2 : shift hn0 i 2 ≠ j := by
      intro h; rw [hi] at h
      have h2 : shift hn0 (prev1 hn0 j) 2 = shift hn0 j 1 := by
        rw [show (2 : Nat) = 1 + 1 by rfl, ← shift_add, shift_prev1]
      rw [h2] at h
      exact shift_ne_self hn0 j (by omega) (by omega) h
    have hi0 : i ≠ j := by
      intro h; rw [h] at h1
      exact shift_ne_self hn0 j (by omega) (by omega) h1
    have hu0 : u i = true := by rw [hu]; simp [hi0]
    have hu1 : u (shift hn0 i 1) = false := by rw [hu]; simp [h1]
    have hu2 : u (shift hn0 i 2) = true := by rw [hu]; simp [hi2]
    have hx1 : x (shift hn0 i 1) = c (prev1 hn0 j) := by simp [x, h1]
    rw [hu0, hu1, hu2, hx1, hi]
    cases c (prev1 hn0 j) <;> rfl
  · by_cases h2 : shift hn0 i 2 = j
    · have hi : i = prev2 hn0 j := by rw [← h2, prev2_shift]
      have hi0 : i ≠ j := by
        intro h; rw [h] at h2
        exact shift_ne_self hn0 j (by omega) (by omega) h2
      have hu0 : u i = true := by rw [hu]; simp [hi0]
      have hu1 : u (shift hn0 i 1) = true := by rw [hu]; simp [h1]
      have hu2 : u (shift hn0 i 2) = false := by rw [hu]; simp [h2]
      have hx2 : x (shift hn0 i 2) = c (prev1 hn0 j) := by simp [x, h2]
      rw [hu0, hu1, hu2, hx2, hi]
      cases hcp2 : c (prev2 hn0 j) <;> cases hcp1 : c (prev1 hn0 j) <;> simp_all
    · have hu1 : u (shift hn0 i 1) = true := by rw [hu]; simp [h1]
      have hu2 : u (shift hn0 i 2) = true := by rw [hu]; simp [h2]
      have hp_eq : xor (x (shift hn0 i 1)) (x (shift hn0 i 2)) = xor (c i) (u i) := by
        simp only [x, h1, h2, ite_false]
        let p := shift hn0 i 1
        let t := (p.val + n - start.val) % n
        have ht_lt : t < n := Nat.mod_lt _ hn0
        have hshift_t : shift hn0 start t = p := by
          apply Fin.ext; simp only [shift, t]
          have hst := start.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show start.val + (p.val + n - start.val) = p.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
        have ht_ne : t ≠ n - 1 := by
          intro htn
          apply h1
          change p = j
          rw [← hshift_t, htn]
          apply Fin.ext; simp only [shift, start]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have := j.isLt
          rw [show j.val + 1 + (n - 1) = j.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have ht1 : t + 1 < n := by omega
        have hstep := pathVal_step hn0 start rhs t ht1
        have hshift_t1 : shift hn0 start (t + 1) = shift hn0 i 2 := by
          rw [← shift_add, hshift_t]; exact shift_add hn0 i 1 1
        rw [hshift_t, hshift_t1] at hstep
        change xor (pathVal hn0 start rhs p) (pathVal hn0 start rhs (shift hn0 i 2)) = xor (c i) (u i)
        rw [hstep]
        simp only [rhs, p, prev1_shift]
      rw [hu1, hu2]
      simp only [Bool.true_and]
      rw [hp_eq]
      cases u i <;> cases c i <;> rfl

-- Define z(m, L) = 1 + sum_{t=1}^L e_{m+t} (zeros on {m+1, ..., m+L} for 2 <= L <= n-1)
def zVec {n : Nat} (_hn : 0 < n) (m : Fin n) (L : Nat) : Vec n :=
  fun k => decide (L < (k.val + n - m.val) % n ∨ (k.val + n - m.val) % n = 0)

theorem zVec_shift {n : Nat} (hn : 0 < n) (m : Fin n) (L t : Nat) (ht : t < n) :
    zVec hn m L (shift hn m t) = decide (L < t ∨ t = 0) := by
  have hmod : ((shift hn m t).val + n - m.val) % n = t := by
    simp only [shift]
    have hm := m.isLt
    have h1 : (m.val + t) % n + n - m.val = (m.val + t) % n + (n - m.val) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show m.val + t + (n - m.val) = t + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  unfold zVec
  simp only [hmod]

-- Rule (BC): For n >= 3, 2 <= L <= n-1, if c m = true and ∀ t, 1 <= t <= L-2 -> c (m+t) = false,
-- then zVec hn m L ∈ U_c!
theorem rule_BC {n : Nat} (hn : 3 ≤ n) (c : Vec n) (m : Fin n) (L : Nat)
    (hL2 : 2 ≤ L) (hLn : L ≤ n - 1)
    (hcm : c m = true)
    (hc0 : ∀ t, 1 ≤ t → t + 2 ≤ L → c (shift (by omega) m t) = false) :
    ∃ x : Vec n, vadd (chi (by omega) (vadd x (zVec (by omega) m L))) (chi (by omega) x) = c := by
  have hn0 : 0 < n := by omega
  let u := zVec hn0 m L
  let start := shift hn0 m (L + 1)
  let rhs : Fin n → Bool := fun p => xor (c (prev1 hn0 p)) (u (prev1 hn0 p))
  let x : Vec n := fun k =>
    let r := (k.val + n - m.val) % n
    if r = 1 then xor (c (prev1 hn0 m)) (u (prev1 hn0 m))
    else if r = L then xor (c (shift hn0 m (L - 1))) true
    else pathVal hn0 start rhs k
  refine ⟨x, ?_⟩
  funext i
  rw [chi_diff_eq]
  change xor (xor (u i) (xor (u (shift hn0 i 2)) (u (shift hn0 i 1) && u (shift hn0 i 2))))
             (xor (u (shift hn0 i 2) && x (shift hn0 i 1))
                  (u (shift hn0 i 1) && x (shift hn0 i 2))) = c i
  let r := (i.val + n - m.val) % n
  have hr_lt : r < n := Nat.mod_lt _ hn0
  have hi_eq : i = shift hn0 m r := by
    apply Fin.ext; simp only [shift, r]
    have hm := m.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show m.val + (i.val + n - m.val) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hrmod : ∀ s (hs : s < n), ((shift hn0 m s).val + n - m.val) % n = s := by
    intro s hs; simp only [shift]
    have hm := m.isLt
    have h1 : (m.val + s) % n + n - m.val = (m.val + s) % n + (n - m.val) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show m.val + s + (n - m.val) = s + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  have hu_shift : ∀ s (hs : s < n), u (shift hn0 m s) = decide (L < s ∨ s = 0) :=
    fun s hs => zVec_shift hn0 m L s hs
  rw [hi_eq, shift_add, shift_add]
  by_cases hr0 : r = 0
  · rw [hr0, Nat.zero_add, Nat.zero_add, shift_zero]
    have hu0 : u m = true := by simpa [shift_zero] using hu_shift 0 hn0
    have hu1 : u (shift hn0 m 1) = false := by rw [hu_shift 1 (by omega)]; simp; omega
    have hu2 : u (shift hn0 m 2) = false := by rw [hu_shift 2 (by omega)]; simp; omega
    rw [hu0, hu1, hu2, hcm]; rfl
  · by_cases hr_zero : r + 2 ≤ L
    · have hu0 : u (shift hn0 m r) = false := by rw [hu_shift r hr_lt]; simp; omega
      have hu1 : u (shift hn0 m (r + 1)) = false := by rw [hu_shift (r + 1) (by omega)]; simp; omega
      have hu2 : u (shift hn0 m (r + 2)) = false := by rw [hu_shift (r + 2) (by omega)]; simp; omega
      rw [hu0, hu1, hu2, hc0 r (by omega) hr_zero]; rfl
    · by_cases hrL1 : r = L - 1
      · have hu0 : u (shift hn0 m r) = false := by rw [hu_shift r hr_lt]; simp; omega
        have hu1 : u (shift hn0 m (r + 1)) = false := by rw [hu_shift (r + 1) (by omega)]; simp; omega
        have hu2 : u (shift hn0 m (r + 2)) = true := by
          by_cases hLmax : L + 1 < n
          · rw [show r + 2 = L + 1 by omega, hu_shift (L + 1) hLmax]; simp
          · rw [show r + 2 = n by omega, shift_n]
            simpa [shift_zero] using hu_shift 0 hn0
        have hx1 : x (shift hn0 m (r + 1)) = xor (c (shift hn0 m (L - 1))) true := by
          dsimp only [x]
          rw [hrmod (r + 1) (by omega), show r + 1 = L by omega]
          have hLne1 : L ≠ 1 := by omega
          simp [hLne1]
        rw [hu0, hu1, hu2, hx1, hrL1]
        cases c (shift hn0 m (L - 1)) <;> rfl
      · by_cases hrn1 : r = n - 1
        · have him : shift hn0 m r = prev1 hn0 m := by
            apply Fin.ext; simp only [shift, prev1, hrn1]
            have hm := m.isLt; congr 1; omega
          have hi1 : shift hn0 m (r + 1) = m := by
            rw [hrn1, show n - 1 + 1 = n by omega, shift_n]
          have hi2 : shift hn0 m (r + 2) = shift hn0 m 1 := by
            rw [hrn1, show n - 1 + 2 = n + 1 by omega, ← shift_add, shift_n]
          have hu1 : u m = true := by simpa [shift_zero] using hu_shift 0 hn0
          have hu2 : u (shift hn0 m 1) = false := by rw [hu_shift 1 (by omega)]; simp; omega
          have hx2 : x (shift hn0 m 1) = xor (c (prev1 hn0 m)) (u (prev1 hn0 m)) := by
            dsimp only [x]; rw [hrmod 1 (by omega)]; simp
          rw [him, hi1, hi2, hu1, hu2, hx2]
          cases c (prev1 hn0 m) <;> cases u (prev1 hn0 m) <;> rfl
        · have hr_geL : L ≤ r := by omega
          have hr_le : r ≤ n - 2 := by omega
          have hu1 : u (shift hn0 m (r + 1)) = true := by
            rw [hu_shift (r + 1) (by omega)]; simp; omega
          have hu2 : u (shift hn0 m (r + 2)) = true := by
            by_cases hlt : r + 2 < n
            · rw [hu_shift (r + 2) hlt]; simp; omega
            · rw [show r + 2 = n by omega, shift_n]
              simpa [shift_zero] using hu_shift 0 hn0
          have hx1 : x (shift hn0 m (r + 1)) = pathVal hn0 start rhs (shift hn0 m (r + 1)) := by
            dsimp only [x]; rw [hrmod (r + 1) (by omega)]
            have hne1 : r + 1 ≠ 1 := by omega
            have hneL : r + 1 ≠ L := by omega
            simp only [hne1, hneL, ite_false]
          have hx2 : x (shift hn0 m (r + 2)) = pathVal hn0 start rhs (shift hn0 m (r + 2)) := by
            by_cases hlt : r + 2 < n
            · dsimp only [x]; rw [hrmod (r + 2) hlt]
              have hne1 : r + 2 ≠ 1 := by omega
              have hneL : r + 2 ≠ L := by omega
              simp [hne1, hneL]
            · rw [show r + 2 = n by omega, shift_n]
              have h0 : ((m.val + n - m.val) % n) = 0 := by
                have := m.isLt
                rw [show m.val + n - m.val = n by omega, Nat.mod_self]
              dsimp only [x]; rw [h0]
              have hne1 : (0 : Nat) ≠ 1 := by omega
              have hneL : (0 : Nat) ≠ L := by omega
              simp [hne1, hneL]
          let t := r - L
          have ht1 : t + 1 < n := by omega
          have hst : shift hn0 start t = shift hn0 m (r + 1) := by
            simp only [start, shift_add]; congr 1; omega
          have hst1 : shift hn0 start (t + 1) = shift hn0 m (r + 2) := by
            simp only [start, shift_add]; congr 1; omega
          have hstep := pathVal_step hn0 start rhs t ht1
          rw [hst, hst1] at hstep
          have hrhs : rhs (shift hn0 m (r + 1)) = xor (c (shift hn0 m r)) (u (shift hn0 m r)) := by
            simp only [rhs]
            have hp : prev1 hn0 (shift hn0 m (r + 1)) = shift hn0 m r := by
              rw [← shift_add, prev1_shift]
            rw [hp]
          rw [hu1, hu2, hx1, hx2]
          simp only [Bool.true_and]
          rw [hstep, hrhs]
          cases u (shift hn0 m r) <;> cases c (shift hn0 m r) <;> rfl

theorem dot_zVec_diff {n : Nat} (hn : 0 < n) (b : Vec n) (m : Fin n) (L : Nat)
    (hL1 : 1 ≤ L) (hLn : L < n) :
    xor (dot b (zVec hn m L)) (dot b (zVec hn m (L - 1))) = b (shift hn m L) := by
  rw [← dot_vadd_right, ← dot_vunit b (shift hn m L)]
  congr 1; funext k
  let r := (k.val + n - m.val) % n
  have hr_lt : r < n := Nat.mod_lt _ hn
  have hk_eq : k = shift hn m r := by
    apply Fin.ext; simp only [shift, r]
    have hm := m.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show m.val + (k.val + n - m.val) = k.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  rw [hk_eq]
  simp only [vadd, vunit, zVec_shift hn m L r hr_lt, zVec_shift hn m (L - 1) r hr_lt]
  by_cases hrL : r = L
  · rw [hrL]
    have hL0 : L ≠ 0 := by omega
    have hL1 : L - 1 < L := by omega
    simp [hL0, hL1]
  · have hne : shift hn m r ≠ shift hn m L := by
      intro h; exact hrL ((shift_eq_iff hn m hr_lt hLn).mp h)
    simp only [hne, decide_false]
    have hiff : (L < r ∨ r = 0) ↔ (L - 1 < r ∨ r = 0) := by omega
    by_cases hcond : L < r ∨ r = 0
    · have hcond2 := hiff.mp hcond
      simp [hcond, hcond2]
    · have hcond2 : ¬ (L - 1 < r ∨ r = 0) := fun h => hcond (hiff.mpr h)
      simp [hcond, hcond2]

theorem dot_zVec_two {n : Nat} (hn : 3 ≤ n) (b : Vec n) (m : Fin n) :
    dot b (zVec (by omega) m 2) =
      xor (dot b vone) (xor (b (shift (by omega) m 1)) (b (shift (by omega) m 2))) := by
  have hn0 : 0 < n := by omega
  rw [← dot_vunit b (shift hn0 m 1), ← dot_vunit b (shift hn0 m 2),
      ← dot_vadd_right, ← dot_vadd_right]
  congr 1; funext k
  let r := (k.val + n - m.val) % n
  have hr_lt : r < n := Nat.mod_lt _ hn0
  have hk_eq : k = shift hn0 m r := by
    apply Fin.ext; simp only [shift, r]
    have hm := m.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show m.val + (k.val + n - m.val) = k.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  rw [hk_eq]
  simp only [vadd, vone, vunit, zVec_shift hn0 m 2 r hr_lt]
  by_cases hr1 : r = 1
  · rw [hr1]
    have h12 : shift hn0 m 1 ≠ shift hn0 m 2 := by
      intro h; have := (shift_eq_iff hn0 m (by omega) (by omega)).mp h; omega
    simp [h12]
  · by_cases hr2 : r = 2
    · rw [hr2]
      have h21 : shift hn0 m 2 ≠ shift hn0 m 1 := by
        intro h; have := (shift_eq_iff hn0 m (by omega) (by omega)).mp h; omega
      simp [h21]
    · have hcond : 2 < r ∨ r = 0 := by omega
      have hne1 : shift hn0 m r ≠ shift hn0 m 1 := by
        intro h; exact hr1 ((shift_eq_iff hn0 m hr_lt (by omega)).mp h)
      have hne2 : shift hn0 m r ≠ shift hn0 m 2 := by
        intro h; exact hr2 ((shift_eq_iff hn0 m hr_lt (by omega)).mp h)
      simp [hcond, hne1, hne2]

theorem exists_min_shift {n : Nat} (hn : 0 < n) (P : Fin n → Bool) (start : Fin n)
    (hex : ∃ i, P i = true) :
    ∃ k : Nat, k < n ∧ P (shift hn start k) = true ∧
      ∀ t < k, P (shift hn start t) = false := by
  have hexk : ∃ k : Nat, k < n ∧ P (shift hn start k) = true := by
    obtain ⟨i, hi⟩ := hex
    refine ⟨(i.val + n - start.val) % n, Nat.mod_lt _ hn, ?_⟩
    have hst := start.isLt
    have heq : shift hn start ((i.val + n - start.val) % n) = i := by
      apply Fin.ext; simp only [shift]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show start.val + (i.val + n - start.val) = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact hi
  suffices ∀ m, (∃ k ≤ m, k < n ∧ P (shift hn start k) = true) →
      ∃ k < n, P (shift hn start k) = true ∧ ∀ t < k, P (shift hn start t) = false by
    obtain ⟨k, hkn, hpk⟩ := hexk
    exact this k ⟨k, Nat.le_refl k, hkn, hpk⟩
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hk0, hkn, hpk⟩
    have hk : k = 0 := by omega
    subst hk
    exact ⟨0, hkn, hpk, fun t ht => by omega⟩
  | succ m ih =>
    rintro ⟨k, hkm, hkn, hpk⟩
    by_cases hex' : ∃ k' ≤ m, k' < n ∧ P (shift hn start k') = true
    · exact ih hex'
    · refine ⟨k, hkn, hpk, ?_⟩
      intro t ht
      have htm : t ≤ m := by omega
      have htn : t < n := by omega
      cases hp : P (shift hn start t)
      · rfl
      · exfalso; exact hex' ⟨t, htm, htn, hp⟩

theorem xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem xor_eq_iff (a b c : Bool) : xor a b = c ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Core Spanning Theorem: For all odd n >= 3 and nonzero c, if b ⊥ U_c then b = 0. -/
theorem orthog_Uc_implies_zero {n : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (b c : Vec n) (hc : c ≠ vzero)
    (horth : ∀ x u : Vec n, vadd (chi (by omega) (vadd x u)) (chi (by omega) x) = c → dot b u = false) :
    b = vzero := by
  have hn0 : 0 < n := by omega
  let s := dot b vone
  have hD : xorFin c = true → s = false := by
    intro hwt
    obtain ⟨x, hx⟩ := rule_D hn0 hodd c hwt
    exact horth x vone hx
  have hA : ∀ j : Fin n, c (prev2 hn0 j) ≠ c (prev1 hn0 j) → b j = s := by
    intro j hne
    obtain ⟨x, hx⟩ := rule_A hn c j hne
    have h0 := horth x (vadd vone (vunit j)) hx
    rw [dot_vadd_right, dot_vunit] at h0
    exact ((xor_eq_false_iff s (b j)).mp h0).symm
  have hB : ∀ m : Fin n, c m = true → xor (b (shift hn0 m 1)) (b (shift hn0 m 2)) = s := by
    intro m hcm
    obtain ⟨x, hx⟩ := rule_BC hn c m 2 (by omega) (by omega) hcm (fun t h1 h2 => by omega)
    have h0 := horth x (zVec hn0 m 2) hx
    rw [dot_zVec_two hn b m] at h0
    exact ((xor_eq_false_iff s (xor (b (shift hn0 m 1)) (b (shift hn0 m 2)))).mp h0).symm
  have hC : ∀ (m : Fin n) (L : Nat), 3 ≤ L → L ≤ n - 1 → c m = true →
      (∀ t, 1 ≤ t → t + 2 ≤ L → c (shift hn0 m t) = false) →
      b (shift hn0 m L) = false := by
    intro m L hL3 hLn hcm hc0
    obtain ⟨x1, hx1⟩ := rule_BC hn c m L (by omega) hLn hcm hc0
    obtain ⟨x2, hx2⟩ := rule_BC hn c m (L - 1) (by omega) (by omega) hcm
      (fun t h1 h2 => hc0 t h1 (by omega))
    have h1 := horth x1 (zVec hn0 m L) hx1
    have h2 := horth x2 (zVec hn0 m (L - 1)) hx2
    have hd := dot_zVec_diff hn0 b m L (by omega) (by omega)
    rw [h1, h2] at hd
    exact hd.symm
  -- Case 1: c = vone
  by_cases hc1 : c = vone
  · have hwt : xorFin c = true := by
      rw [hc1, show vone = fun _ : Fin n => true from rfl, xorFin_const_true, hodd]; rfl
    have hs0 : s = false := hD hwt
    have hconst : ∀ j : Fin n, b (shift hn0 j 1) = b j := by
      intro j
      have h := hB (prev1 hn0 j) (by rw [hc1]; rfl)
      rw [shift_prev1, show shift hn0 (prev1 hn0 j) 2 = shift hn0 j 1 by
            rw [show (2 : Nat) = 1 + 1 by rfl, ← shift_add, shift_prev1], hs0] at h
      exact ((xor_eq_false_iff (b j) (b (shift hn0 j 1))).mp h).symm
    have hall_eq : ∀ j : Fin n, b j = b ⟨0, hn0⟩ := by
      have hiter : ∀ k : Nat, b (shift hn0 ⟨0, hn0⟩ k) = b ⟨0, hn0⟩ := by
        intro k
        induction k with
        | zero => simp [shift_zero]
        | succ k ih => rw [← shift_add, hconst, ih]
      intro j
      have hj : shift hn0 ⟨0, hn0⟩ j.val = j := by
        apply Fin.ext; simp [shift, Nat.mod_eq_of_lt j.isLt]
      rw [← hj]; exact hiter j.val
    have hsum : xorFin b = b ⟨0, hn0⟩ := by
      have hb : b = fun _ : Fin n => b ⟨0, hn0⟩ := funext hall_eq
      conv => lhs; rw [hb]
      cases b ⟨0, hn0⟩
      · exact xorFin_false
      · rw [xorFin_const_true]; simp [hodd]
    have hb0 : b ⟨0, hn0⟩ = false := by
      rw [← hsum, ← dot_vone]; exact hs0
    funext j; rw [hall_eq j, hb0]; rfl
  · -- Case 2: c ≠ vzero and c ≠ vone
    have hex1 : ∃ i, c i = true :=
      Classical.byContradiction fun h => by
        apply hc; funext i
        cases hci : c i
        · rfl
        · exfalso; exact h ⟨i, hci⟩
    have hex0 : ∃ i, c i = false :=
      Classical.byContradiction fun h => by
        apply hc1; funext i
        cases hci : c i
        · exfalso; exact h ⟨i, hci⟩
        · rfl
    -- Step 1: Prove s = false!
    have hs0 : s = false :=
      Classical.byContradiction fun hs1 => by
        have hst : s = true := by cases h : s <;> simp_all
        obtain ⟨i1, hi1⟩ := hex1
        obtain ⟨k0, hk0n, hk0f, hk0min⟩ := exists_min_shift hn0 (fun i => !c i) i1 (by
          obtain ⟨i0, hi0⟩ := hex0; exact ⟨i0, by simp [hi0]⟩)
        have hk0pos : 0 < k0 :=
          Classical.byContradiction fun h0 => by
            have hk00 : k0 = 0 := by omega
            rw [hk00, shift_zero, hi1] at hk0f
            exact Bool.noConfusion hk0f
        let m' := shift hn0 i1 (k0 - 1)
        have hcm' : c m' = true := by
          have h := hk0min (k0 - 1) (by omega)
          cases hc' : c (shift hn0 i1 (k0 - 1)) <;> simp_all
        have hcm'1 : c (shift hn0 m' 1) = false := by
          have h : shift hn0 m' 1 = shift hn0 i1 k0 := by
            simp only [m', shift_add]; congr 1; omega
          rw [h]; cases hc' : c (shift hn0 i1 k0) <;> simp_all
        obtain ⟨q1, hq1n, hq1t, hq1min⟩ := exists_min_shift hn0 c (shift hn0 m' 1) ⟨i1, hi1⟩
        have hq1pos : 0 < q1 :=
          Classical.byContradiction fun h0 => by
            have hq0 : q1 = 0 := by omega
            rw [hq0, shift_zero, hcm'1] at hq1t
            exact Bool.noConfusion hq1t
        have hrun0 : ∀ t, 1 ≤ t → t ≤ q1 → c (shift hn0 m' t) = false := by
          intro t ht1 htq
          have h := hq1min (t - 1) (by omega)
          rw [shift_add, show 1 + (t - 1) = t by omega] at h; exact h
        have hrun1 : c (shift hn0 m' (q1 + 1)) = true := by
          rw [shift_add, Nat.add_comm] at hq1t; exact hq1t
        have hq1_le : q1 ≤ n - 2 :=
          Classical.byContradiction fun hgt => by
            have hqeq : q1 = n - 1 := by omega
            have hce : c = vunit m' := by
              funext k
              let r := (k.val + n - m'.val) % n
              have hrlt : r < n := Nat.mod_lt _ hn0
              have hkeq : k = shift hn0 m' r := by
                apply Fin.ext; simp only [shift, r]
                have hm := m'.isLt
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show m'.val + (k.val + n - m'.val) = k.val + n by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
              rw [hkeq]
              by_cases hr0 : r = 0
              · rw [hr0, shift_zero, hcm']; simp [vunit]
              · have hne : shift hn0 m' r ≠ m' := shift_ne_self hn0 m' (by omega) hrlt
                simp [vunit, hne, hrun0 r (by omega) (by omega)]
            have hwt : xorFin c = true := by
              rw [hce, xorFin_single m']
              · simp [vunit]
              · intro i hi; simp [vunit, hi]
            have := hD hwt
            rw [hst] at this; exact Bool.noConfusion this
        by_cases h1a : q1 ≤ n - 3
        · have hb0 := hC m' (q1 + 2) (by omega) (by omega) hcm'
            (fun t ht1 ht2 => hrun0 t ht1 (by omega))
          have hb1 := hA (shift hn0 m' (q1 + 2)) (by
            have hp1 : prev1 hn0 (shift hn0 m' (q1 + 2)) = shift hn0 m' (q1 + 1) := by
              rw [show q1 + 2 = (q1 + 1) + 1 by omega, ← shift_add, prev1_shift]
            have hp2 : prev2 hn0 (shift hn0 m' (q1 + 2)) = shift hn0 m' q1 := by
              rw [← shift_add, prev2_shift]
            rw [hp1, hp2, hrun1, hrun0 q1 hq1pos (Nat.le_refl q1)]
            decide)
          rw [hb0, hst] at hb1
          exact Bool.noConfusion hb1
        · have hqeq : q1 = n - 2 := by omega
          have hcm'p1 : c (prev1 hn0 m') = true := by
            have : shift hn0 m' (q1 + 1) = prev1 hn0 m' := by
              apply Fin.ext; simp only [shift, prev1, hqeq]
              have := m'.isLt; congr 1; omega
            rw [← this]; exact hrun1
          have hcm'p2 : c (prev2 hn0 m') = false := by
            have : shift hn0 m' q1 = prev2 hn0 m' := by
              apply Fin.ext; simp only [shift, prev2, hqeq]
              have := m'.isLt
              rw [show m'.val + (n - 2) = m'.val + n - 2 by omega]
              have : (m'.val + n - 2 + n) % n = (m'.val + 2 * n - 2) % n := by
                congr 1; omega
              rw [← Nat.add_mod_right (m'.val + n - 2) n, this]
            rw [← this]; exact hrun0 q1 hq1pos (Nat.le_refl q1)
          have hbm' : b m' = true := by
            have := hA m' (by rw [hcm'p2, hcm'p1]; decide)
            rw [hst] at this; exact this
          have hbm'1 : b (shift hn0 m' 1) = false := by
            have h := hB (prev1 hn0 m') hcm'p1
            rw [shift_prev1, show shift hn0 (prev1 hn0 m') 2 = shift hn0 m' 1 by
                  rw [show (2 : Nat) = 1 + 1 by rfl, ← shift_add, shift_prev1], hbm', hst] at h
            exact (xor_eq_iff true (b (shift hn0 m' 1)) true).mp h
          have hbm'2 : b (shift hn0 m' 2) = true := by
            have h := hB m' hcm'
            rw [hbm'1, hst] at h
            exact (xor_eq_iff false (b (shift hn0 m' 2)) true).mp h
          have hbm'rest : ∀ t, 3 ≤ t → t < n → b (shift hn0 m' t) = false := by
            intro t ht3 htn
            exact hC m' t ht3 (by omega) hcm' (fun r hr1 hr2 => hrun0 r hr1 (by omega))
          have hb_eq : b = vadd (vunit m') (vunit (shift hn0 m' 2)) := by
            funext k
            let r := (k.val + n - m'.val) % n
            have hrlt : r < n := Nat.mod_lt _ hn0
            have hkeq : k = shift hn0 m' r := by
              apply Fin.ext; simp only [shift, r]
              have hm := m'.isLt
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show m'.val + (k.val + n - m'.val) = k.val + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
            rw [hkeq]
            by_cases hr0 : r = 0
            · rw [hr0, shift_zero]
              have h02 : m' ≠ shift hn0 m' 2 := fun h => shift_ne_self hn0 m' (by omega) (by omega) h.symm
              simp [hbm', vadd, vunit, h02]
            · by_cases hr1 : r = 1
              · rw [hr1]
                have h10 : shift hn0 m' 1 ≠ m' := shift_ne_self hn0 m' (by omega) (by omega)
                have h12 : shift hn0 m' 1 ≠ shift hn0 m' 2 := by
                  intro h; have := (shift_eq_iff hn0 m' (by omega) (by omega)).mp h; omega
                simp [hbm'1, vadd, vunit, h10, h12]
              · by_cases hr2 : r = 2
                · rw [hr2]
                  have h20 : shift hn0 m' 2 ≠ m' := shift_ne_self hn0 m' (by omega) (by omega)
                  simp [hbm'2, vadd, vunit, h20]
                · have hne0 : shift hn0 m' r ≠ m' := shift_ne_self hn0 m' (by omega) hrlt
                  have hne2 : shift hn0 m' r ≠ shift hn0 m' 2 := by
                    intro h; exact hr2 ((shift_eq_iff hn0 m' hrlt (by omega)).mp h)
                  simp [hbm'rest r (by omega) hrlt, vadd, vunit, hne0, hne2]
          have hs_calc : s = false := by
            change dot b vone = false
            rw [hb_eq, dot_vadd_left, dot_comm (vunit m'), dot_comm (vunit (shift hn0 m' 2)),
                dot_vunit, dot_vunit]
            rfl
          rw [hst] at hs_calc
          exact Bool.noConfusion hs_calc
    -- Step 2: Now s = false! Prove b j = false for all j!
    have hA0 : ∀ j : Fin n, c (prev2 hn0 j) ≠ c (prev1 hn0 j) → b j = false := by
      intro j hne; rw [hA j hne, hs0]
    have hB0 : ∀ m : Fin n, c m = true → b (shift hn0 m 1) = b (shift hn0 m 2) := by
      intro m hcm
      have h := hB m hcm
      rw [hs0] at h
      exact (xor_eq_false_iff _ _).mp h
    have hkill_c1 : ∀ k : Fin n, c (prev1 hn0 k) = true → b k = false := by
      intro k hk1
      have hex_back : ∃ t : Nat, t < n ∧ c (shift hn0 k (n - 1 - t)) = false := by
        obtain ⟨i0, hi0⟩ := hex0
        have hi0lt := i0.isLt; have hklt := k.isLt
        let t := (k.val + n - 1 - i0.val) % n
        refine ⟨t, Nat.mod_lt _ hn0, ?_⟩
        have heq : shift hn0 k (n - 1 - t) = i0 := by
          have htlt : t < n := Nat.mod_lt _ hn0
          have h1 : (k.val + (n - 1 - t) + t) % n = (k.val + (n - 1)) % n := by congr 1; omega
          have h2 : (i0.val + t) % n = (k.val + (n - 1)) % n := by
            simp only [t]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show i0.val + (k.val + n - 1 - i0.val) = k.val + (n - 1) by omega]
          exact shift_inj hn0 t (by
            apply Fin.ext; simp only [shift]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, h2])
        rw [heq]; exact hi0
      suffices ∀ t, t < n → ∀ j : Fin n, c (prev1 hn0 j) = true →
          c (shift hn0 j (n - 1 - t)) = false → b j = false by
        obtain ⟨t, htn, hct⟩ := hex_back
        exact this t htn k hk1 hct
      intro t
      induction t with
      | zero =>
        intro _ j hj1 hct
        have hp1 : shift hn0 j (n - 1 - 0) = prev1 hn0 j := by
          apply Fin.ext; simp only [shift, prev1]; congr 1; omega
        rw [hp1, hj1] at hct; exact Bool.noConfusion hct
      | succ d ih =>
        intro hdn j hj1 hct
        by_cases hprev : c (prev2 hn0 j) = false
        · exact hA0 j (by rw [hprev, hj1]; decide)
        · have hc2 : c (prev2 hn0 j) = true := by
            cases h : c (prev2 hn0 j) <;> simp_all
          have hbe : b (prev1 hn0 j) = b j := by
            have h := hB0 (prev2 hn0 j) hc2
            have hs1 : shift hn0 (prev2 hn0 j) 1 = prev1 hn0 j := by
              rw [← shift_prev1_prev1, shift_prev1]
            rw [hs1, shift_prev2] at h
            exact h
          rw [← hbe]
          apply ih (by omega) (prev1 hn0 j) (by rw [shift_prev1_prev1]; exact hc2)
          have hsh : shift hn0 (prev1 hn0 j) (n - 1 - d) = shift hn0 j (n - 1 - (d + 1)) := by
            apply Fin.ext; simp only [shift, prev1]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have := j.isLt
            rw [show j.val + n - 1 + (n - 1 - d) = (j.val + (n - 1 - (d + 1))) + n by omega,
                Nat.add_mod_right]
          rw [hsh]; exact hct
    have hkill_c01 : ∀ k : Fin n, c (prev1 hn0 k) = false → c (prev2 hn0 k) = true → b k = false :=
      fun k h1 h2 => hA0 k (by rw [h1, h2]; decide)
    funext j
    change b j = false
    by_cases h1 : c (prev1 hn0 j) = true
    · exact hkill_c1 j h1
    · have h1f : c (prev1 hn0 j) = false := by cases h : c (prev1 hn0 j) <;> simp_all
      by_cases h2 : c (prev2 hn0 j) = true
      · exact hkill_c01 j h1f h2
      · have h2f : c (prev2 hn0 j) = false := by cases h : c (prev2 hn0 j) <;> simp_all
        have hex_m : ∃ L : Nat, 3 ≤ L ∧ L ≤ n ∧ c (shift hn0 j (n - L)) = true ∧
            ∀ d, 1 ≤ d → d < L → c (shift hn0 j (n - d)) = false := by
          have hexr : ∃ r : Nat, 1 ≤ r ∧ r ≤ n ∧ c (shift hn0 j (n - r)) = true := by
            obtain ⟨m, hcm⟩ := hex1
            let r := if m = j then n else (j.val + n - m.val) % n
            have hr1 : 1 ≤ r := by
              dsimp [r]; split
              · omega
              · rename_i hne
                have hne0 : (j.val + n - m.val) % n ≠ 0 := by
                  intro h0; apply hne
                  exact (sub_mod_eq_zero_iff j m h0).symm
                omega
            have hrn : r ≤ n := by
              dsimp [r]; split
              · exact Nat.le_refl n
              · exact Nat.le_of_lt (Nat.mod_lt _ hn0)
            refine ⟨r, hr1, hrn, ?_⟩
            have heq : shift hn0 j (n - r) = m := by
              dsimp [r]; split
              · rename_i hmj; subst hmj; simp [shift_zero]
              · have hm := m.isLt; have hj := j.isLt
                have hmodlt : (j.val + n - m.val) % n < n := Nat.mod_lt _ hn0
                exact shift_inj hn0 ((j.val + n - m.val) % n) (by
                  apply Fin.ext; simp only [shift]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show j.val + (n - (j.val + n - m.val) % n) + (j.val + n - m.val) % n = j.val + n by omega,
                      Nat.add_mod_right]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show m.val + (j.val + n - m.val) = j.val + n by omega,
                      Nat.add_mod_right])
            rw [heq]; exact hcm
          suffices ∀ B, (∃ r ≤ B, 1 ≤ r ∧ r ≤ n ∧ c (shift hn0 j (n - r)) = true) →
              ∃ L, 3 ≤ L ∧ L ≤ n ∧ c (shift hn0 j (n - L)) = true ∧
                ∀ d, 1 ≤ d → d < L → c (shift hn0 j (n - d)) = false by
            obtain ⟨r, hr1, hrn, hcr⟩ := hexr
            exact this r ⟨r, Nat.le_refl r, hr1, hrn, hcr⟩
          intro B
          induction B with
          | zero => rintro ⟨r, hr0, hr1, _⟩; omega
          | succ b' ih =>
            rintro ⟨r, hrb, hr1, hrn, hcr⟩
            by_cases hex' : ∃ r' ≤ b', 1 ≤ r' ∧ r' ≤ n ∧ c (shift hn0 j (n - r')) = true
            · exact ih hex'
            · have hmin : ∀ d, 1 ≤ d → d < r → c (shift hn0 j (n - d)) = false := by
                intro d hd1 hdr
                cases hcd : c (shift hn0 j (n - d))
                · rfl
                · exfalso; exact hex' ⟨d, by omega, hd1, by omega, hcd⟩
              have hr3 : 3 ≤ r :=
                Classical.byContradiction fun hlt3 => by
                  have : r = 1 ∨ r = 2 := by omega
                  rcases this with rfl | rfl
                  · have : shift hn0 j (n - 1) = prev1 hn0 j := by
                      apply Fin.ext; simp [shift, prev1]; congr 1; omega
                    rw [this, h1f] at hcr; exact Bool.noConfusion hcr
                  · have : shift hn0 j (n - 2) = prev2 hn0 j := by
                      apply Fin.ext; simp only [shift, prev2]
                      have := j.isLt
                      rw [show j.val + (n - 2) = j.val + n - 2 by omega,
                          ← Nat.add_mod_right (j.val + n - 2) n]
                      congr 1; omega
                    rw [this, h2f] at hcr; exact Bool.noConfusion hcr
              exact ⟨r, hr3, hrn, hcr, hmin⟩
        obtain ⟨L, hL3, hLn, hcm, hmin⟩ := hex_m
        by_cases hLn1 : L ≤ n - 1
        · let m := shift hn0 j (n - L)
          have hj_eq : j = shift hn0 m L := by
            simp only [m, shift_add]
            rw [show n - L + L = n by omega, shift_n]
          rw [hj_eq]
          apply hC m L hL3 hLn1 hcm
          intro t ht1 ht2
          have heq : shift hn0 m t = shift hn0 j (n - (L - t)) := by
            simp only [m, shift_add]; congr 1; omega
          rw [heq]; exact hmin (L - t) (by omega) (by omega)
        · have hLeq : L = n := by omega
          have hcj : c j = true := by
            rw [hLeq, Nat.sub_self, shift_zero] at hcm; exact hcm
          have hc_other : ∀ k : Fin n, k ≠ j → c k = false := by
            intro k hne
            let d := (j.val + n - k.val) % n
            have hdlt : d < n := Nat.mod_lt _ hn0
            have hdpos : 1 ≤ d := by
              have hk := k.isLt; have hj := j.isLt
              have hne0 : d ≠ 0 := by
                intro h0; exact hne (sub_mod_eq_zero_iff j k h0).symm
              omega
            have hkeq : shift hn0 j (n - d) = k := by
              have hk := k.isLt; have hj := j.isLt
              exact shift_inj hn0 d (by
                apply Fin.ext; simp only [shift]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show j.val + (n - d) + d = j.val + n by omega, Nat.add_mod_right]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show k.val + (j.val + n - k.val) = j.val + n by omega, Nat.add_mod_right])
            rw [← hkeq]; exact hmin d hdpos (by omega)
          have hother_b : ∀ k : Fin n, k ≠ j → b k = false := by
            intro k hne
            let r := (k.val + n - j.val) % n
            have hrlt : r < n := Nat.mod_lt _ hn0
            have hrpos : 1 ≤ r := by
              have hk := k.isLt; have hj := j.isLt
              have hne0 : r ≠ 0 := by
                intro h0; exact hne (sub_mod_eq_zero_iff k j h0)
              omega
            have hkeq : k = shift hn0 j r := by
              apply Fin.ext; simp only [shift, r]
              have hk := k.isLt; have hj := j.isLt
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show j.val + (k.val + n - j.val) = k.val + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            rw [hkeq]
            by_cases hr1 : r = 1
            · rw [hr1]; exact hkill_c1 (shift hn0 j 1) (by rw [prev1_shift]; exact hcj)
            · by_cases hr2 : r = 2
              · rw [hr2]
                apply hkill_c01 (shift hn0 j 2)
                · rw [show prev1 hn0 (shift hn0 j 2) = shift hn0 j 1 by
                        rw [show (2 : Nat) = 1 + 1 by rfl, ← shift_add, prev1_shift]]
                  apply hc_other; exact shift_ne_self hn0 j (by omega) (by omega)
                · rw [prev2_shift]; exact hcj
              · exact hC j r (by omega) (by omega) hcj (fun t ht1 ht2 => by
                  apply hc_other; exact shift_ne_self hn0 j (by omega) (by omega))
          have hbj : b j = xorFin b := (xorFin_single j b hother_b).symm
          rw [hbj, ← dot_vone]; exact hs0

/-! ### Section 7: Main Theorem (MathOverflow #512655) -/

/--
  **Main Theorem (MathOverflow #512655).**
  For every odd integer `n ≥ 1` and every nonzero `b ∈ Z_2^n`:
  1. `Supp(b) = { a ∈ Z_2^n : W_b(a) ≠ 0 }` is nonempty;
  2. `Supp(b)` is not contained in any affine subspace of `Z_2^n` of codimension `≥ 2`
     (i.e. there do not exist linearly independent `c1, c2 ∈ Z_2^n` and `e1, e2 ∈ Z_2`
     such that `c1 · a = e1` and `c2 · a = e2` for all `a ∈ Supp(b)`).

  Equivalently, the affine hull of `Supp(b)` has dimension at least `n - 1`.
-/
theorem mathoverflow_512655 {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1)
    (b : Vec n) (hb : b ≠ vzero) :
    (∃ a : Vec n, W hn b a ≠ 0) ∧
    ¬ (∃ c1 c2 : Vec n, ∃ e1 e2 : Bool,
        c1 ≠ vzero ∧ c2 ≠ vzero ∧ c1 ≠ c2 ∧
        (∀ a : Vec n, W hn b a ≠ 0 → dot c1 a = e1 ∧ dot c2 a = e2)) := by
  refine ⟨supp_nonempty hn hodd b, ?_⟩
  rintro ⟨c1, c2, e1, e2, hc1, hc2, hne, haff⟩
  by_cases hn1 : n = 1
  · subst hn1
    apply hne
    funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi
    cases h1 : c1 ⟨0, Nat.zero_lt_one⟩
    · exfalso; apply hc1; funext j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hj, h1]; rfl
    · cases h2 : c2 ⟨0, Nat.zero_lt_one⟩
      · exfalso; apply hc2; funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hj, h2]; rfl
      · rfl
  · have hn3 : 3 ≤ n := by omega
    have hex_c : ∃ c : Vec n, c ≠ vzero ∧ ∀ a, W hn b a ≠ 0 → dot c a = false := by
      cases e1
      · exact ⟨c1, hc1, fun a ha => (haff a ha).1⟩
      · cases e2
        · exact ⟨c2, hc2, fun a ha => (haff a ha).2⟩
        · refine ⟨vadd c1 c2, ?_, ?_⟩
          · intro h; rw [vadd_eq_zero_iff] at h; exact hne h
          · intro a ha
            rw [dot_vadd_left, (haff a ha).1, (haff a ha).2]; rfl
    obtain ⟨c, hc, hvanish⟩ := hex_c
    have horth := dot_orthog_Uc hn hodd b c hvanish
    exact hb (orthog_Uc_implies_zero hn3 hodd b c hc horth)

end KeccakCyclicTrace

#print axioms KeccakCyclicTrace.mathoverflow_512655
