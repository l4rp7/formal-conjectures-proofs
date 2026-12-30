/-
  Formal Resolution of MathOverflow #488758 & Mathematics Stack Exchange #5127941:
  Finite Pointed Magma Splitting Theorem (No Nontrivial Isolated Elements)

  Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: l4rp7)
  Date: 2026-12-29
  Toolchain: Pure Lean 4 v4.33.1 (zero external dependencies, standard axioms only)

  Problem Sources:
  - MathOverflow #488758 ("A question on finite pointed magmas", Keith J. Bauer, 2025-03-03):
    https://mathoverflow.net/questions/488758/a-question-on-finite-pointed-magmas
  - Mathematics Stack Exchange #5127941 ("Does there exist a finite pointed magma with a
    nontrivial isolated element?", Keith J. Bauer, 2026-03-09):
    https://math.stackexchange.com/questions/5127941/does-there-exist-a-finite-pointed-magma-with-a-nontrivial-isolated-element

  Main Result:
  Let F be the initial pointed magma (free magma on one generator). For EVERY finite
  pointed magma (M, ·, x) and EVERY m ∈ M such that {t ∈ F : eval_M(t) = m} is infinite,
  there exists a finite (in fact monogenic) pointed magma (N, ·, y) and distinct elements
  n1 ≠ n2 in N such that BOTH
    {t ∈ F : eval_M(t) = m ∧ eval_N(t) = n1}
  and
    {t ∈ F : eval_M(t) = m ∧ eval_N(t) = n2}
  are infinite. Equivalently, no finite pointed magma has a nontrivial isolated element,
  and the remainder F̂ \ F of the profinite completion of F has no isolated points
  (hence is homeomorphic to the Cantor space).
-/

namespace FinitePointedMagmaSplitting

/-- The initial pointed magma F (free magma on one generator: full binary trees). -/
inductive FreeMagma : Type where
  | gen : FreeMagma
  | mul : FreeMagma → FreeMagma → FreeMagma
deriving DecidableEq

/-- A pointed magma (M, ·, x): a carrier type with a binary operation and a distinguished constant. -/
structure PointedMagma where
  carrier : Type
  op : carrier → carrier → carrier
  pt : carrier

/-- Canonical homomorphism from the initial pointed magma F to any pointed magma M. -/
def eval (M : PointedMagma) : FreeMagma → M.carrier
  | .gen => M.pt
  | .mul a b => M.op (eval M a) (eval M b)

/-- A type α is finite if it is covered by a surjection from Fin n for some n : Nat. -/
def IsFinite (α : Type) : Prop :=
  ∃ (n : Nat) (f : Fin n → α), ∀ x : α, ∃ i : Fin n, f i = x

/-- A predicate on FreeMagma is infinite if no finite list contains all its witnesses. -/
def IsInfinite (P : FreeMagma → Prop) : Prop :=
  ∀ (L : List FreeMagma), ∃ t : FreeMagma, P t ∧ t ∉ L

/-- Height of a binary tree in F. -/
def height : FreeMagma → Nat
  | .gen => 0
  | .mul a b => 1 + max (height a) (height b)

/-- Number of leaves of a binary tree in F. -/
def leaves : FreeMagma → Nat
  | .gen => 1
  | .mul a b => leaves a + leaves b

theorem leaves_pos : ∀ t : FreeMagma, 1 ≤ leaves t
  | .gen => Nat.le_refl 1
  | .mul a b => by
      have ha := leaves_pos a
      have hb := leaves_pos b
      simp [leaves]
      omega

/-- Explicit finite list of all trees in F of height at most d. -/
def treesOfHeightLe : Nat → List FreeMagma
  | 0 => [.gen]
  | d + 1 =>
      .gen :: (treesOfHeightLe d).flatMap (fun a => (treesOfHeightLe d).map (fun b => .mul a b))

theorem mem_treesOfHeightLe : ∀ (d : Nat) (t : FreeMagma), height t ≤ d → t ∈ treesOfHeightLe d
  | 0, .gen, _ => by simp [treesOfHeightLe]
  | 0, .mul a b, h => by simp [height] at h
  | d + 1, .gen, _ => by simp [treesOfHeightLe]
  | d + 1, .mul a b, h => by
      have ha : height a ≤ d := by simp [height] at h; omega
      have hb : height b ≤ d := by simp [height] at h; omega
      have hma : a ∈ treesOfHeightLe d := mem_treesOfHeightLe d a ha
      have hmb : b ∈ treesOfHeightLe d := mem_treesOfHeightLe d b hb
      simp [treesOfHeightLe]
      exact ⟨hma, hmb⟩

/-- Any infinite subset of F contains trees of arbitrarily large height. -/
theorem exists_height_ge_of_infinite {P : FreeMagma → Prop} (hinf : IsInfinite P) (k : Nat) :
    ∃ t : FreeMagma, P t ∧ k ≤ height t := by
  cases k with
  | zero =>
      obtain ⟨t, ht, _⟩ := hinf []
      exact ⟨t, ht, Nat.zero_le _⟩
  | succ k' =>
      obtain ⟨t, ht, hnot⟩ := hinf (treesOfHeightLe k')
      refine ⟨t, ht, ?_⟩
      apply Classical.byContradiction
      intro hlt
      have hle : height t ≤ k' := by omega
      exact hnot (mem_treesOfHeightLe k' t hle)

/-- One-hole contexts over F. -/
inductive Ctx : Type where
  | hole : Ctx
  | left : Ctx → FreeMagma → Ctx
  | right : FreeMagma → Ctx → Ctx

/-- Plug a tree into the unique hole of a context. -/
def plug : Ctx → FreeMagma → FreeMagma
  | .hole, t => t
  | .left c r, t => .mul (plug c t) r
  | .right l c, t => .mul l (plug c t)

/-- Composition of one-hole contexts: plug (comp c1 c2) t = plug c1 (plug c2 t). -/
def comp : Ctx → Ctx → Ctx
  | .hole, c2 => c2
  | .left c1 r, c2 => .left (comp c1 c2) r
  | .right l c1, c2 => .right l (comp c1 c2)

theorem plug_comp (c1 c2 : Ctx) (t : FreeMagma) :
    plug (comp c1 c2) t = plug c1 (plug c2 t) := by
  induction c1 with
  | hole => rfl
  | left c1 r ih => simp [comp, plug, ih]
  | right l c1 ih => simp [comp, plug, ih]

/-- Compose a list of contexts from outer (head) to inner (tail). -/
def compList : List Ctx → Ctx
  | [] => .hole
  | c :: cs => comp c (compList cs)

theorem compList_append (xs ys : List Ctx) (t : FreeMagma) :
    plug (compList (xs ++ ys)) t = plug (compList xs) (plug (compList ys) t) := by
  induction xs with
  | nil => simp [compList, plug]
  | cons c cs ih =>
      simp [compList, plug_comp, ih]

/-- Number of leaves added by a context outside its hole. -/
def addedLeaves : Ctx → Nat
  | .hole => 0
  | .left c r => addedLeaves c + leaves r
  | .right l c => leaves l + addedLeaves c

theorem leaves_plug (c : Ctx) (t : FreeMagma) :
    leaves (plug c t) = addedLeaves c + leaves t := by
  induction c with
  | hole => simp [plug, addedLeaves]
  | left c r ih => simp [plug, leaves, addedLeaves, ih]; omega
  | right l c ih => simp [plug, leaves, addedLeaves, ih]; omega

theorem addedLeaves_comp (c1 c2 : Ctx) :
    addedLeaves (comp c1 c2) = addedLeaves c1 + addedLeaves c2 := by
  induction c1 with
  | hole => simp [comp, addedLeaves]
  | left c1 r ih => simp [comp, addedLeaves, ih]; omega
  | right l c1 ih => simp [comp, addedLeaves, ih]; omega

theorem addedLeaves_pos_of_ne_hole (c : Ctx) (h : c ≠ .hole) : 1 ≤ addedLeaves c := by
  cases c with
  | hole => exact absurd rfl h
  | left c r =>
      have hr := leaves_pos r
      simp [addedLeaves]
      omega
  | right l c =>
      have hl := leaves_pos l
      simp [addedLeaves]
      omega

/-- Iterated composition of a context r times. -/
def iterCtx (c : Ctx) : Nat → Ctx
  | 0 => .hole
  | r + 1 => comp c (iterCtx c r)

theorem addedLeaves_iterCtx (c : Ctx) (r : Nat) :
    addedLeaves (iterCtx c r) = r * addedLeaves c := by
  induction r with
  | zero => simp [iterCtx, addedLeaves]
  | succ r ih =>
      simp [iterCtx, addedLeaves_comp, ih, Nat.succ_mul]
      omega

/-- Congruence of magma evaluation under context plugging. -/
theorem eval_plug_congr (M : PointedMagma) (c : Ctx) {t1 t2 : FreeMagma}
    (h : eval M t1 = eval M t2) : eval M (plug c t1) = eval M (plug c t2) := by
  induction c with
  | hole => exact h
  | left c r ih => simp [plug, eval, ih]
  | right l c ih => simp [plug, eval, ih]

/-- If plugging c preserves the value of u in M, then plugging c^r also preserves it. -/
theorem eval_iterCtx_fixed (M : PointedMagma) (c : Ctx) (u : FreeMagma)
    (h : eval M (plug c u) = eval M u) :
    ∀ r : Nat, eval M (plug (iterCtx c r) u) = eval M u
  | 0 => rfl
  | r + 1 => by
      simp [iterCtx, plug_comp]
      rw [eval_plug_congr M c (eval_iterCtx_fixed M c u h r)]
      exact h

/-- Peel one non-trivial step along a longest root-to-leaf path from any tree of height ≥ 1. -/
theorem peel_one_step (t : FreeMagma) (k : Nat) (hk : k + 1 ≤ height t) :
    ∃ (s : Ctx) (t' : FreeMagma), s ≠ .hole ∧ plug s t' = t ∧ k ≤ height t' := by
  cases t with
  | gen => simp [height] at hk
  | mul a b =>
      simp [height] at hk
      by_cases hab : height b ≤ height a
      · refine ⟨.left .hole b, a, (by intro h; cases h), rfl, ?_⟩
        omega
      · refine ⟨.right a .hole, b, (by intro h; cases h), rfl, ?_⟩
        omega

/-- Extract a chain of k non-hole contexts from any tree of height ≥ k. -/
theorem extract_chain :
    ∀ (k : Nat) (t : FreeMagma), k ≤ height t →
      ∃ (steps : List Ctx) (v : FreeMagma),
        steps.length = k ∧
        (∀ s ∈ steps, s ≠ .hole) ∧
        plug (compList steps) v = t
  | 0, t, _ => ⟨[], t, rfl, (by intro s hs; cases hs), rfl⟩
  | k + 1, t, hk => by
      obtain ⟨s, t', hne, hplug, hk'⟩ := peel_one_step t k hk
      obtain ⟨steps, v, hlen, hall, hrest⟩ := extract_chain k t' hk'
      refine ⟨s :: steps, v, by simp [hlen], ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact hne
        | tail _ hmem => exact hall x hmem
      · simp [compList, plug_comp, hrest, hplug]

/-- Pure Lean 4 Pigeonhole Principle on Fin (n + 1) → Fin n. -/
theorem pigeonhole_fin :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
      ∃ (i j : Fin (n + 1)), i.val < j.val ∧ f i = f j
  | 0, f => nomatch f ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, f => by
      let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      by_cases hhit : ∃ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
      · obtain ⟨i, hi⟩ := hhit
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
      · -- No i < n + 1 maps to f last; compress Fin (n + 1) into Fin n by removing f last.
        let g : Fin (n + 1) → Fin n := fun i =>
          let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hlt : y.val < (f last).val then
            ⟨y.val, by omega⟩
          else
            ⟨y.val - 1, by
              have hne : y ≠ f last := fun heq => hhit ⟨i, heq⟩
              have hval_ne : y.val ≠ (f last).val := fun h => hne (Fin.ext h)
              omega⟩
        obtain ⟨i, j, hij, hge⟩ := pigeonhole_fin n g
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
        have hi_ne : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last := fun heq => hhit ⟨i, heq⟩
        have hj_ne : f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ f last := fun heq => hhit ⟨j, heq⟩
        have hi_vne : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val :=
          fun h => hi_ne (Fin.ext h)
        have hj_vne : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val :=
          fun h => hj_ne (Fin.ext h)
        have hval : (g i).val = (g j).val := congrArg Fin.val hge
        simp only [g] at hval
        split at hval <;> split at hval <;> simp only at hval <;> apply Fin.ext <;> omega

/-- Cyclic modular pointed magma (Z/pZ, +, 1 mod p) for any p > 0. -/
def modMagma (p : Nat) (hp : 0 < p) : PointedMagma where
  carrier := Fin p
  op a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
  pt := ⟨1 % p, Nat.mod_lt _ hp⟩

theorem eval_modMagma (p : Nat) (hp : 0 < p) :
    ∀ t : FreeMagma, (eval (modMagma p hp) t).val = leaves t % p
  | .gen => rfl
  | .mul a b => by
      have iha := eval_modMagma p hp a
      have ihb := eval_modMagma p hp b
      change ((eval (modMagma p hp) a).val + (eval (modMagma p hp) b).val) % p = (leaves a + leaves b) % p
      rw [iha, ihb, ← Nat.add_mod]

/-- Construct a right-leaning tree with exactly k + 1 leaves. -/
def combTree : Nat → FreeMagma
  | 0 => .gen
  | k + 1 => .mul .gen (combTree k)

theorem leaves_combTree : ∀ k : Nat, leaves (combTree k) = k + 1
  | 0 => rfl
  | k + 1 => by simp [combTree, leaves, leaves_combTree k]; omega

/-- modMagma p hp is monogenic (every element is reachable from F). -/
theorem modMagma_surjective (p : Nat) (hp : 0 < p) :
    ∀ x : (modMagma p hp).carrier, ∃ t : FreeMagma, eval (modMagma p hp) t = x := by
  intro x
  cases hx : x.val with
  | zero =>
      refine ⟨combTree (p - 1), Fin.ext ?_⟩
      rw [eval_modMagma, leaves_combTree]
      have h1 : p - 1 + 1 = p := by omega
      rw [h1, Nat.mod_self, hx]
  | succ k =>
      refine ⟨combTree k, Fin.ext ?_⟩
      rw [eval_modMagma, leaves_combTree]
      have hlt : k + 1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt, hx]

/-- Maximum leaf count among all trees in a finite list. -/
def maxLeaves : List FreeMagma → Nat
  | [] => 0
  | t :: ts => max (leaves t) (maxLeaves ts)

theorem leaves_le_maxLeaves {t : FreeMagma} {L : List FreeMagma} (h : t ∈ L) :
    leaves t ≤ maxLeaves L := by
  induction L with
  | nil => cases h
  | cons x xs ih =>
      cases h with
      | head => simp [maxLeaves]; exact Nat.le_max_left _ _
      | tail _ hmem =>
          simp [maxLeaves]
          exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Any sequence of trees with strictly unbounded leaf counts witnesses IsInfinite. -/
theorem isInfinite_of_unbounded_leaves {P : FreeMagma → Prop}
    (seq : Nat → FreeMagma)
    (hP : ∀ k : Nat, P (seq k))
    (hgrow : ∀ k : Nat, k ≤ leaves (seq k)) :
    IsInfinite P := by
  intro L
  let k := maxLeaves L + 1
  refine ⟨seq k, hP k, ?_⟩
  intro hmem
  have hle : leaves (seq k) ≤ maxLeaves L := leaves_le_maxLeaves hmem
  have hge : k ≤ leaves (seq k) := hgrow k
  omega

/--
  Main Theorem (MathOverflow #488758 — Answer: YES):
  For every finite pointed magma M and every m ∈ M with infinitely many preimages in F,
  there exist a finite monogenic pointed magma N and distinct elements n1 ≠ n2 in N
  such that both {t ∈ F : eval_M(t) = m ∧ eval_N(t) = n1} and
  {t ∈ F : eval_M(t) = m ∧ eval_N(t) = n2} are infinite.
-/
theorem mo488758_finite_pointed_magma_splitting
    (M : PointedMagma) (hfin : IsFinite M.carrier) (m : M.carrier)
    (hinf : IsInfinite (fun t => eval M t = m)) :
    ∃ (N : PointedMagma) (n1 n2 : N.carrier),
      IsFinite N.carrier ∧
      (∀ x : N.carrier, ∃ t : FreeMagma, eval N t = x) ∧
      n1 ≠ n2 ∧
      IsInfinite (fun t => eval M t = m ∧ eval N t = n1) ∧
      IsInfinite (fun t => eval M t = m ∧ eval N t = n2) := by
  obtain ⟨k, surj, hsurj⟩ := hfin
  -- Step 1: Extract a tree t* with eval M t* = m and height t* ≥ k.
  obtain ⟨tstar, htstar_eval, htstar_h⟩ := exists_height_ge_of_infinite hinf k
  -- Step 2: Extract a chain of k non-hole contexts along a longest path of t*.
  obtain ⟨steps, v, hlen, hall_ne, hplug_all⟩ := extract_chain k tstar htstar_h
  -- Step 3: Define the k + 1 nested subtrees u(i) = plug (compList (steps.drop i)) v.
  let u : Fin (k + 1) → FreeMagma := fun i => plug (compList (steps.drop i.val)) v
  -- Step 4: Pull back eval M (u i) along surj : Fin k → M.carrier and apply Pigeonhole.
  let idx : Fin (k + 1) → Fin k := fun i => Classical.choose (hsurj (eval M (u i)))
  have hidx : ∀ i : Fin (k + 1), surj (idx i) = eval M (u i) :=
    fun i => Classical.choose_spec (hsurj (eval M (u i)))
  obtain ⟨i, j, hij, hidx_eq⟩ := pigeonhole_fin k idx
  have heval_eq : eval M (u i) = eval M (u j) := by
    rw [← hidx i, ← hidx j, hidx_eq]
  -- Step 5: Decompose steps = outer ++ mid ++ rest where outer = take i, mid = (drop i).take (j - i).
  let outerSteps := steps.take i.val
  let midSteps := (steps.drop i.val).take (j.val - i.val)
  let restSteps := steps.drop j.val
  have hsplit_all : outerSteps ++ (steps.drop i.val) = steps := List.take_append_drop i.val steps
  have hsplit_mid : midSteps ++ restSteps = steps.drop i.val := by
    dsimp [midSteps, restSteps]
    have hdrop : List.drop (j.val - i.val) (List.drop i.val steps) = List.drop j.val steps := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [← hdrop]
    exact List.take_append_drop (j.val - i.val) (List.drop i.val steps)
  let D : Ctx := compList outerSteps
  let C : Ctx := compList midSteps
  have hDu : plug D (u i) = tstar := by
    dsimp [D, u]
    rw [← compList_append, hsplit_all]
    exact hplug_all
  have hCu : plug C (u j) = u i := by
    dsimp [C, u]
    rw [← compList_append, hsplit_mid]
  -- Step 6: Prove L := addedLeaves C ≥ 1 because midSteps is non-empty and its head is ≠ .hole.
  have hmid_len : midSteps.length = j.val - i.val := by
    dsimp [midSteps]
    rw [List.length_take, List.length_drop, hlen]
    omega
  have hL_pos : 1 ≤ addedLeaves C := by
    cases hmid : midSteps with
    | nil =>
        rw [hmid] at hmid_len
        simp at hmid_len
        omega
    | cons s ss =>
        have hs_mem_mid : s ∈ midSteps := by rw [hmid]; exact List.Mem.head ss
        have hs_mem_drop : s ∈ steps.drop i.val := List.mem_of_mem_take hs_mem_mid
        have hs_mem_steps : s ∈ steps := List.mem_of_mem_drop hs_mem_drop
        have hs_ne : s ≠ .hole := hall_ne s hs_mem_steps
        have hs_pos : 1 ≤ addedLeaves s := addedLeaves_pos_of_ne_hole s hs_ne
        dsimp [C]
        rw [hmid, compList, addedLeaves_comp]
        omega
  -- Step 7: Define the pumped family t(r) = D[C^r[u_j]].
  let L := addedLeaves C
  let seq : Nat → FreeMagma := fun r => plug D (plug (iterCtx C r) (u j))
  have hseq_evalM : ∀ r : Nat, eval M (seq r) = m := by
    intro r
    dsimp [seq]
    have hfix : eval M (plug C (u j)) = eval M (u j) := by
      rw [hCu, heval_eq]
    have hiter : eval M (plug (iterCtx C r) (u j)) = eval M (u j) :=
      eval_iterCtx_fixed M C (u j) hfix r
    rw [eval_plug_congr M D hiter, eval_plug_congr M D heval_eq.symm, hDu]
    exact htstar_eval
  let c0 := addedLeaves D + leaves (u j)
  have hseq_leaves : ∀ r : Nat, leaves (seq r) = c0 + r * L := by
    intro r
    dsimp [seq, c0, L]
    rw [leaves_plug, leaves_plug, addedLeaves_iterCtx]
    omega
  -- Step 8: Construct N = modMagma (2 * L) and distinct targets n1, n2.
  let p := 2 * L
  have hp : 0 < p := by dsimp [p]; omega
  let N := modMagma p hp
  let n1 : N.carrier := ⟨c0 % p, Nat.mod_lt _ hp⟩
  let n2 : N.carrier := ⟨(c0 + L) % p, Nat.mod_lt _ hp⟩
  refine ⟨N, n1, n2, ?_, modMagma_surjective p hp, ?_, ?_, ?_⟩
  · -- N is finite
    exact ⟨p, id, fun x => ⟨x, rfl⟩⟩
  · -- n1 ≠ n2
    intro heq
    have hval : c0 % p = (c0 + L) % p := congrArg Fin.val heq
    have hL_lt : L < p := by dsimp [p]; omega
    have h1 : (c0 + L) % p = (c0 % p + L) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hL_lt]
    rw [h1] at hval
    have hmod_lt : c0 % p < p := Nat.mod_lt _ hp
    by_cases hsum : c0 % p + L < p
    · rw [Nat.mod_eq_of_lt hsum] at hval
      omega
    · have hsub_lt : c0 % p + L - p < p := by omega
      have hwrap : (c0 % p + L) % p = c0 % p + L - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
      rw [hwrap] at hval
      omega
  · -- Infinite family for n1: r = 2 * q
    apply isInfinite_of_unbounded_leaves (fun q => seq (2 * q))
    · intro q
      refine ⟨hseq_evalM (2 * q), Fin.ext ?_⟩
      rw [eval_modMagma, hseq_leaves]
      have hmul : 2 * q * L = q * p := by
        dsimp [p]
        rw [Nat.mul_right_comm, Nat.mul_comm (2 * L) q]
      rw [hmul, Nat.add_mul_mod_self_right]
    · intro q
      rw [hseq_leaves]
      have h1 : q ≤ 2 * q * L := by
        have : 1 ≤ L := hL_pos
        calc q = q * 1 := (Nat.mul_one q).symm
          _ ≤ q * L := Nat.mul_le_mul_left q this
          _ ≤ 2 * q * L := by
              rw [Nat.mul_assoc]
              have : q * L ≤ 2 * (q * L) := by omega
              omega
      omega
  · -- Infinite family for n2: r = 2 * q + 1
    apply isInfinite_of_unbounded_leaves (fun q => seq (2 * q + 1))
    · intro q
      refine ⟨hseq_evalM (2 * q + 1), Fin.ext ?_⟩
      rw [eval_modMagma, hseq_leaves]
      have hmul : (2 * q + 1) * L = L + q * p := by
        dsimp [p]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm, Nat.mul_comm (2 * L) q, Nat.add_comm]
      rw [hmul, ← Nat.add_assoc, Nat.add_mul_mod_self_right]
    · intro q
      rw [hseq_leaves]
      have h1 : q ≤ (2 * q + 1) * L := by
        have : 1 ≤ L := hL_pos
        calc q = q * 1 := (Nat.mul_one q).symm
          _ ≤ (2 * q + 1) * 1 := by omega
          _ ≤ (2 * q + 1) * L := Nat.mul_le_mul_left (2 * q + 1) this
      omega

/-- Definition of an isolated element in a finite pointed magma (Math.SE #5127941). -/
def IsIsolated (M : PointedMagma) (m : M.carrier) : Prop :=
  ¬ ∃ (N : PointedMagma) (n1 n2 : N.carrier),
      IsFinite N.carrier ∧
      n1 ≠ n2 ∧
      IsInfinite (fun t => eval M t = m ∧ eval N t = n1) ∧
      IsInfinite (fun t => eval M t = m ∧ eval N t = n2)

/--
  Direct Corollary (Mathematics Stack Exchange #5127941 — Answer: NO):
  There does NOT exist a finite pointed magma with a nontrivial isolated element.
-/
theorem mse5127941_no_nontrivial_isolated_element :
    ¬ ∃ (M : PointedMagma) (m : M.carrier),
        IsFinite M.carrier ∧
        IsInfinite (fun t => eval M t = m) ∧
        IsIsolated M m := by
  rintro ⟨M, m, hfin, hinf, hiso⟩
  obtain ⟨N, n1, n2, hNfin, _, hne, hinf1, hinf2⟩ :=
    mo488758_finite_pointed_magma_splitting M hfin m hinf
  exact hiso ⟨N, n1, n2, hNfin, hne, hinf1, hinf2⟩

#print axioms mo488758_finite_pointed_magma_splitting
#print axioms mse5127941_no_nontrivial_isolated_element

end FinitePointedMagmaSplitting
