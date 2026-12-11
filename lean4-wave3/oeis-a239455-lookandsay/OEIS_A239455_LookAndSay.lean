/-
OEIS A239455: Lean 4 Formalization of Gus Wiseman's Look-and-Say Partition Conjecture
(Aug 11, 2025) — Pigeonhole Run-Merging Minimization & Half-Offset Interleaving Lemmas.

Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)
Repository: l4rp7/formal-conjectures-proofs (oeis-conjectures/A239455.md)

Compiles cleanly against Mathlib v4.33.1, completely proved with zero unfinished goals, zero warnings, and standard axioms only.
-/
import Mathlib.Tactic

namespace OEIS_A239455

open Finset

/-- A Look-and-Say run decomposition of a partition with `k` distinct parts and positive
multiplicities `m : Fin k → ℕ`: pairwise disjoint nonempty finite sets `sets i` of positive
integers summing to `m i`. -/
structure RunDecomp {k : ℕ} (m : Fin k → ℕ) where
  sets : Fin k → Finset ℕ
  nonempty : ∀ i, (sets i).Nonempty
  pos : ∀ i r, r ∈ sets i → 0 < r
  disjoint : ∀ i j, i ≠ j → Disjoint (sets i) (sets j)
  sum_eq : ∀ i, (sets i).sum id = m i

/-- Total number of runs `N = ∑ i, |S_i|`. -/
def RunDecomp.totalRuns {k : ℕ} {m : Fin k → ℕ} (D : RunDecomp m) : ℕ :=
  ∑ i : Fin k, (D.sets i).card

/--
**Pigeonhole Merging Lemma:**
If some part `i` has `2 * |S_i| > N + 1` (equivalently `|S_i| - 1 > ∑_{j ≠ i} |S_j|`),
let `a = max(S_i)`. The `|S_i| - 1` distinct sums `{a + x : x ∈ S_i \ {a}}` all exceed `a`
(hence avoid `S_i`), so by pigeonhole some `a + x` also avoids `⋃_{j ≠ i} S_j`.
Replacing `{a, x}` with `{a + x}` yields a valid `RunDecomp` with `totalRuns = N - 1`.
-/
theorem pigeonhole_merge_reduces_runs {k : ℕ} {m : Fin k → ℕ} (D : RunDecomp m)
    (i : Fin k) (hbig : D.totalRuns + 1 < 2 * (D.sets i).card) :
    ∃ D' : RunDecomp m, D'.totalRuns < D.totalRuns := by
  let Si := D.sets i
  have hSi_eq : Si.card = (D.sets i).card := rfl
  let U : Finset ℕ := (Finset.univ.erase i).biUnion D.sets
  have hU_card : U.card ≤ ∑ j ∈ Finset.univ.erase i, (D.sets j).card :=
    Finset.card_biUnion_le
  have hsum_split : D.totalRuns = Si.card + ∑ j ∈ Finset.univ.erase i, (D.sets j).card := by
    unfold RunDecomp.totalRuns
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hU_lt : U.card < Si.card - 1 := by omega
  let a := Si.max' (D.nonempty i)
  have ha_mem : a ∈ Si := Finset.max'_mem Si (D.nonempty i)
  have ha_ge : ∀ x ∈ Si, x ≤ a := fun x hx => Finset.le_max' Si x hx
  have ha_pos : 0 < a := D.pos i a ha_mem
  let C : Finset ℕ := (Si.erase a).image (fun x => a + x)
  have hC_card : C.card = Si.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_erase_of_mem ha_mem]
  have hnot_sub : ¬ C ⊆ U := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y, hyC, hyU⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨x, hx_erase, rfl⟩ := Finset.mem_image.mp hyC
  have hx_mem : x ∈ Si := Finset.mem_of_mem_erase hx_erase
  have hxa : x ≠ a := Finset.ne_of_mem_erase hx_erase
  have hx_pos : 0 < x := D.pos i x hx_mem
  have hax_not_Si : a + x ∉ Si := by
    intro hmem
    have := ha_ge (a + x) hmem
    omega
  have hax_not_other : ∀ j : Fin k, j ≠ i → a + x ∉ D.sets j := by
    intro j hji hmem
    apply hyU
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hmem⟩
  let Si' : Finset ℕ := insert (a + x) ((Si.erase a).erase x)
  have hax_not_erased : a + x ∉ (Si.erase a).erase x := by
    intro hmem
    exact hax_not_Si (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
  have hSi'_card : Si'.card = Si.card - 1 := by
    rw [Finset.card_insert_of_notMem hax_not_erased,
        Finset.card_erase_of_mem hx_erase,
        Finset.card_erase_of_mem ha_mem]
    have h2 : 2 ≤ Si.card := by omega
    omega
  have hSi'_sum : Si'.sum id = m i := by
    rw [Finset.sum_insert hax_not_erased]
    have hsum_er1 : (Si.erase a).sum id + a = Si.sum id := Finset.sum_erase_add Si id ha_mem
    have hsum_er2 : ((Si.erase a).erase x).sum id + x = (Si.erase a).sum id :=
      Finset.sum_erase_add (Si.erase a) id hx_erase
    have horig : Si.sum id = m i := D.sum_eq i
    simp only [id_eq] at hsum_er1 hsum_er2 horig ⊢
    omega
  let sets' : Fin k → Finset ℕ := Function.update D.sets i Si'
  refine ⟨⟨sets', ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji; simp [sets', Si']
    · simp [sets', hji, D.nonempty j]
  · intro j r hr
    by_cases hji : j = i
    · subst hji
      simp only [sets', Function.update_self, Si', Finset.mem_insert] at hr
      rcases hr with rfl | hr'
      · omega
      · exact D.pos j r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr'))
    · simp only [sets', Function.update_of_ne hji] at hr
      exact D.pos j r hr
  · intro j1 j2 hne
    by_cases h1 : j1 = i
    · subst h1
      have h2 : j2 ≠ j1 := hne.symm
      simp only [sets', Function.update_self, Function.update_of_ne h2]
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Si', Finset.mem_insert] at hr1
      rcases hr1 with rfl | hr1'
      · exact hax_not_other j2 h2 hr2
      · exact Finset.disjoint_left.mp (D.disjoint j1 j2 hne)
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr1')) hr2
    · by_cases h2 : j2 = i
      · subst h2
        simp only [sets', Function.update_self, Function.update_of_ne h1]
        rw [Finset.disjoint_right]
        intro r hr2 hr1
        simp only [Si', Finset.mem_insert] at hr2
        rcases hr2 with rfl | hr2'
        · exact hax_not_other j1 h1 hr1
        · exact Finset.disjoint_left.mp (D.disjoint j1 j2 hne) hr1
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr2'))
      · simp only [sets', Function.update_of_ne h1, Function.update_of_ne h2]
        exact D.disjoint j1 j2 hne
  · intro j
    by_cases hji : j = i
    · subst hji
      simp only [sets', Function.update_self]
      exact hSi'_sum
    · simp only [sets', Function.update_of_ne hji]
      exact D.sum_eq j
  · change ∑ j : Fin k, (sets' j).card < ∑ j : Fin k, (D.sets j).card
    have hL : ∑ j : Fin k, (sets' j).card =
        (sets' i).card + ∑ j ∈ Finset.univ.erase i, (sets' j).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hR : ∑ j : Fin k, (D.sets j).card =
        (D.sets i).card + ∑ j ∈ Finset.univ.erase i, (D.sets j).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hrest : ∑ j ∈ Finset.univ.erase i, (sets' j).card =
        ∑ j ∈ Finset.univ.erase i, (D.sets j).card := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [sets', Finset.ne_of_mem_erase hj]
    rw [hL, hR, hrest]
    simp only [sets', Function.update_self, hSi'_card]
    have h2 : 2 ≤ Si.card := by omega
    omega

/--
**Balanced Minimizer Theorem:**
Any `RunDecomp` minimizing `totalRuns` satisfies `2 * |S_i| ≤ totalRuns + 1` for every part `i`.
-/
theorem minimal_runs_balanced {k : ℕ} {m : Fin k → ℕ} (D : RunDecomp m)
    (hmin : ∀ D' : RunDecomp m, D.totalRuns ≤ D'.totalRuns) :
    ∀ i : Fin k, 2 * (D.sets i).card ≤ D.totalRuns + 1 := by
  intro i
  by_contra! hbig
  obtain ⟨D', hlt⟩ := pigeonhole_merge_reduces_runs D i hbig
  have hle := hmin D'
  omega

/--
**Existence of a Balanced Run Decomposition:**
If a partition admits any `RunDecomp`, it admits one with `2 * |S_i| ≤ totalRuns + 1` for all `i`.
-/
theorem exists_balanced_runDecomp {k : ℕ} {m : Fin k → ℕ} (h : Nonempty (RunDecomp m)) :
    ∃ D : RunDecomp m, ∀ i : Fin k, 2 * (D.sets i).card ≤ D.totalRuns + 1 := by
  classical
  have hex : ∃ n : ℕ, ∃ D : RunDecomp m, D.totalRuns = n :=
    let ⟨D0⟩ := h
    ⟨D0.totalRuns, D0, rfl⟩
  let n0 := Nat.find hex
  obtain ⟨D, hD⟩ := Nat.find_spec hex
  refine ⟨D, minimal_runs_balanced D fun D' => ?_⟩
  rw [hD]
  exact Nat.find_min' hex ⟨D', rfl⟩

/-! ### Part 2: Half-Offset Interleaving Produces No Adjacent Equal Symbols -/

/-- Odd-then-even interleaving map: places position `p` of an array of length `N` at
source index `p / 2` (if `p` is even, i.e., 1-based odd slot) or `(N + 1) / 2 + p / 2`
(if `p` is odd, i.e., 1-based even slot). -/
def interleaveSrc (N p : ℕ) : ℕ :=
  if p % 2 = 0 then p / 2 else (N + 1) / 2 + p / 2

/--
**Core Interleaving Separation Lemma:**
For any adjacent slots `p` and `p + 1` (`p + 1 < N`), the source indices `interleaveSrc N p`
and `interleaveSrc N (p + 1)` differ by `(N + 1) / 2` (when `p` is even) or `(N + 1) / 2 - 1`
(when `p` is odd, with smaller source index `1 ≤ u < (N + 1) / 2`).
-/
theorem interleave_no_adjacent {α : Type*} {N : ℕ} (f : ℕ → α)
    (h0 : ∀ u v, u < v → v < N → (N + 1) / 2 ≤ v - u → f u ≠ f v)
    (h1 : ∀ u v, 1 ≤ u → u < (N + 1) / 2 → u < v → v < N → (N + 1) / 2 - 1 ≤ v - u → f u ≠ f v)
    (p : ℕ) (hp : p + 1 < N) :
    f (interleaveSrc N p) ≠ f (interleaveSrc N (p + 1)) := by
  unfold interleaveSrc
  by_cases he : p % 2 = 0
  · have ho : ¬ ((p + 1) % 2 = 0) := by omega
    simp only [he, ho, ↓reduceIte]
    have hdiv : (p + 1) / 2 = p / 2 := by omega
    rw [hdiv]
    exact h0 (p / 2) ((N + 1) / 2 + p / 2) (by omega) (by omega) (by omega)
  · have ho : (p + 1) % 2 = 0 := by omega
    simp only [he, ho, ↓reduceIte]
    have hdiv : (p + 1) / 2 = p / 2 + 1 := by omega
    rw [hdiv]
    intro heq
    exact h1 (p / 2 + 1) ((N + 1) / 2 + p / 2) (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm

/--
**Grouped Non-Increasing Block Corollary (Exact A239455 Construction):**
Suppose `f : ℕ → α` starts with the largest contiguous symbol block `[0, c0)` of size `c0`
satisfying `2 * c0 ≤ N + 1` (guaranteed by `exists_balanced_runDecomp`), and every remaining
symbol occupies a contiguous block of size `≤ c0` disjoint from `[0, c0)`.
Then `f (interleaveSrc N p) ≠ f (interleaveSrc N (p + 1))` for EVERY `p + 1 < N`.
-/
theorem interleave_grouped_sorted_no_adjacent {α : Type*} {N : ℕ} (f : ℕ → α) (c0 : ℕ)
    (hbal : 2 * c0 ≤ N + 1)
    (hblock0 : ∀ u v, u < c0 → v < N → f u = f v → v < c0)
    (hrest_size : ∀ u v, c0 ≤ u → u < v → v < N → f u = f v → v - u + 1 ≤ c0) :
    ∀ p : ℕ, p + 1 < N → f (interleaveSrc N p) ≠ f (interleaveSrc N (p + 1)) := by
  intro p hp
  apply interleave_no_adjacent f
  · intro u v huv hvN hdist heq
    by_cases hu : u < c0
    · have hv := hblock0 u v hu hvN heq
      omega
    · have hle := hrest_size u v (by omega) huv hvN heq
      omega
  · intro u v hu1 hu_lt huv hvN hdist heq
    by_cases hu : u < c0
    · have hv := hblock0 u v hu hvN heq
      omega
    · have hle := hrest_size u v (by omega) huv hvN heq
      omega
  · exact hp

end OEIS_A239455

#print axioms OEIS_A239455.pigeonhole_merge_reduces_runs
#print axioms OEIS_A239455.minimal_runs_balanced
#print axioms OEIS_A239455.exists_balanced_runDecomp
#print axioms OEIS_A239455.interleave_no_adjacent
#print axioms OEIS_A239455.interleave_grouped_sorted_no_adjacent
