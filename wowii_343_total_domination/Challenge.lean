module

/-!
# Written on the Wall II — Conjecture 343

Standalone Zero-Mathlib formalization of **Written on the Wall II (Graffiti.pc) Conjecture 343**
(posed 18 February 2009 by Ermelinda DeLaViña's Graffiti.pc) together with a sharper universal
bound for all finite trees on $n > 2$ vertices.

**Conjecture 343 (WOW-II):**
If $T$ is a tree on $n > 2$ vertices with degree-2 vertices, then
$$\gamma_t(T) \le A(\overline{T}) + \left\lceil \frac{c(T[D_2])}{2} \right\rceil,$$
where:
- $\gamma_t(T)$ is the total domination number of $T$,
- $A(\overline{T})$ is the annihilation number of the complement graph $\overline{T}$,
- $D_2 = \{v \in V(T) : \deg_T(v) = 2\}$ is the set of degree-2 vertices, and
- $c(T[D_2])$ is the number of connected components of the induced subgraph $T[D_2]$.

We also state the sharper structural bounds:
1. For every finite simple graph $G$ on $n$ vertices, $A(G) \ge \lfloor n/2 \rfloor$.
2. For every non-path finite tree $T$ ($\Delta(T) \ge 3$), $2\gamma_t(T) \le n + c(T[D_2])$.
3. For every finite tree $T$ on $n > 2$ vertices,
   $\gamma_t(T) \le \lfloor n/2 \rfloor + \lceil c(T[D_2]) / 2 \rceil$.

*Reference:*
E. DeLaViña, *Written on the Wall II — Conjectures of Graffiti.pc*, Conjecture 343
(https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html),
Definitions 31, 89, 94, 117.
-/

@[expose] public section

namespace WOWII343

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- The complement graph `Gᶜ` on `Fin n`. -/
def complement {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := if u = v then false else !(G.adj u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h', G.symm u v]
  irrefl u := by simp

/-- The degree of vertex `v` in `G`. -/
def degree {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Twice the number of edges of `G` (sum of all degrees). -/
def degreeSum {n : Nat} (G : SimpleGraph n) : Nat :=
  ((List.finRange n).map (degree G)).sum

/-- The number of undirected edges of `G`, equal to `degreeSum G / 2`. -/
def numEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  degreeSum G / 2

/-- Non-decreasing degree sequence of `G`. -/
def sortedDegrees {n : Nat} (G : SimpleGraph n) : List Nat :=
  ((List.finRange n).map (degree G)).mergeSort (· ≤ ·)

/-- Annihilation number `A(G)` (WOW-II Definition 89): the largest `k ≤ n` such that
the sum of the `k` smallest degrees of `G` is at most `|E(G)|`. -/
def annihilationNumber {n : Nat} (G : SimpleGraph n) : Nat :=
  let ds := sortedDegrees G
  let m := numEdges G
  ((List.range (n + 1)).filter (fun k => (ds.take k).sum ≤ m)).foldl Nat.max 0

/-- A walk in `G` is a nonempty list of vertices where consecutive vertices are adjacent. -/
def IsWalk {n : Nat} (G : SimpleGraph n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ IsWalk G (v :: rest)

/-- A graph `G` is connected if every pair of vertices is joined by a walk. -/
def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, ∃ w : List (Fin n), IsWalk G w ∧ w.head? = some u ∧ w.getLast? = some v

/-- A graph `G` is acyclic if it contains no simple cycle of length at least 3. -/
def IsAcyclic {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ (w : List (Fin n)) (u : Fin n),
    w.length ≥ 3 → w.Nodup → w.head? = some u →
    IsWalk G (w ++ [u]) → False

/-- A finite simple graph `G` on `Fin n` is a tree if it is connected and acyclic. -/
def IsTree {n : Nat} (G : SimpleGraph n) : Prop :=
  Connected G ∧ IsAcyclic G

/-- A subset `D : Fin n → Bool` is a total dominating set of `G` (WOW-II Definition 94)
if every vertex of `G` has at least one neighbor in `D`. -/
def IsTotalDominatingSet {n : Nat} (G : SimpleGraph n) (D : Fin n → Bool) : Prop :=
  ∀ v : Fin n, ∃ u : Fin n, D u = true ∧ G.adj v u = true

/-- Cardinality of a Boolean subset `D : Fin n → Bool`. -/
def subsetCard {n : Nat} (D : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun v => D v)).length

/-- Reachability within the induced subgraph `G[D₂]` of degree-2 vertices. -/
def IsD2Walk {n : Nat} (G : SimpleGraph n) : List (Fin n) → Prop
  | [] => False
  | [u] => degree G u = 2
  | u :: v :: rest => degree G u = 2 ∧ G.adj u v = true ∧ IsD2Walk G (v :: rest)

/-- Two vertices `u, v` lie in the same connected component of `G[D₂]`. -/
def SameD2Component {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Prop :=
  ∃ w : List (Fin n), IsD2Walk G w ∧ w.head? = some u ∧ w.getLast? = some v

/-- `v` is the canonical (minimum-index) representative of its connected component in `G[D₂]`. -/
def IsD2CompRep {n : Nat} (G : SimpleGraph n) (v : Fin n) : Prop :=
  degree G v = 2 ∧ ∀ u : Fin n, SameD2Component G u v → v.val ≤ u.val

/-- Number of connected components of the induced subgraph `G[D₂]` (WOW-II Definition 117),
counted via the unique minimum-index representative of each component. -/
noncomputable def deg2Components {n : Nat} (G : SimpleGraph n) : Nat :=
  letI := Classical.propDecidable
  ((List.finRange n).filter (fun v => decide (IsD2CompRep G v))).length

/-- Total domination number `γ_t(G)` (WOW-II Definition 94): the minimum `k ≤ n` for which
there exists a total dominating set of `G` of size at most `k` (defaulting to `n` if none). -/
noncomputable def totalDominationNumber {n : Nat} (G : SimpleGraph n) : Nat :=
  letI := Classical.propDecidable
  ((List.range (n + 1)).filter
    (fun k => decide (∃ D : Fin n → Bool, IsTotalDominatingSet G D ∧ subsetCard D ≤ k))).headD n

/-- Universal lower bound on the annihilation number of any finite simple graph:
`A(G) ≥ ⌊n/2⌋`. -/
theorem annihilationNumber_ge_half {n : Nat} (G : SimpleGraph n) :
    n / 2 ≤ annihilationNumber G := by
  sorry

/-- Sharp linear bound for non-path finite trees: if `T` is a tree on `n > 2` vertices
with at least one vertex of degree `≥ 3`, then `2 * γ_t(T) ≤ n + c(T[D₂])`. -/
theorem nonpath_tree_two_mul_total_dom_le {n : Nat} (G : SimpleGraph n)
    (hT : IsTree G) (hn : 2 < n) (hbranch : ∃ r : Fin n, 3 ≤ degree G r) :
    2 * totalDominationNumber G ≤ n + deg2Components G := by
  sorry

/-- Universal sharp bound for all finite trees on `n > 2` vertices:
`γ_t(T) ≤ ⌊n/2⌋ + ⌈c(T[D₂])/2⌉`. -/
theorem tree_total_dom_le_half_add_deg2_components {n : Nat} (G : SimpleGraph n)
    (hT : IsTree G) (hn : 2 < n) :
    totalDominationNumber G ≤ n / 2 + (deg2Components G + 1) / 2 := by
  sorry

/-- **Written on the Wall II — Conjecture 343** (Graffiti.pc, 18 February 2009):
If `T` is a tree on `n > 2` vertices with degree-2 vertices, then
`γ_t(T) ≤ A(Tᶜ) + ⌈c(T[D₂]) / 2⌉`. -/
theorem wowii_343 {n : Nat} (G : SimpleGraph n)
    (hT : IsTree G) (hn : 2 < n) (hD2 : ∃ v : Fin n, degree G v = 2) :
    totalDominationNumber G ≤
      annihilationNumber (complement G) + (deg2Components G + 1) / 2 := by
  sorry

end WOWII343
