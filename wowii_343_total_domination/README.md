# Written on the Wall II — Conjecture 343 (Lean 4.36.0)

**Author:** Shlok Bendkule (ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387), GitHub: [@l4rp7](https://github.com/l4rp7))  
**Toolchain:** `leanprover/lean4:v4.36.0` (Zero-Mathlib, pure core `Init`)  
**Source:** E. DeLaViña, *Written on the Wall II — Conjectures of Graffiti.pc*, Conjecture 343 (posed 18 February 2009), Definitions 31, 89, 94, 117.

## Main Results Formalized

1. **`WOWII343.annihilationNumber_ge_half`**: For every finite simple graph $G$ on $n$ vertices,
   $$A(G) \ge \lfloor n/2 \rfloor.$$
2. **`WOWII343.nonpath_tree_two_mul_total_dom_le`**: For every non-path finite tree $T$ on $n > 2$ vertices ($\Delta(T) \ge 3$),
   $$2\gamma_t(T) \le n + c(T[D_2]).$$
3. **`WOWII343.tree_total_dom_le_half_add_deg2_components`**: For every finite tree $T$ on $n > 2$ vertices,
   $$\gamma_t(T) \le \lfloor n/2 \rfloor + \left\lceil \frac{c(T[D_2])}{2} \right\rceil.$$
   This bound is sharp on paths $P_{4q+2}$ and on subdivided stars $S_{2m}^{(3)}$ ($n = 6m+1$, $c(T[D_2]) = 2m$, $\gamma_t = 4m$).
4. **`WOWII343.wowii_343`** (**Written on the Wall II Conjecture 343**): For every finite tree $T$ on $n > 2$ vertices with degree-2 vertices,
   $$\gamma_t(T) \le A(\overline{T}) + \left\lceil \frac{c(T[D_2])}{2} \right\rceil.$$

## Proof Architecture

- **Universal Annihilation Lower Bound**: By the handshaking lemma ($\sum d_i = 2m$) and monotonicity of the sorted degree sequence $d_1 \le \dots \le d_n$, $2\sum_{i=1}^{\lfloor n/2 \rfloor} d_i \le \sum_{i=1}^n d_i = 2m$, hence $A(G) \ge \lfloor n/2 \rfloor$.
- **Non-Path Trees ($\Delta(T) \ge 3$)**: Root $T$ at a vertex $r$ with $\deg_T(r) \ge 3$. Each connected component of $T[D_2]$ has a unique minimum-depth vertex $v$ with $\deg_T(v)=2$ and $\deg_T(\mathrm{par}(v)) \ne 2$. Defining the subtree potential $\Phi(u) = |V(T_u)| + |\{w \in V(T_u)\setminus\{u\} : \deg_T(w)=2 \wedge \deg_T(\mathrm{par}(w)) \ne 2\}|$, a 4-state partial total-domination dynamic program normalized by $2|D| - \Phi(u)$ closes over a finite invariant automaton ($S_1$ for leaves, 4 types $S_2$ for degree-2 nodes, 3 types $S_3$ for branching nodes), yielding $\min(t_1(r), t_3(r)) \le 0$, i.e. $2\gamma_t(T) \le n + c(T[D_2])$.
- **Path Trees ($\Delta(T) \le 2, n > 2$)**: Rooting at a leaf induces a bijection between vertices and depths $\{0, \dots, n-1\}$ with $c(T[D_2]) \ge 1$, and the explicit 4-periodic set $\{d : d \equiv 1, 2 \pmod 4 \text{ or } d = n-2\}$ totally dominates $T$ with size $\le \lfloor n/2 \rfloor + 1$.

## Kernel & Axiom Verification

```text
'WOWII343.annihilationNumber_ge_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'WOWII343.nonpath_tree_two_mul_total_dom_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WOWII343.tree_total_dom_le_half_add_deg2_components' depends on axioms: [propext, Classical.choice, Quot.sound]
'WOWII343.wowii_343' depends on axioms: [propext, Classical.choice, Quot.sound]
```
