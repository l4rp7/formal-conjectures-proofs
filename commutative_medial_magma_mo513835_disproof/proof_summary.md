# Disproof of Fabius Wiesner's Conjecture on Finite Commutative Medial Magmas (MathOverflow #513835)

- **Author:** Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: `l4rp7`)
- **Date:** 2026-12-28
- **Target:** [MathOverflow #513835](https://mathoverflow.net/questions/513835/conjecture-on-finite-medial-entropic-magmas) (Fabius Wiesner, Aug 2, 2026)
- **Status:** Disproved and kernel-verified in Pure Lean 4 (`v4.33.1`, zero external dependencies, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).

## Conjecture Statement (Verbatim)

For a finite magma $S$ and elements $a, b \in S$, let
$$R_S(a, b) = \{(x, y) \in S \times S : x \neq b,\; y \neq a,\; ax = by\},$$
let $r_S(a, b)$ be the maximum size of a matching $\{(x_1, y_1), \dots, (x_m, y_m)\} \subseteq R_S(a, b)$ with pairwise distinct $x_i$ and pairwise distinct $y_i$, and let
$$r(S) = \sup\{r_S(a, b) : a, b \in S,\; a \neq b\}.$$
Wiesner conjectured that every finite commutative medial (entropic) magma $S$ of order $n \ge 1$ — satisfying $xy = yx$ and $(xy)(uv) = (xu)(yv)$ — satisfies $r(S) \ge \lfloor (n - 1) / 2 \rfloor$.

## Main Disproof Result

**Theorem (`MO513835Disproof.mo513835_disproof`).** The conjecture is **false**. There exists a finite commutative medial magma $S$ of order $n = 29$ such that for all distinct $a, b \in S$ and every valid matching $L \subseteq R_S(a, b)$,
$$|L| \le 13 < 14 = \left\lfloor \frac{29 - 1}{2} \right\rfloor.$$

## Proof Structure

1. **Exact Histogram-Intersection Bound:** Because $R_S(a, b)$ decomposes into disjoint complete bipartite components indexed by the shared product value $z = ax = by$, every valid matching satisfies
   $$|L| \le \sum_{z \in S} \min\bigl(|\{x \neq b : ax = z\}|,\; |\{y \neq a : by = z\}|\bigr).$$
2. **2-Step Nilpotent Commutative Medial Construction:** Let $Z = \{0, \dots, 10\} \subset \{0, \dots, 28\}$. Any commutative magma with $S \cdot S \subseteq Z$ and $Z \cdot Z = \{0\}$ is automatically medial, since both $(xy)(uv)$ and $(xu)(yv)$ lie in $Z \cdot Z = \{0\}$.
3. **Order-29 Counterexample:** We exhibit an explicit symmetric $29 \times 29$ Cayley table `table29` with image in $Z = \{0, \dots, 10\}$ and $Z \cdot Z = \{0\}$. Across all $\binom{29}{2} = 406$ unordered pairs of distinct elements, the maximum matching size is $r(S) = 13 < 14$ (value distribution: `{1:5, 2:10, 3:13, 4:29, 5:24, 6:26, 7:24, 8:26, 9:24, 10:26, 11:32, 12:53, 13:114}`).
4. **Bonus Small-Order Verification:** Independent CNF + König encoding via CaDiCaL exhaustively verified that no counterexample exists for $n = 7$ (26.20s) or $n = 8$ (120.88s), extending the proposer's $n \le 6$ bound to $n \le 8$.

## Reproducibility

```bash
lean commutative_medial_magma_mo513835_disproof.lean
```
Expected output:
```text
'MO513835Disproof.mo513835_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```
