# Elementary Resolution of Kourovka Notebook Problem 21.2 for the Infinite Family $\mathrm{PSL}(2, 2^f)$

**Author:** Shlok Bendkule (ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387), GitHub: [@l4rp7](https://github.com/l4rp7))  
**Formalization:** Pure Lean 4 (`v4.33.1`, zero Mathlib, zero external dependencies, 4,744 lines, exit `0`, standard axioms only)  
**Target Problem:** Kourovka Notebook Problem 21.2 (M. Amiri, 2026)

---

## 1. Problem Statement

**Kourovka Notebook Problem 21.2** (*Unsolved Problems in Group Theory*, 21st Edition, 2026, posed by M. Amiri):

> Let $S$ be a finite simple group, and let $G$ be a finite group for which there exists a bijection $f : G \to S$ such that $|x|$ divides $|f(x)|$ for all $x \in G$. Must $G$ necessarily be simple?

Unlike classical spectrum-and-order recognition (Kourovka 12.39, solved by Vasil'ev–Grechkoseeva–Mazurov in 2009 using the Classification of Finite Simple Groups), Problem 21.2 permits **strict divisibility** $|x| \mid |f(x)|$, so $G$ need not share the same element-order spectrum $\omega(G)$ or order multisets as $S$.

---

## 2. Main Results Verified in Pure Lean 4

All theorems below are formally proved from first principles in `kourovka_21_2_psl2_even.lean` using only core Lean 4 (`v4.33.1`, standard axioms `propext`, `Classical.choice`, `Quot.sound`), with **zero CFSG**, **zero Sylow theory**, and **zero character theory**:

1. **Main Theorem (`kourovka_21_2_psl2_even`) — Complete Resolution for $\mathrm{PSL}(2, 2^f)$ ($f \ge 2$):**
   For every finite field $F$ of characteristic $2$ and cardinality $q = 2^f$ ($f \ge 2$), and every finite group $G$ admitting a bijection $f : G \to \mathrm{SL}_2(F) = \mathrm{PSL}(2, 2^f)$ with $|x| \mid |f(x)|$ for all $x \in G$, **$G$ is necessarily simple**.
2. **Partition-Level Generalization (`kourovka_21_2_of_psl2_even_partition`):**
   More generally, if $S$ is any finite group of order $q(q-1)(q+1)$ ($q = 2^f \ge 4$) whose non-identity elements have orders either equal to $2$, dividing $q-1$, or dividing $q+1$, with exactly $q^2 - 1$ involutions, then any finite group $G$ strongly dominated by $S$ is simple.
3. **Algebraic Realization (`sl2_finfield2_order_partition`):**
   Every matrix group $\mathrm{SL}_2(F)$ over a finite field $F$ of characteristic $2$ and order $q = 2^f \ge 4$ satisfies the exact $\mathrm{PSL}(2, 2^f)$ order partition. Proved via Cayley–Hamilton ($M^2 = \operatorname{tr}(M) M + I$), the quadratic algebra $F[X]/(X^2 + tX + 1)$, a self-contained Ruffini polynomial root bound, and the Frobenius automorphism $\alpha^q = \alpha^{-1}$.
4. **Abelian Simple Groups (`kourovka_21_2_prime_order`):**
   For every prime-order simple group $S \cong C_p$, every finite group $G$ strongly dominated by $S$ is simple.
5. **Concrete Non-Vacuity Corollaries (`kourovka_21_2_A5`, `kourovka_21_2_PSL2_8`):**
   Explicit finite-field instances `F4` ($\mathbb{F}_4$, $|S| = 60$, $\mathrm{PSL}(2,4) \cong A_5$) and `F8` ($\mathbb{F}_8$, $|S| = 504$, $\mathrm{PSL}(2,8)$) witness non-vacuity of `FinField2` and `SL2`.
6. **Eight General Unconditional Structural Obstructions:**
   For arbitrary finite groups $G, S$ with a strong order-dividing bijection $f : G \to S$:
   - Order equality $|G| = |S|$ (`strongDom_card_eq`)
   - Identity preservation $f(1) = 1$ (`strongDom_map_one`)
   - Spectrum inclusion $\omega(G) \subseteq \omega(S)$ (`strongDom_spectrum_subset`)
   - Prime-divisor set equality $\pi(G) = \pi(S)$ (`strongDom_prime_set_eq`)
   - Gruenberg–Kegel prime graph inclusion $\Gamma(G) \subseteq \Gamma(S)$ (`strongDom_prime_graph_subgraph`)
   - Upward-closed divisor-set upper bounds (`strongDom_upper_set_bound`)
   - Torsion lower bounds $|\{x \in G : x^d = 1\}| \ge |\{y \in S : y^d = 1\}|$ (`strongDom_torsion_ge`)
   - Power-sum order dominance $\psi_k(G) \le \psi_k(S)$ (`strongDom_psi_pow_le`)

---

## 3. Proof Overview

Let $q = 2^f \ge 4$ and let $f : G \to S = \mathrm{SL}_2(\mathbb{F}_q)$ satisfy $|x| \mid |f(x)|$.

1. **Three-Bucket Coprime Order Rigidity:**
   The three divisor buckets $D_2 = \{2\}$, $D_- = \{d > 1 : d \mid q-1\}$, and $D_+ = \{d > 1 : d \mid q+1\}$ are pairwise disjoint because $\gcd(q, q-1) = \gcd(q, q+1) = \gcd(q-1, q+1) = 1$. Since $f$ is a bijection with $|x| \mid |f(x)|$, it maps each bucket of $G$ injectively into the corresponding bucket of $S$. Because the three buckets partition all $|G|-1 = |S|-1$ non-identity elements, each bucket has **exact equal cardinality** in $G$ and $S$; in particular, $G$ has exactly $q^2 - 1$ involutions.
2. **Centralizers & Conjugacy Classes via McKay's Cauchy Theorem:**
   For any involution $x \in G$, no odd prime divides $|C_G(x)|$ (otherwise Cauchy's theorem yields an element $y \in C_G(x)$ of odd prime order $p$, giving an element $xy$ of order $2p \notin D_2 \cup D_- \cup D_+$). Hence $|C_G(x)| \mid q$, so $|x^G| = |G|/|C_G(x)| \ge q^2 - 1$. Since every conjugate of $x$ is an involution and there are only $q^2 - 1$ involutions in $G$, **all $q^2 - 1$ involutions form a single conjugacy class** and $|C_G(x)| = q$. By the same coprime-commuting argument, $q(q+1) \mid |x^G|$ for all $x \in D_-$ and $q(q-1) \mid |x^G|$ for all $x \in D_+$.
3. **Eliminating Proper Non-Trivial Normal Subgroups $N \trianglelefteq G$:**
   Since $N$ is a union of conjugacy classes, $|N \cap D_-| = a\,q(q+1)$ and $|N \cap D_+| = b\,q(q-1)$ for integers $a, b \ge 0$.
   - **Case 1 ($N$ contains no involution):** Then $2 \nmid |N|$, so $|N| \mid (q-1)(q+1) = q^2 - 1$, while $|N| = 1 + a\,q(q+1) + b\,q(q-1)$. Since $q \ge 4$, $a \ge 1$ gives $|N| > q^2 - 1$, $b \ge 2$ gives $|N| > q^2 - 1$, and $b = 1$ gives $|N| = q^2 - q + 1 \in (\frac{q^2-1}{2}, q^2-1)$, which cannot divide $q^2 - 1$. Thus $a = b = 0$ and $|N| = 1$.
   - **Case 2 ($N$ contains an involution $x_0$):** Because all involutions are conjugate, $N$ contains all $q^2 - 1$ involutions, so $|N| = q(q + a(q+1) + b(q-1))$. Let $P = C_G(x_0)$ (an elementary abelian subgroup of order $q$, hence $P \subseteq N$, and $C_G(y) = P$ for every $y \in P \setminus \{1\}$). Define $M = \{g \in G : g x_0 g^{-1} \in P\} = N_G(P)$. Conjugation fibers over $P \setminus \{1\}$ show $|M| = q(q-1)$. Setting $r = [N \cap M : P] \mid q - 1$ and $k = [N : N \cap M] = |NM|/|M| \mid q + 1$, we have $k > 1$ (since $|N| \ge q^2 > q(q-1) = |M|$) and $kr = q + a(q+1) + b(q-1)$.
     - Reducing modulo $k$ gives $k \mid 2b + 1 \implies 2b \ge k - 1$.
     - Reducing modulo $r$ gives $r \mid 2a + 1 \implies 2a \ge r - 1$.
     - Substituting into $2kr = 2q + 2a(q+1) + 2b(q-1)$ yields $r(q+1) + k(q-1) \le 2kr$.
     - Since $k \mid q + 1$ and $q + 1$ is odd, if $k < q + 1$ then $q + 1 \ge 3k$, giving $3kr < r(q+1) + k(q-1) \le 2kr$, impossible! Hence $k = q + 1$, which immediately forces $r \ge q - 1$, so $r = q - 1$ and $|N| = q(q-1)(q+1) = |G|$.

---

## 4. Verification Instructions

```bash
lean kourovka_21_2_psl2_even.lean
```

Verified with `leanprover/lean4:v4.33.1`:
- Exit code `0`, `0` errors, `0` warnings.
- Zero `sorry`, `admit`, custom `axiom`, `native_decide`, or external imports.
- See `axioms_receipt.txt` for verbatim `#print axioms` output and `SHA256SUMS.txt` for file integrity hashes.
