# Formal Refutation of MathOverflow #487821 (Pure Lean 4 v4.33.1)

- **Problem:** [MathOverflow #487821 — *An invertibility property of submatrices of a matrix*](https://mathoverflow.net/questions/487821/an-invertibility-property-of-submatrices-of-a-matrix)
- **Author:** Shlok Bendkule (ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387), GitHub: [l4rp7](https://github.com/l4rp7))
- **Status:** **DISPROVED** at $r = 3, n = 32$ (both the literal conjecture and Will Sawin's column-scaled version), with a companion proof that the column-scaled characterization holds for $r = 2$.
- **Verification:** Pure Lean 4 `v4.33.1`, zero Mathlib, exit `0`, `0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`, standard axioms only (`[propext, Quot.sound]`).

## Statement & Resolution

MathOverflow #487821 asks whether a rank-$r$ matrix $M \in \mathbb{F}_q^{r \times q}$ ($r \le q$) whose leading $k \times q$ submatrices have all $k \times k$ minors invertible (for every $1 \le k \le r$) must take the form $M_{ij} = \phi_i(z_j)$ (or, as corrected by Will Sawin in the comments, $M_{ij} = c_j \phi_i(z_j)$) for a basis $\phi_0, \dots, \phi_{r-1}$ of $\mathbb{F}_q[T]_{\le r-1}$ and distinct $z_1, \dots, z_q \in \mathbb{F}_q$.

For $r = 3$ and $q = 32$, we construct the finite field $\mathbb{F}_{32} = \mathbb{F}_2[t]/(t^5 + t^2 + 1)$ from scratch and define $M \in \mathbb{F}_{32}^{3 \times 32}$ with columns $(1, x, x^4)^T$ for $x \in \mathbb{F}_{32}$ (a Segre translation oval in $\mathrm{PG}(2, 32)$):

1. **All leading $k \times k$ minors are invertible ($k = 1, 2, 3$):**
   - $k = 1$: $M_{0,x} = 1 \neq 0$.
   - $k = 2$: $\det \begin{pmatrix} 1 & 1 \\ x & y \end{pmatrix} = y + x \neq 0$ for $x \neq y$.
   - $k = 3$: In characteristic 2, $(a+b)^4 = a^4 + b^4$, yielding the exact algebraic factorization
     $$\det \begin{pmatrix} 1 & 1 & 1 \\ x & y & z \\ x^4 & y^4 & z^4 \end{pmatrix} = (y + x)(z + x)\bigl((z + x)^3 + (y + x)^3\bigr) \neq 0,$$
     because $a \mapsto a^3$ is bijective on $\mathbb{F}_{32}$ with inverse $a \mapsto a^{21}$ ($(a^3)^{21} = a^{63} = a$).
2. **No basis representation exists (even with arbitrary column scalars $s(x)$ and arbitrary $z(x)$):**
   If $M_{i,x} = s(x)\phi_i(z(x))$ with basis coefficient matrix $B$ ($\det B = D \neq 0$), applying the classical adjugate $A = \operatorname{adj}(B)$ yields $w(x) = A(1, x, x^4)^T = s(x)D(1, z(x), z(x)^2)^T$, so the homogeneous quadratic form $Q(X, Y, Z) = (A_0 \cdot \mathbf{X})(A_2 \cdot \mathbf{X}) + (A_1 \cdot \mathbf{X})^2$ vanishes on $(1, x, x^4)$ for all $x \in \mathbb{F}_{32}$. Expanding in characteristic 2 gives a linear combination of $\{1, x, x^2, x^4, x^5, x^8\}$ vanishing on all of $\mathbb{F}_{32}$; inverting the $6 \times 6$ evaluation matrix on $\{0, 1, 2, 4, 8, 16\}$ forces all six coefficients of $Q$ to vanish identically. Yet evaluating $Q$ at $(B_{01}, B_{11}, B_{21})^T$ gives $0 \cdot 0 + D^2 = D^2 \neq 0$, contradiction.
3. **Companion positive result ($r = 2$):** `MO487821.mo_487821_r2_holds` formalizes Will Sawin's positive characterization for $r = 2$.

## Verification Command

```bash
elan run leanprover/lean4:v4.33.1 lean submatrix_invertibility_mo487821_disproof.lean
```
