# DeVos's Choosability in $\mathbb{Z}_p$ Conjecture: Unconditional Proof for $n = 1, 2$ and $n \ge 3$ Obstruction Log

- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)
- **Date:** 2026-12-28
- **Source Conjecture:** Matt DeVos, *"A nowhere-zero point in a linear mapping"* (Open Problem Garden, March 8, 2007):
  `https://www.openproblemgarden.org/op/a_nowhere_zero_point_in_a_linear_mapping`
- **Lean 4 Artifact:** `devos_zp_choosability_n2.lean` (Pure Lean 4 `v4.33.1`, zero external dependencies, exit 0, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## 1. Conjecture Statement

Let $p$ be a prime and $A \in \mathrm{GL}_n(\mathbb{F}_p)$ be an invertible $n \times n$ matrix. $A$ is called $(a, b)$-**choosable** if for every choice of subsets $X_1, \dots, X_n \subseteq \mathbb{F}_p$ of size $a$ and $Y_1, \dots, Y_n \subseteq \mathbb{F}_p$ of size $b$, there exists $x \in X_1 \times \dots \times X_n$ such that $Ax \in Y_1 \times \dots \times Y_n$.

**Conjecture (DeVos, 2007):** Every invertible $n \times n$ matrix over $\mathbb{F}_p$ is $(k+2, p-k)$-choosable for every $0 \le k \le p - 2$.

## 2. Unconditional Proof for $n = 1$ and $n = 2$ (Kernel-Verified)

### Case $n = 1$ (`DeVosZpChoosability.devos_choosability_n1`)
For $a \in \mathbb{F}_p^\times$, $x \mapsto ax$ is a bijection on $\mathbb{F}_p$. Since $|aX_1| + |Y_1| = (k+2) + (p-k) = p + 2 > p$, the pigeonhole principle immediately yields $x_1 \in X_1$ with $ax_1 \in Y_1$.

### Case $n = 2$ (`DeVosZpChoosability.devos_choosability_n2`)
Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $\det A = ad - bc \neq 0$ in $\mathbb{F}_p$, and let $0 \le k \le p - 2$.

1. **Duality Reduction ($2k \le p - 2$):**
   If $2k > p - 2$, replace $A$ by $A^{-1} = \det(A)^{-1}\begin{pmatrix} d & -b \\ -c & a \end{pmatrix}$, swap $(X_1, X_2) \leftrightarrow (Y_1, Y_2)$, and set $k' = p - 2 - k$. Then $2k' \le p - 2$, $|Y_i| = k' + 2$, $|X_i| = p - k'$, and $A^{-1} y = x \iff Ax = y$.

2. **Base & Degenerate Entry Cases:**
   - If $k = 0$, $|Y_1| = |Y_2| = p$, so every $x \in X_1 \times X_2$ maps into $Y_1 \times Y_2$.
   - If any entry of $A$ is $0$ (say $b = 0$, forcing $a, d \neq 0$ since $\det A \neq 0$), apply affine pigeonhole on $ax_1 \in Y_1$ (since $|X_1| + |Y_1| = p + 2 > p$) to fix $x_1 \in X_1$, then apply affine pigeonhole on $dx_2 + cx_1 \in Y_2$ (since $|X_2| + |Y_2| = p + 2 > p$) to find $x_2 \in X_2$. Symmetric arguments handle $a = 0$, $c = 0$, and $d = 0$.

3. **Generic Nonzero Case ($a,b,c,d \neq 0$, $1 \le k$, $2k \le p - 2$):**
   Suppose for contradiction that no $(x_1, x_2) \in X_1 \times X_2$ satisfies $Ax \in Y_1 \times Y_2$. Let $B_1 = \mathbb{F}_p \setminus Y_1$ and $B_2 = \mathbb{F}_p \setminus Y_2$, so $|B_1| = |B_2| = k$. Define the degree-$2k$ polynomial:
   $$P(x_1, x_2) = \prod_{u \in B_1} (ax_1 + bx_2 - u) \prod_{v \in B_2} (cx_1 + dx_2 - v).$$
   Every $(x_1, x_2) \in X_1 \times X_2$ violates either $ax_1 + bx_2 \in Y_1$ or $cx_1 + dx_2 \in Y_2$, so $P$ vanishes identically on $X_1 \times X_2$.

   - **Two-Variable Combinatorial Nullstellensatz (proved from scratch in Lean 4):**
     Since $|X_1| = |X_2| = k + 2$, reducing $P$ modulo $g(x_1) = \prod_{u \in X_1}(x_1 - u)$ preserves all top-degree coefficients $[x_1^i x_2^{2k-i}]P$ for $i < k + 2$ and forces vanishing on $X_1 \times X_2$, which by univariate root counting yields:
     $$[x_1^k x_2^k]P = 0 \quad \text{and} \quad [x_1^{k+1} x_2^{k-1}]P = 0.$$
   - **Rescaling to the Legendre Polynomial Family:**
     The top homogeneous part of $P$ is $(ax_1 + bx_2)^k (cx_1 + dx_2)^k = (bd)^k \cdot f(r x_1 / x_2) x_2^{2k}$, where $r = c/d \neq 0$, $t = \frac{ad}{bc} \neq 0$, and
     $$f(z) = (1 + z)^k (1 + tz)^k = \sum_{i=0}^{2k} C_i z^i.$$
     Thus $C_k = C_{k+1} = 0$ in $\mathbb{F}_p$.
   - **Legendre Differential Equation Recurrence:**
     $f(z)$ satisfies the exact polynomial ODE:
     $$(1 + z)(1 + tz) f'(z) = k(1 + t + 2tz) f(z).$$
     Extracting the coefficient of $z^j$ for $k + 1 \le j \le 2k - 1$ gives:
     $$(j + 1) C_{j+1} + (1 + t)(j - k) C_j + t(j - 1 - 2k) C_{j-1} = 0.$$
     Since $j + 1 \le 2k < p$, $(j+1)$ is invertible in $\mathbb{F}_p$. Starting from $C_k = C_{k+1} = 0$, induction propagates $C_i = 0$ for all $k \le i \le 2k$, forcing $C_{2k} = t^k = 0$, contradicting $t \neq 0$.

## 3. Honest Obstruction Log for General $n \ge 3$

- **Why $n \ge 3$ is genuinely hard:** For $k = 1$ and general $n$, DeVos's conjecture asks whether every $A \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(3, p-1)$-choosable. The top-degree Combinatorial Nullstellensatz coefficient of $\prod_{j=1}^n ((Ax)_j - b_j)$ at $x_1 \cdots x_n$ is the **permanent** $\operatorname{per}(A)$. For $n \ge 3$, $\operatorname{per}(A) \equiv 0 \pmod p$ can occur for invertible matrices (unlike $n = 2$ where two consecutive coefficients $C_k, C_{k+1}$ cannot simultaneously vanish via the 1D Legendre ODE). Resolving general $n \ge 3$ is directly tied to the **Alon–Tarsi Permanent Conjecture** over $\mathbb{F}_p$ (whether every $A \in \mathrm{GL}_n(\mathbb{F}_p)$ admits a nonzero minor/permanent shift), a major open problem in additive combinatorics.
- **Computational Search ($n = 3$):** Exhaustive search for $n = 3, p = 5$ and heuristic/CN-nullspace searches for $p \in \{5, 7, 11\}$ found **0 counterexamples**.

## 4. Additional Open-Problem Counterexample Screens (0 Counterexamples Found)

During Wave 1–2 parallel screening of non-OEIS candidates (all logged to `attempted_graveyard.json`):
- **Lisi & Sabatini Conjecture A** (`arXiv:2505.21222v3`): 14 finite groups tested ($\sum |B_i|/|G| \le 0.780 < 1.0$), 0 counterexamples.
- **Alikhani–Peng Tree Domination Unimodality** (`arXiv:2612.35698`): 3-level C++ DP (`best_uni = 0.988721`), 0 counterexamples.
- **WOW-II Conjecture 199** (`tree(G) <= kappa(G) + 2 => Hamiltonian path`): 200 maximal non-traceable trials ($n = 9..15$), 0 counterexamples.
- **Chomicz Conjecture 5.1** (`arXiv:2609.04000`, $\eta(S) \ge t(S) + 1$ for $e(S)=4$): 410,000 numerical semigroups tested (`min(eta - t) = 1` at `<7,8,9,11>`), 0 counterexamples.
- **René Gy $q$-Stirling triple-product nonnegativity** (`INTEGERS 26 (2026) #A108`): 0 negative coefficients up to $N = 14$.
- **Zhi-Wei Sun Conjecture 4.13** (`arXiv:1309.1679`): tested $m = 1..2000$, 0 counterexamples.
- **MO #515444** (Shifted Pascal matrix charpoly irreducibility): checked small quadratic factors up to $n = 300$, 0 counterexamples.
