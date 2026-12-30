# Second Adjacency Eigenvalue of Deterministic Apollonian Networks

**Resolution of MathOverflow #516405:** *Yes — $\lim_{m \to \infty} \theta_2(G_m) / 2^{m/2} = \sqrt{2}$.*

- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)
- **Target Conjecture:** MathOverflow #516405 (*"Second adjacency eigenvalue of Apollonian networks: is $\theta_2(G_m)/2^{m/2} \to \sqrt{2}$?"*, asked October 26, 2026 by Md. Rad Sarar Anando; 0 answers, 0 comments at audit time)
  - URL: `https://mathoverflow.net/questions/516405/second-adjacency-eigenvalue-of-apollonian-networks-is-theta-2g-m-2m-2-t`
- **Formalization:** `ApollonianSecondEigenvalue.lean` (Pure Lean 4 `v4.33.1`, zero Mathlib dependencies, zero custom axioms, 0 warnings, 0 `sorry`)

---

## 1. Problem Definition

Let $G_0 = K_4$ with outer triangle $a, b, c$ (vertices `0, 1, 2`) and central vertex $o$ (vertex `3`). For each generation $m \ge 1$, $G_m$ is obtained from $G_{m-1}$ by inserting one new vertex into every inner triangular face of $G_{m-1}$ and connecting it to the three corners of that face (the outer face $abc$ is never subdivided). Thus:
- $|V(G_m)| = (3^{m+1} + 5) / 2$,
- $\deg_{G_m}(a) = \deg_{G_m}(b) = \deg_{G_m}(c) = 2^{m+1} + 1$,
- $\deg_{G_m}(o) = 3 \cdot 2^m$.

Let $\theta_1(G_m) \ge \theta_2(G_m) \ge \dots \ge \theta_{N_m}(G_m)$ denote the adjacency eigenvalues of $G_m$. MathOverflow #516405 asks whether
$$\lim_{m \to \infty} \frac{\theta_2(G_m)}{2^{m/2}} = \sqrt{2}.$$

---

## 2. Proof Overview

We prove both sides unconditionally with explicit quantitative error terms:
$$\sqrt{2^{m+1} - m - 2} - \tfrac{3}{2} \;\le\; \theta_2(G_m) \;\le\; \sqrt{2^{m+1}} + 16m + 69 \qquad (m \ge 1),$$
which immediately yields $\theta_2(G_m) / 2^{m/2} \to \sqrt{2}$ as $m \to \infty$.

### 2.1 Upper Bound (`apollonian_upper_bound`)

By Cauchy interlacing (equivalently Courant–Fischer applied to the codimension-1 subspace $\{x : x_o = 0\}$),
$$\theta_2(G_m) \le \theta_1(G_m - o).$$
To bound $\theta_1(G_m - o)$, we construct an explicit positive weight certificate $w : V(G_m - o) \to \mathbb{Q}_{>0}$ and apply the Collatz–Wielandt quadratic-form inequality:
$$2 \sum_{uv \in E(G_m - o)} x_u x_v \le \sum_{v \in V(G_m - o)} \left(\frac{1}{w_v} \sum_{u \sim v} w_u\right) x_v^2.$$
For any rational $\lambda > 0$ with $2^{m+1} \le \lambda^2$ and $16m \le \lambda$:
- Set $w_a = w_b = w_c = 1$ (outer corners, vertices `0, 1, 2`).
- At each subdivision step $j \to j+1$, assign every newly inserted vertex $v$ inside face $(u, x, y)$ the genealogy-aware weight
  $$w_v = \frac{w_u + w_x + w_y}{\lambda}$$
  (treating $w_o = 0$ so edges to $o$ contribute $0$).

Tracking the exact degree/weight invariants across generations (`subdivide_old_vertex`, `subdivide_new_vertex`, `weightsAt_pos`, `apollonian_vertex_cw_bound`) proves that for every $v \in V(G_m) \setminus \{o\}$,
$$\frac{1}{w_v} \sum_{u \sim_{G_m - o} v} w_u \;\le\; \lambda + 16m + 68.$$
Consequently, for every vector $x : \mathbb{N} \to \mathbb{Q}$ with $x_o = x(3) = 0$,
$$Q_{G_m}(x) \le (\lambda + 16m + 68)\,\|x\|^2.$$

### 2.2 Lower Bound (`apollonian_lower_bound`)

We partition the non-outer vertices of $G_m$ into disjoint star neighborhoods around $a$ (`0`) and $b$ (`1`):
- $P_a$: vertices inserted at some generation $j \in \{1, \dots, m\}$ into an inner face containing $a$ (`0`) but **not** $b$ (`1`).
- $P_b$: vertices inserted at some generation $j \in \{1, \dots, m\}$ into an inner face containing $b$ (`1`) but **not** $a$ (`0`).

By exact face-count induction (`apollonian_face_counts`, `apollonian_side_counts`), at generation $j$ there is $c_{01}(j) = 1$ inner face containing both $a$ and $b$, and $c_0(j) = c_1(j) = 2^{j+1} - 1$ inner faces containing $a$ only (resp. $b$ only). Summing over $j = 0, \dots, m-1$ gives
$$|P_a| = |P_b| = \sum_{j=0}^{m-1} (2^{j+1} - 1) = 2^{m+1} - m - 2 =: D.$$
Moreover, no edge in $G_m$ connects $P_a$ to $P_b$ or $P_a$ to $b$ or $P_b$ to $a$ (`subdivide_clean_and_quad`), while every vertex in $P_a$ is adjacent to $a$ and every vertex in $P_b$ is adjacent to $b$ (and $(a, b) \in E(G_m)$).

Let $s = \lfloor \sqrt{D} \rfloor$, and define two disjointly supported (hence orthogonal) nonzero vectors:
$$x_A = s\,e_a + \mathbf{1}_{P_a}, \qquad x_B = s\,e_b + \mathbf{1}_{P_b}.$$
For all $\alpha, \beta \in \mathbb{Q}$:
- $\langle x_A, x_B \rangle = 0$ (`innerProd_xA_xB`),
- $\|\alpha x_A + \beta x_B\|^2 = (\alpha^2 + \beta^2)(s^2 + D)$ (`normSq_xA_xB_lincomb`),
- $Q_{G_m}(\alpha x_A + \beta x_B) \ge 2\alpha\beta s^2 + 2(\alpha^2 + \beta^2) D s \ge (\alpha^2 + \beta^2)(2Ds - s^2) \ge (s - \tfrac{1}{2})\,\|\alpha x_A + \beta x_B\|^2$ (`apollonian_lower_bound`).

By Courant–Fischer on the 2-dimensional subspace $\operatorname{span}\{x_A, x_B\}$, $\theta_2(G_m) \ge s - \tfrac{1}{2} = \lfloor \sqrt{2^{m+1} - m - 2} \rfloor - \tfrac{1}{2}$.

### 2.3 Asymptotic Limit (`apollonian_second_eigenvalue_limit`)

Combining `apollonian_upper_bound` and `apollonian_lower_bound` proves that for every rational $\varepsilon > 0$, there exists $M \in \mathbb{N}$ such that for all $m \ge M$ there exist $L, U \in \mathbb{Q}_{>0}$ with $(2 - \varepsilon)2^m < L^2$, $U^2 < (2 + \varepsilon)2^m$, the codimension-1 quadratic-form upper bound $U$, and the 2-dimensional orthogonal subspace lower bound $L$.

---

## 3. Lean 4 Verification Summary

- **File:** `ApollonianSecondEigenvalue.lean` (2,726 lines)
- **Toolchain:** `leanprover/lean4:v4.33.1` (Pure Lean 4 Core, zero external libraries)
- **Exit Code:** `0` (`0` errors, `0` warnings, `0` `sorry`/`admit`/`native_decide`/`implemented_by`)
- **Axioms (verbatim `#print axioms`):**
  - `ApollonianEigenvalue.apollonian_upper_bound`: `[propext, Classical.choice, Quot.sound]`
  - `ApollonianEigenvalue.apollonian_lower_bound`: `[propext, Classical.choice, Quot.sound]`
  - `ApollonianEigenvalue.apollonian_second_eigenvalue_limit`: `[propext, Classical.choice, Quot.sound]`
