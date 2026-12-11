# Erdős Problem #153: Unconditional Lower Bound $\liminf_{n \to \infty} f(n) > 28$ and Near-Extremal Logarithmic Divergence for Sumset Gap Squares of Sidon Sets

- **Author**: Shlok Bendkule (ORCID: `0009-0004-8376-4387`)
- **Date**: December 11, 2026
- **Problem**: Erdős Problem #153 (Erdős–Sárközy–Sós 1994) — For a finite Sidon set $A \subset \mathbb{Z}$ of size $n$ with sumset $A + A = \{s_1 < s_2 < \dots < s_t\}$ ($t = \binom{n+1}{2}$), let
  $$F(A) := \frac{1}{t} \sum_{i=1}^{t-1} (s_{i+1} - s_i)^2, \qquad f(n) := \min_{|A| = n,\; A \text{ Sidon}} F(A).$$
  Does $f(n) \to \infty$ as $n \to \infty$?
- **Status**: Open (zero submitted attempts on `erdosproblemaday.com/problem/153`)
- **Verifier**: `verify_erdos_153.py` (100% exact integer/rational verification)

---

## 1. Prior-Art Audit & Main Results

Erdős Problem #153 was posed by Erdős, Sárközy, and Sós (*On sum sets of Sidon sets I*, J. Number Theory 47 (1994), 329–347). Let $A = \{a_1 < \dots < a_n\} \subset \mathbb{Z}$ be a Sidon set with diameter $D = a_n - a_1 \ge n^2 - O(n^{3/2})$. Applying Cauchy–Schwarz directly to $\sum_{i=1}^{t-1} (s_{i+1} - s_i) = 2D$ gives the classical baseline:
$$F(A) \ge \frac{(2D)^2}{t(t-1)} = 16 \left(\frac{D}{n^2}\right)^2 (1 - o(1)) \implies \liminf_{n \to \infty} f(n) \ge 16.$$

Prior-art URLs checked on December 11, 2026:
- `https://erdosproblemaday.com/problem/153` (Open; zero submitted attempts)
- `https://eudml.org/doc/206924` (I. Z. Ruzsa, *Sumsets of Sidon sets*, Acta Arith. 77.4 (1996), 353–359)
- `https://real.mtak.hu/110604/` (Erdős–Sárközy–Sós 1994)
- `https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.1239/` (Ortega–Prendiville 2023)

No prior quantitative improvement over the classical constant $16$ and no prior near-extremal divergence theorem for $F(A)$ appear in the literature. We prove two main theorems by an entirely elementary finite-$n$ method combining weighted Riemann-sum Cauchy–Schwarz, sliding-window $L^2$ Sidon stability, and finite-rank Legendre–Hankel duality:

### Theorem 1 (Unconditional Strict Lower Bound $> 28$)
$$\liminf_{n \to \infty} f(n) \ge \frac{78553515076}{2804263935} = 28.0121689316\dots > 28,$$
improving the classical Cauchy–Schwarz constant $16$ by more than $+75\%$.

### Theorem 2 (Quantitative Near-Extremal Logarithmic Divergence)
For every finite Sidon set $A \subset [0, D]$ of size $n \ge 100$ with $D = (1 + \varepsilon) n^2$, letting $\varepsilon_+ := \max(\varepsilon, 0)$, we have
$$F(A) = \frac{1}{t}\sum_{i=1}^{t-1} (s_{i+1} - s_i)^2 \ge 8 \ln\!\left(\frac{1}{\varepsilon_+ + 6 n^{-1/2}}\right) - 45.$$
In particular:
1. **Partial Resolution of Erdős #153**: For every sequence of near-extremal Sidon sets with $D(A_n) = (1 + o(1)) n^2$, we have $F(A_n) \to \infty$ as $n \to \infty$.
2. **Sharp Leading Constant for Extremal Constructions**: For every extremal Sidon set with $D = (1 + O(n^{-1/2})) n^2$ (including all Singer, Bose–Chowla, and Ruzsa constructions), $F(A) \ge 4 \ln n - O(1)$, matching the exact Jensen-optimal constant $8$ for the triangular sumset density $w(y) = 1 - |y - 1|$.

---

## 2. Elementary Finite-$n$ Boxcar Smoothing and Sidon $L^2$ Stability

By translation invariance, we assume throughout that $A = \{a_1 < a_2 < \dots < a_n\} \subset \mathbb{Z}$ satisfies $a_1 = 0$ and $a_n = D$, so $s_1 = 0$, $s_t = 2D$, and $t = \frac{n(n+1)}{2}$. Set $\alpha := D / n^2$.

### Lemma 1 (Sliding-Window $L^2$ Stability for Sidon Sets)
Let $A \subset [0, D]$ be a Sidon set of size $n \ge 2$, fix an integer $L \ge 1$, and set $D' := D + L$. Define the step function $p: [0, 1] \to \mathbb{R}_{\ge 0}$ by
$$p(x) := \frac{D'}{n L} \sum_{a \in A} \mathbf{1}_{a \le \lfloor D' x \rfloor < a + L} \qquad (x \in [0, 1)), \qquad p(1) := 0.$$
Then:
1. **Exact normalization**: $\displaystyle \int_0^1 p(x)\,dx = 1$.
2. **Sidon $L^2$ bound**:
   $$\int_0^1 p(x)^2\,dx \le \frac{D'}{n^2}\left(1 - \frac{1}{L} + \frac{n}{L}\right) \le \frac{D + L}{n^2}\left(1 + \frac{n}{L}\right).$$
3. **Self-contained diameter lower bound**: $D + L \ge \dfrac{n^2}{1 + n/L}$; in particular, choosing $L = \lfloor n^{3/2} \rfloor$, for all $n \ge 100$ we have $D' \ge 0.8998\, n^2$ and $D \ge 0.7998\, n^2$.

**Proof.**
1. For each $a \in A \subset [0, D]$, the set $\{u \in \mathbb{Z} : a \le u < a + L\}$ consists of exactly $L$ integers, all lying in $\{0, 1, \dots, D' - 1\}$. Integrating the step function $p$ over each subinterval $[u/D', (u+1)/D']$ gives
   $$\int_0^1 p(x)\,dx = \frac{1}{D'} \sum_{u=0}^{D'-1} \frac{D'}{nL} \sum_{a \in A} \mathbf{1}_{a \le u < a + L} = \frac{1}{nL} \sum_{a \in A} L = 1.$$
2. Squaring and integrating over $x \in [0, 1]$ gives
   $$\int_0^1 p(x)^2\,dx = \frac{1}{D'} \sum_{u=0}^{D'-1} \left(\frac{D'}{nL}\right)^2 \left(\sum_{a \in A} \mathbf{1}_{a \le u < a + L}\right)^2 = \frac{D'}{n^2 L^2} \sum_{a, b \in A} \max\bigl(0, L - |a - b|\bigr).$$
   For $a = b$, the contribution is $n L$. Because $A$ is a Sidon set, every non-zero integer difference $d \in \{1, \dots, L - 1\}$ is realized as $a - b = d$ by at most one ordered pair $(a, b) \in A^2$, and as $a - b = -d$ by at most one ordered pair. Therefore,
   $$\sum_{a, b \in A} \max(0, L - |a - b|) \le n L + 2 \sum_{d=1}^{L-1} (L - d) = n L + L(L - 1),$$
   yielding $\int_0^1 p(x)^2\,dx \le \frac{D'}{n^2}(1 - 1/L + n/L)$.
3. By Cauchy–Schwarz, $1 = \left(\int_0^1 p\right)^2 \le \int_0^1 p^2 \le \frac{D'}{n^2}(1 + n/L)$, so $D' \ge n^2 / (1 + n/L)$. For $n \ge 100$ and $L = \lfloor n^{3/2} \rfloor \ge 999$, we have $n/L \le \frac{1000}{999} n^{-1/2} < 1.0011\, n^{-1/2}$, hence $D' \ge n^2(1 - 1.0011\, n^{-1/2}) > 0.8998\, n^2$ and $D = D' - L \ge n^2(1 - 2.0011\, n^{-1/2}) > 0.7998\, n^2$. $\square$

### Lemma 2 (Weighted Sumset Cauchy–Schwarz)
For any non-negative function $\phi: [0, 2] \to \mathbb{R}_{\ge 0}$,
$$F(A) \ge \frac{\left(\sum_{i=1}^{t-1} \phi(s_i / D)(s_{i+1} - s_i)\right)^2}{t \left(\frac{1}{2} \sum_{a, b \in A} \phi\bigl((a+b)/D\bigr)^2 + \frac{n}{2} \|\phi\|_\infty^2\right)}.$$

**Proof.**
By Cauchy–Schwarz,
$$\left(\sum_{i=1}^{t-1} \phi(s_i/D)(s_{i+1} - s_i)\right)^2 \le \left(\sum_{i=1}^{t-1} (s_{i+1} - s_i)^2\right) \left(\sum_{i=1}^{t-1} \phi(s_i/D)^2\right) = t F(A) \sum_{i=1}^{t-1} \phi(s_i/D)^2.$$
Since $A$ is a Sidon set, the elements of $A + A$ are in bijection with unordered pairs $\{a, b\} \subset A$ (with $a \le b$), consisting of $n$ diagonal sums $2a$ and $\binom{n}{2}$ off-diagonal sums $a + b$ ($a < b$). Thus
$$\sum_{i=1}^{t-1} \phi(s_i/D)^2 \le \sum_{s \in A+A} \phi(s/D)^2 = \frac{1}{2}\sum_{a, b \in A} \phi\bigl((a+b)/D\bigr)^2 + \frac{1}{2}\sum_{a \in A} \phi(2a/D)^2 \le \frac{1}{2}\sum_{a, b \in A} \phi\bigl((a+b)/D\bigr)^2 + \frac{n}{2}\|\phi\|_\infty^2.$$
Dividing yields the claimed inequality. $\square$

---

## 3. Proof of Theorem 1: Finite-Rank Legendre–Hankel Duality and Exact Rational Certification

### Lemma 3 (Asymptotic Reduction to the Bilinear Integral Form)
Let $\phi: [0, 2] \to \mathbb{R}_{\ge 0}$ be a fixed smooth (in particular, polynomial) weight with $I_\phi := \int_0^2 \phi(y)\,dy > 0$. Suppose there exist constants $A > 0$ and $B > A$ such that for every $p \in L^2([0, 1])$ with $\int_0^1 p(x)\,dx = 1$,
$$\iint_{[0, 1]^2} \phi(x + z)^2 p(x) p(z)\,dx\,dz \le A + B \left(\int_0^1 p(x)^2\,dx - 1\right). \tag{$\star$}$$
Then
$$\liminf_{n \to \infty} f(n) \ge \frac{16 I_\phi^2 (B - A)}{B^2}.$$

**Proof.**
Let $A_n \subset [0, D]$ be any Sidon set of size $n$ (with $n$ sufficiently large so $D \ge 0.7998\, n^2$), and let $M := \max_{1 \le i \le t-1} (s_{i+1} - s_i)$.
- **Case 1 ($D \ge 2 n^2$)**: Trivial Cauchy–Schwarz ($\phi \equiv 1$) gives $F(A_n) \ge \frac{(2D)^2}{t(t-1)} \ge \frac{16 (2 n^2)^2}{n^2(n+1)^2} = 64 - O(n^{-1}) > 50$.
- **Case 2 ($M \ge 5 n$)**: Dropping all but the largest gap gives $F(A_n) \ge \frac{M^2}{t} \ge \frac{25 n^2}{n(n+1)/2} = 50 - O(n^{-1})$.

Thus we may assume $D < 2 n^2$ (so $\alpha = D/n^2 \in [1 - O(n^{-1/2}), 2]$) and $M < 5 n$. Let $L_\phi := \max_{y \in [0, 2]} |\phi'(y)|$ and $L_\psi := \max_{y \in [0, 2]} |(\phi^2)'(y)|$.

1. **Riemann-sum lower bound**: Since $s_1 = 0$, $s_t = 2D$, and $s_{i+1} - s_i < 5n$ for all $i$:
   $$\left|\sum_{i=1}^{t-1} \phi(s_i / D)(s_{i+1} - s_i) - D I_\phi\right| = \left|\sum_{i=1}^{t-1} \int_{s_i}^{s_{i+1}} \bigl(\phi(s_i/D) - \phi(u/D)\bigr)\,du\right| \le \sum_{i=1}^{t-1} \frac{L_\phi (s_{i+1} - s_i)^2}{2D} \le \frac{L_\phi \cdot 5n \cdot 2D}{2D} = 5 L_\phi n.$$
   Hence $\sum_{i=1}^{t-1} \phi(s_i/D)(s_{i+1} - s_i) \ge D I_\phi - 5 L_\phi n = \alpha n^2 I_\phi (1 - O(n^{-1}))$.

2. **Boxcar smoothing comparison**: Set $L = \lfloor n^{3/2} \rfloor$, $D' = D + L$, and let $p$ be the step function from Lemma 1. Expanding $\iint_{[0,1]^2} \phi(x+z)^2 p(x) p(z)\,dx\,dz$ over the $L^2$ boxes $[u/D', (u+1)/D'] \times [v/D', (v+1)/D']$ ($a \le u < a+L$, $b \le v < b+L$) for each $(a, b) \in A^2$: for every $(x, z)$ in such a box,
   $$\frac{a+b}{D'} \le x + z \le \frac{a+b+2L}{D'}, \qquad 0 \le \frac{a+b}{D} - \frac{a+b}{D'} = \frac{a+b}{D}\cdot\frac{L}{D'} \le \frac{2L}{D'},$$
   so $|(x + z) - (a+b)/D| \le \frac{2L}{D'}$. Consequently, $|\phi((a+b)/D)^2 - \phi(x+z)^2| \le \frac{2 L_\psi L}{D'}$, and averaging over all boxes gives
   $$\frac{1}{n^2} \sum_{a, b \in A} \phi\bigl((a+b)/D\bigr)^2 \le \iint_{[0,1]^2} \phi(x+z)^2 p(x) p(z)\,dx\,dz + \frac{2 L_\psi L}{D'}.$$

3. **Applying ($\star$) and Lemma 1**: Since $\int_0^1 p = 1$ and $\int_0^1 p^2 \le (\alpha + L/n^2)(1 + n/L) = \alpha + O(n^{-1/2})$ (using $\alpha < 2$), inequality ($\star$) gives
   $$\frac{1}{n^2}\sum_{a, b \in A} \phi\bigl((a+b)/D\bigr)^2 \le A + B(\alpha - 1) + O(n^{-1/2}) = \bigl(B\alpha - (B - A)\bigr) + O(n^{-1/2}).$$
   Since $\alpha \ge 1 - O(n^{-1/2})$ and $A > 0$, we have $B\alpha - (B - A) \ge A - O(n^{-1/2}) > 0$. Substituting into Lemma 2 gives
   $$F(A_n) \ge \frac{4 \alpha^2 I_\phi^2}{B\alpha - (B - A)} - O(n^{-1/2}).$$
   For every real $\alpha > (B - A)/B$ (in particular all $\alpha \ge 1 - o(1)$),
   $$\frac{\alpha^2}{B\alpha - (B - A)} - \frac{4(B - A)}{B^2} = \frac{\bigl(B\alpha - 2(B - A)\bigr)^2}{B^2\bigl(B\alpha - (B - A)\bigr)} \ge 0.$$
   Therefore $F(A_n) \ge \frac{16 I_\phi^2 (B - A)}{B^2} - O(n^{-1/2})$. Taking $\liminf_{n \to \infty}$ completes the proof. $\square$

### Lemma 4 (Finite-Rank Legendre–Hankel Parity Decomposition)
Let $\phi(y) = \sum_{r} c_r (y - 1)^r$ be an even polynomial in $y - 1$ of degree $d$ (all exponents even), and set $D_{\text{poly}} = 2d$. Let $\{P_j\}_{j=0}^\infty$ denote the unnormalized Legendre polynomials on $[-1, 1]$, orthogonal on $[0, 1]$ under $u = 2x - 1$ with $\int_0^1 P_j(2x-1) P_k(2x-1)\,dx = \frac{1}{2j+1}\delta_{jk}$. Define the symmetric rational matrix $M \in \mathbb{Q}^{(D_{\text{poly}}+1) \times (D_{\text{poly}}+1)}$ by
$$M_{j, l} := \iint_{[0, 1]^2} \phi(x + z)^2 P_j(2x - 1) P_l(2z - 1)\,dx\,dz \qquad (0 \le j, l \le D_{\text{poly}}).$$
Then:
1. $M_{j, l} = 0$ whenever $j \not\equiv l \pmod 2$, so $M$ splits into an even block $M_{\text{even}}$ (indices $0, 2, \dots, D_{\text{poly}}$) and an odd block $M_{\text{odd}}$ (indices $1, 3, \dots, D_{\text{poly}} - 1$).
2. Expanding $\phi(x+z)^2 = \sum_{m=0}^{D_{\text{poly}}} a_m \left(\frac{u+v}{2}\right)^m$ (where $u = 2x - 1, v = 2z - 1$), we have the exact rational formula
   $$M_{j, l} = \sum_{\substack{m = j + l \\ m \text{ even}}}^{D_{\text{poly}}} \frac{a_m}{2^m} \sum_{\substack{r = j \\ r \equiv j \pmod 2}}^{m - l} \binom{m}{r} I(r, j)\, I(m - r, l),$$
   where $I(r, j) := \frac{1}{2}\int_{-1}^1 u^r P_j(u)\,du \in \mathbb{Q}$ satisfies $I(0, j) = \delta_{0, j}$ and the exact Bonnet recurrence
   $$I(r + 1, j) = \frac{j + 1}{2j + 1} I(r, j + 1) + \frac{j}{2j + 1} I(r, j - 1).$$
3. If $A > 0$ and $B > 0$ satisfy that both matrices
   $$S_{\text{even}} := \operatorname{diag}\!\left(A, \frac{B}{5}, \frac{B}{9}, \dots, \frac{B}{2 D_{\text{poly}} + 1}\right) - M_{\text{even}}, \qquad S_{\text{odd}} := \operatorname{diag}\!\left(\frac{B}{3}, \frac{B}{7}, \dots, \frac{B}{2 D_{\text{poly}} - 1}\right) - M_{\text{odd}}$$
   are positive definite, then ($\star$) holds for all $p \in L^2([0, 1])$ with $\int_0^1 p = 1$.

**Proof.**
1. Under $(u, v) \mapsto (-u, -v)$, $\phi(x+z)^2$ is invariant while $P_j(-u) P_l(-v) = (-1)^{j+l} P_j(u) P_l(v)$, forcing $M_{j, l} = 0$ for odd $j + l$.
2. Follows from expanding $(u+v)^m = \sum_{r=0}^m \binom{m}{r} u^r v^{m-r}$, noting $I(r, j) = 0$ whenever $r < j$ or $r \not\equiv j \pmod 2$, and applying Bonnet's identity $u P_j(u) = \frac{j+1}{2j+1} P_{j+1}(u) + \frac{j}{2j+1} P_{j-1}(u)$.
3. Expand any $p \in L^2([0, 1])$ with $\int_0^1 p = 1$ in $\{P_j(2x-1)\}_{j=0}^\infty$:
   $$p(x) = \sum_{j=0}^\infty p_j P_j(2x - 1), \qquad p_0 = 1, \qquad \int_0^1 p(x)^2\,dx = \sum_{j=0}^\infty \frac{p_j^2}{2j + 1}.$$
   Since $\phi(x+z)^2$ has degree $\le D_{\text{poly}}$ in each variable, it is orthogonal to $P_j(2x-1)$ for all $j > D_{\text{poly}}$, so
   $$\iint_{[0,1]^2} \phi(x+z)^2 p(x) p(z)\,dx\,dz = \sum_{j, l=0}^{D_{\text{poly}}} M_{j, l} p_j p_l \le A p_0^2 + B \sum_{j=1}^{D_{\text{poly}}} \frac{p_j^2}{2j+1} \le A + B\left(\int_0^1 p^2 - 1\right).$$
   $\square$

### Completion of Proof of Theorem 1
Choose the $5$-term strictly positive even polynomial of degree $d = 120$ ($D_{\text{poly}} = 240$):
$$\phi(y) := 1 + \frac{123}{50}(y - 1)^2 + \frac{81}{50}(y - 1)^8 + \frac{57}{20}(y - 1)^{24} + \frac{612}{25}(y - 1)^{120}.$$
Clearly $\phi(y) \ge 1 > 0$ on $[0, 2]$, and
$$I_\phi = \int_0^2 \phi(y)\,dy = 2\left(1 + \frac{123}{150} + \frac{81}{450} + \frac{57}{500} + \frac{612}{3025}\right) = \frac{140137}{30250}.$$
Set $A := \frac{303}{100}$ and $B := \frac{339}{50} = \frac{678}{100}$ ($B > 2A$). To certify $S_{\text{even}} \succ 0$ ($121 \times 121$) and $S_{\text{odd}} \succ 0$ ($120 \times 120$) in 100% exact rational arithmetic, `verify_erdos_153.py` constructs exact lower-triangular rational matrices $L = L_{\text{int}} / 10^8$, computes the exact rational residual $R := S - L L^T \in \mathbb{Q}^{k \times k}$, and verifies weighted strict Gershgorin diagonal dominance with positive integer weights $v_i = 2 j_i + 1$:
$$v_i R_{ii} > \sum_{m \ne i} v_m |R_{im}| \qquad \text{for every row } i.$$
With $D_v := \operatorname{diag}(v_i)$, $D_v R D_v$ is symmetric and strictly diagonally dominant with positive diagonal, hence $D_v R D_v \succ 0$ by Gershgorin's Circle Theorem, $R \succ 0$ by Sylvester's Law of Inertia, and $S = L L^T + R \succ 0$.

Exact verification (`verify_erdos_153.py`, `[PASS 1]–[PASS 3]`) certifies $S_{\text{even}} \succ 0$ (minimum margin $97.07\times$) and $S_{\text{odd}} \succ 0$ (minimum margin $112.57\times$), yielding:
$$\liminf_{n \to \infty} f(n) \ge \frac{16 I_\phi^2 (B - A)}{B^2} = \frac{78553515076}{2804263935} = 28.0121689316\dots > 28.$$
$\square$

---

## 4. Proof of Theorem 2: Quantitative Near-Extremal Logarithmic Divergence

Let $A \subset [0, D]$ be a Sidon set of size $n \ge 100$ with $D = (1 + \varepsilon) n^2$, and set $\varepsilon_+ := \max(\varepsilon, 0)$ and $\eta := \varepsilon_+ + 6 n^{-1/2}$. If $\eta \ge 1$, then $8 \ln(1/\eta) - 45 \le -45 < 0 \le F(A)$ trivially; assume $\eta < 1$ (hence $\varepsilon_+ < 1$). Let $w(y) := 1 - |y - 1| = \min(y, 2 - y)$ on $[0, 2]$, $L := \lfloor n^{3/2} \rfloor$, $D' := D + L$, and write $p(x) = 1 + q(x)$ from Lemma 1 ($\int_0^1 q = 0$).

### Step 1: Parameter and $L^2$-deviation bounds
By Lemma 1(3), for $n \ge 100$: $n/L \le 1.0011\, n^{-1/2}$, $D' \ge 0.8998\, n^2$, $D \ge 0.7998\, n^2$ ($\alpha \ge 1 - 2.0011\, n^{-1/2}$), $\gamma := \frac{2 L}{D'} < 2.223\, n^{-1/2}$, and $\delta := \int_0^1 q^2 = \int_0^1 p^2 - 1 \le \varepsilon_+ + 3.11\, n^{-1/2}$. Setting $\eta_- := \eta - \gamma$, we have
$$\eta_- \ge \varepsilon_+ + 3.777\, n^{-1/2} > \delta, \qquad \eta_- > 0.62\,\eta.$$

### Step 2: Large-gap cutoff and pointwise Riemann-sum lower bound
Let $M := \max_{1 \le i \le t-1}(s_{i+1} - s_i)$. If $M \ge 3 n \sqrt{\ln(1/\eta_-)}$, then $F(A) \ge \frac{M^2}{n(n+1)/2} \ge \frac{1800}{101}\ln(1/\eta) > 8\ln(1/\eta) - 45$. Otherwise $M < 3 n \sqrt{\ln(1/\eta_-)} < 3 n \sqrt{0.5 \ln n}$, so $\gamma_0 := \frac{M}{D} < 0.58\, n^{-1/2}$ for all $n \ge 100$ (since $\sqrt{\ln n / n}$ decreases for $n \ge e$ and $\ln 100 < 4.61$).

Set $\phi(y) := \frac{1}{w(y) + \eta}$ and $\eta_+ := \eta + \gamma_0 < 1.10\,\eta$. Because $w$ is $1$-Lipschitz, for every $u \in [s_i, s_{i+1}]$ we have $w(s_i/D) \le w(u/D) + \gamma_0$, hence pointwise $\phi(s_i/D) \ge (w(u/D) + \eta_+)^{-1}$. Integrating and summing over $i = 1, \dots, t - 1$:
$$\sum_{i=1}^{t-1} \phi(s_i / D)(s_{i+1} - s_i) \ge D \int_0^2 \frac{dy}{w(y) + \eta_+} = 2 D \ln\!\left(\frac{1 + \eta_+}{\eta_+}\right) \ge 2 D \ln\!\left(\frac{1}{\eta_+}\right).$$
Let $X := \ln(1/\eta) > 0$. If $X < 0.10$, $8X - 45 < 0 \le F(A)$ trivially; otherwise $\ln(1/\eta_+) > X - \ln(1.10) > X - 0.10 > 0$, giving numerator $\ge 4 D^2 (X - 0.10)^2$.

### Step 3: Pointwise shift upper bound on the sumset denominator
On every box $[a/D', (a+L)/D'] \times [b/D', (b+L)/D']$, $|(a+b)/D - (x+z)| \le \gamma$, so $w((a+b)/D) + \eta \ge w(x+z) + \eta_- > 0$, hence pointwise $\phi((a+b)/D)^2 \le (w(x+z) + \eta_-)^{-2} =: \psi_{\eta_-}(x+z)$. Averaging and expanding $p = 1 + q$:
1. **Main term**: $I_0(\eta_-) = 2\ln\frac{1+\eta_-}{\eta_-} - \frac{2}{1+\eta_-} \le 2 X + 2\ln(50/31) + 2\ln 2 - 1$.
2. **Linear term**: $g(x) := \int_0^1 \psi_{\eta_-}(x+z)\,dz = \frac{1}{x+\eta_-} + \frac{1}{1-x+\eta_-} - \frac{2}{1+\eta_-}$ satisfies $\|g\|_2^2 = 2\int_0^{1/2} g(x)^2\,dx \le \frac{4}{\eta_-} + 8$, so $2|\int_0^1 q g| \le 2\sqrt{\delta}\|g\|_2 \le 4\sqrt{3} < 6.93$.
3. **Quadratic term**: $g''(x) > 0 \implies \max_{[0,1]} g = g(0) < \frac{1}{\eta_-}$; by the Schur test, $|\iint \psi_{\eta_-}(x+z) q(x) q(z)| \le \frac{\delta}{\eta_-} < 1$.
4. **Diagonal term**: $\frac{1}{n\eta^2} \le \frac{1}{36}$.

Adding all four terms (`verify_erdos_153.py`, `[PASS 4]`) bounds the normalized denominator by $2 X + 9.31$.

### Step 4: Algebraic defect bound
Since $\alpha^2/(1+1/n) > 1 - 4.11\, n^{-1/2}$ for $n \ge 100$, Lemma 2 yields
$$F(A) \ge \frac{16(1 - 4.11\, n^{-1/2})(X - 0.10)^2}{2 X + 9.31}.$$
For all $X \ge 0.10$, $8 X - \frac{16(X - 0.10)^2}{2 X + 9.31} = \frac{77.68 X - 0.16}{2 X + 9.31} < 38.84$, and $\frac{16(X-0.10)^2}{2X+9.31} \le 8 X$. Since $X \le \ln(\sqrt{n}/6) \le \frac{\sqrt{n}}{6e}$ (using $\ln u \le u/e$), we have $4.11\, n^{-1/2} \cdot 8 X \le \frac{32.88}{6 e} < 2.02$. Thus
$$F(A) \ge 8 X - 40.86 > 8 \ln\!\left(\frac{1}{\varepsilon_+ + 6 n^{-1/2}}\right) - 45.$$
$\square$
