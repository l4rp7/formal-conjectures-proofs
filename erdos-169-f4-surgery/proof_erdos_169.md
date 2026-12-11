# New Lower Bounds for Erdős Problem #169: Simultaneous Multi-Cone Self-Similar Surgery ($f(4) > 4.441$) and the Zero-Free Base-$p$ Kempner Theorem ($f(6) > 8.25828$, $f(8) > 13.76295$, $f(9) > 13.79152$)

**Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`)  
**Date:** December 11, 2026  
**Problem Reference:** Erdős Problem #169 (`https://erdosproblemaday.com/problem/169`)  
**Exact Deterministic Verifier:** `verify_erdos_169.py` (100% pure integer/rational arithmetic, `ALL 7 CHECKS PASSED IN 2.876s`)

---

## 1. Problem Statement & Background

For an integer $k \ge 3$, let $\mathcal{S}_k$ denote the collection of subsets $A \subset \mathbb{Z}_{\ge 1}$ containing no $k$-term arithmetic progression ($k$-AP-free sets), and define the extremal harmonic sum
$$f(k) = M_k := \sup_{A \in \mathcal{S}_k} H(A), \qquad H(A) := \sum_{n \in A} \frac{1}{n}.$$
Erdős Problem #169 asks to determine the growth rate of $f(k)$ (in particular, whether $\lim_{k \to \infty} f(k) / \log W(k) = \infty$, where $W(k)$ is the van der Waerden number) and to establish sharper quantitative lower bounds for $f(k)$ at small values of $k$.

In the strongest published computational study to date, A. Walker (*Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions*, `arXiv:2203.06045v2`, September 5, 2025) searched over **standard Kempner sets** $K(S, b) + 1$ with $0 \in S \subsetneq \{0, 1, \dots, b - 1\}$ (following the $0 \in S$ convention of A. Walker & A. Walker, `arXiv:1809.02430`, AMM 2020):
- For **$k = 4$**, after **5,603 core-hours**, Walker's record was $K(S_{55}, 55) + 1$ with $|S_{55}| = 21$ and harmonic sum $4.43975$ (certified below to lie in $[4.439753254017,\, 4.439753442697]$).
- For **$k = 6$**, after **4,199 core-hours** (at 2.3 GHz, up to $b \le 125$), Walker reported being **unable to improve** the shifted greedy bound $M_6 \ge H(\{1\} \cup (G_5 + 1)) = 7.94433$, where $G_p = K(\{0, 1, \dots, p - 2\}, p) + 1$ is the lexicographically earliest $p$-AP-free subset of $\mathbb{Z}_{\ge 1}$.
- For **$k = 8$**, the analogous shifted greedy baseline is $H(\{1\} \cup (G_7 + 1)) \approx 13.533$.

We establish **two independent structural theorems** that break both barriers cleanly without brute-force search:
1. **Theorem 1 (Simultaneous Multi-Cone Self-Similar Surgery):** Every standard Kempner set $K(S, b)$ possessing non-permitted residues with the *Interior-Hit Modular Property* admits infinite self-similar cone insertions reduced to a finite box $[0, (k - 1)\max(X)]$. Applied simultaneously to 13 cones on Walker's $S_{55}$ (deleting only 7 prefix-disjoint cones), this proves
   $$f(4) \ge 4.441002127480 > 4.441,$$
   strictly improving Walker's 5,603-core-hour record by $> +0.00124868$ (and showing $K(S_{55}, 55) + 1$ is not even inclusion-maximal: 8 of the 13 cones require **zero deletions**).
2. **Theorem 2 (Zero-Free Base-$p$ Kempner Theorem):** Dropping the literature's $0 \in S$ restriction, for **every prime $p \ge 2$** the zero-free base-$p$ Kempner set with $0$ adjoined and shifted by $+1$,
   $$Z_p^{(\infty)} + 1 := \{1\} \cup \Bigl( K^*(\{1, 2, \dots, p - 1\}, p) + 1 \Bigr),$$
   is strictly $(p + 1)$-AP-free. Evaluated with exact integer-scaled bounds, this immediately shatters Walker's 4,199-core-hour $f(6)$ benchmark and establishes new lower bounds for $f(6), f(8), f(9)$:
   $$f(6) \ge 8.2582800242 > 8.25828 \quad (\text{gain } > +0.31392 \text{ over } 7.94433),$$
   $$f(8) \ge 13.7629537655 > 13.76295 \quad (\text{gain } > +0.22915 \text{ over } \{1\} \cup (G_7 + 1)),$$
   $$f(9) \ge 13.7915282500 > 13.79152 \quad (\text{via } \{1\} \cup (Z_7^{(\infty)} + 2)).$$

---

## 2. Part I — Simultaneous Multi-Cone Self-Similar Surgery ($f(4) > 4.441$)

### 2.1 General Theorem

Let $b \ge 2$ and $S \subset \{0, 1, \dots, b - 1\}$ with $0 \in S$ and $s := |S| < b$. Let $K := K(S, b)$ be the set of non-negative integers whose base-$b$ digits all belong to $S$. For any integer $z \ge 1$, define its **self-similar $K$-cone**
$$E(z) := \bigl\{\, z b^m + t : m \ge 0,\; t \in K \cap [0, b^m - 1] \,\bigr\},$$
and for any finite set $Z \subset \mathbb{Z}_{\ge 1}$, write $E(Z) := \bigcup_{z \in Z} E(z)$.

**Definition (Modular Conditions).** Fix $k \ge 3$ and a non-empty subset $R \subset \{0, 1, \dots, b - 1\} \setminus S$.
- **(A) Modular $k$-AP-freeness of $S$:** $S$ contains no non-constant $k$-term arithmetic progression in $\mathbb{Z}/b\mathbb{Z}$.
- **(B) Interior-Hit Modular Property of $R$:** Every $k$-term arithmetic progression $(a_0, a_1, \dots, a_{k-1})$ in $(S \cup R) \pmod b$ (constant or non-constant) that contains at least one element of $R$ contains an element of $R$ at some strictly interior index $j \in \{1, \dots, k - 2\}$.

**Lemma 1 (Unique Depth & Disjointness).** *Let $X \subset \mathbb{Z}_{\ge 1}$ be a finite set with $x \bmod b \in R$ for all $x \in X$. Then:*
1. *$K \cap E(X) = \emptyset$, and the cones $\{E(x) : x \in X\}$ are pairwise disjoint.*
2. *Define $\mu(y) := m$ for $y = x b^m + t \in E(X)$ ($x \in X$, $t \in K \cap [0, b^m - 1]$) and $\mu(y) := +\infty$ for $y \in K$. Then $\mu(y) = 0 \iff y \in X \iff y \bmod b \in R$, while $\mu(y) \ge 1 \iff y \bmod b \in S$, in which case $(y - (y \bmod b))/b \in K \cup E(X)$ with $\mu((y - (y \bmod b))/b) = \mu(y) - 1$ (with $+\infty - 1 = +\infty$).*

*Proof.* Since $x \bmod b \in R$ and $R \cap S = \emptyset$, every $y = x b^m + t \in E(X)$ has base-$b$ digits in $S$ at positions $0, 1, \dots, m - 1$ and a digit in $R \not\subset S$ at position $m$. Thus $y \notin K$, and $m$ is uniquely determined as the lowest base-$b$ digit position of $y$ outside $S$. Integer division by $b^m$ then uniquely recovers $x = \lfloor y / b^m \rfloor$ and $t = y \bmod b^m$, proving disjointness and well-definedness of $\mu$. If $\mu(y) = 0$ then $m = 0$, so $y = x \in X$ and $y \bmod b \in R$. If $\mu(y) \ge 1$, the least significant digit is $s_0 = y \bmod b \in S$; removing it shifts all base-$b$ digits right by one position, yielding $(y - s_0)/b \in K$ if $y \in K$ (using $0 \in S$), or $x b^{m-1} + (t - s_0)/b \in E(x)$ if $y = x b^m + t$ with $m \ge 1$. $\square$

**Theorem 1 (Simultaneous Multi-Cone Self-Similar Surgery).** *Suppose $(S, R)$ satisfies Conditions (A) and (B), and $X \subset \mathbb{Z}_{\ge 1}$ is a finite set with $x \bmod b \in R$ for all $x \in X$. Let $U \subset K \setminus \{0\}$ be a finite set such that **every $k$-term arithmetic progression in $(K \cup E(X)) \cap [0, (k - 1)\max(X)]$ containing at least one element of $X$ intersects $U$**. Then the infinite set*
$$B := \bigl(K \cup E(X)\bigr) \setminus E(U)$$
*contains NO $k$-term arithmetic progression. Consequently, $B + 1 \subset \mathbb{Z}_{\ge 1}$ is $k$-AP-free.*

*Proof.* First note that $K$ itself is $k$-AP-free: if $(y_0, \dots, y_{k-1})$ were a $k$-AP in $K$ with minimal step $d > 0$, Condition (A) on $(y_i \bmod b)$ forces $b \mid d$, so all $y_i$ share a common last digit $s_0 \in S$, and $((y_i - s_0)/b)$ would be a $k$-AP in $K$ with step $d/b < d$, contradiction.

Now suppose for contradiction that $B$ contains a $k$-AP $y_0 < y_1 < \dots < y_{k-1}$ with step $d > 0$. Since $K$ is $k$-AP-free, at least one $y_i \in E(X)$, so $m^* := \min_{0 \le i \le k-1} \mu(y_i) \in \mathbb{Z}_{\ge 0}$ is finite.

**Step 1 (Descent to $m^* = 0$).** Assume $m^* \ge 1$. By Lemma 1, every $y_i$ satisfies $y_i \bmod b \in S$. By Condition (A), the modular $k$-AP $(y_0 \bmod b, \dots, y_{k-1} \bmod b)$ in $S \pmod b$ must be constant, so $b \mid d$ and all $y_i$ share the same least significant digit $s_0 \in S$. Set $y'_i := (y_i - s_0)/b$. By Lemma 1, $y'_i \in K \cup E(X)$ and $\min_i \mu(y'_i) = m^* - 1$. Crucially, **$y'_i \notin E(U)$**: if $y'_i = u b^{m'} + t'$ with $u \in U$ and $t' \in K \cap [0, b^{m'} - 1]$, then $y_i = b y'_i + s_0 = u b^{m'+1} + (b t' + s_0)$ with $b t' + s_0 \in K \cap [0, b^{m'+1} - 1]$, implying $y_i \in E(U)$, which contradicts $y_i \in B$. Thus $(y'_0, \dots, y'_{k-1})$ is a $k$-AP in $B$ with $\min_i \mu(y'_i) = m^* - 1$. Iterating $m^*$ times yields a $k$-AP $z_0 < z_1 < \dots < z_{k-1}$ in $B$ with step $d' > 0$ and $\min_i \mu(z_i) = 0$.

**Step 2 (Finite Box Containment).** Since $\min_i \mu(z_i) = 0$, at least one $z_i$ has $z_i \bmod b \in R$, while every $z_\ell \in K \cup E(X)$ has $z_\ell \bmod b \in S \cup R$. By Condition (B), there exists a strictly interior index $j \in \{1, \dots, k - 2\}$ with $z_j \bmod b \in R$. By Lemma 1, $\mu(z_j) = 0$, so $z_j \in X$ and $z_j \le \max(X)$. Since $z_0 \ge 0$ and $1 \le j \le k - 2 < k - 1$,
$$z_{k-1} = z_0 + (k - 1)\frac{z_j - z_0}{j} = \frac{k - 1}{j} z_j - \left(\frac{k - 1}{j} - 1\right) z_0 \le \frac{k - 1}{j} z_j \le (k - 1)\max(X).$$
Hence $(z_0, \dots, z_{k-1})$ is a $k$-AP in $(K \cup E(X)) \cap [0, (k - 1)\max(X)]$ containing $z_j \in X$. By hypothesis on $U$, some $z_\ell \in U \subset E(U)$, contradicting $z_\ell \in B$. $\square$

---

### 2.2 Exact Cone Harmonic Sum Calculus

For any $z \ge 1$, define the cone harmonic sum $C(z) := \sum_{y \in E(z)} \frac{1}{y + 1}$.

**Lemma 2 (Disjointness & Exact Cone Bounds).** *Under the hypotheses of Theorem 1:*
1. *Since $U \subset K \setminus \{0\}$, we have $E(U) \subset K$ and therefore $E(X) \cap E(U) = \emptyset$. If in addition $U$ is **base-$b$ prefix-free** (no base-$b$ expansion of $u_1 \in U$ is a prefix of that of $u_2 \in U$ for $u_1 \neq u_2$), then the cones $\{E(u) : u \in U\}$ are pairwise disjoint, and*
   $$H(B + 1) = H(K + 1) + \sum_{x \in X} C(x) - \sum_{u \in U} C(u).$$
2. *For every integer $z \ge 1$,*
   $$\frac{b}{(b - s)(z + 1)} \;\le\; C(z) \;\le\; \frac{1}{z + 1} + \frac{s}{(b - s) z}.$$
3. *For every depth $D \ge 1$, $E(z)$ decomposes disjointly into $m < D$ terms and $s^D$ sub-cones $E(z b^D + t)$ ($t \in K \cap [0, b^D - 1]$), and $K = (K \cap [0, b^{D-1} - 1]) \sqcup \bigsqcup_{w \in K \cap [b^{D-1}, b^D - 1]} E(w)$.*

*Proof.* (1) Any $y \in K \setminus \{0\}$ lies in $E(u)$ iff the base-$b$ digit string of $u$ is a prefix of that of $y$; thus prefix-freeness of $U$ is equivalent to pairwise disjointness of $\{E(u) : u \in U\}$. Since $E(X)$ is disjoint from $K \supset E(U)$ and pairwise disjoint by Lemma 1, the identity for $H(B + 1)$ follows immediately.
(2) For every $m \ge 0$, there are exactly $s^m$ values $t \in K \cap [0, b^m - 1]$, each satisfying $0 \le t \le b^m - 1$. Therefore:
- Lower bound: $z b^m + t + 1 \le (z + 1) b^m$ for all $m \ge 0$, whence $C(z) \ge \sum_{m=0}^{\infty} \frac{s^m}{(z + 1) b^m} = \frac{b}{(b - s)(z + 1)}$.
- Upper bound: for $m = 0$ the unique term is $\frac{1}{z + 1}$; for $m \ge 1$, $z b^m + t + 1 > z b^m$, whence $C(z) \le \frac{1}{z + 1} + \sum_{m=1}^{\infty} \frac{s^m}{z b^m} = \frac{1}{z + 1} + \frac{s}{(b - s) z}$.
(3) Immediate from splitting base-$b$ representations at length $D$. $\square$

---

### 2.3 Application to Walker's $S_{55}$: Super-Record $f(4) > 4.441002$

Take $k = 4$, $b = 55$, and Walker's 21-element permitted digit set
$$S_{55} = \{0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17, 18, 21, 24, 30, 37, 39, 41, 42, 45, 47\}, \quad s = 21, \quad b - s = 34.$$
Exact finite enumeration (`verify_erdos_169.py`, Check 1) certifies:
- **(A)** $S_{55}$ contains **0** non-constant $4$-APs in $\mathbb{Z}/55\mathbb{Z}$.
- **(B)** The residue set $R_{13} := \{7, 51\} \subset (\mathbb{Z}/55\mathbb{Z}) \setminus S_{55}$ (and indeed the larger set $\{7, 29, 40, 51\}$) satisfies the Interior-Hit Modular Property with **0 violations** (for $R_{13}$, there are 22 modular $4$-APs in $(S_{55} \cup R_{13}) \pmod{55}$ hitting $R_{13}$, and every non-constant one hits $R_{13}$ at a single interior index $j \in \{1, 2\}$).

Choose the 13-element insertion set $X_{13}$ (all satisfying $x \bmod 55 \in \{7, 51\}$) and the 7-element deletion set $U_7 \subset K \setminus \{0\}$:
$$X_{13} = \{491,\; 26231,\; 26286,\; 26726,\; 26737,\; 26891,\; 26902,\; 26957,\; 120061,\; 120501,\; 192661,\; 193101,\; 193112\},$$
$$U_7 = \{1329,\; 1359,\; 72609,\; 72616,\; 72639,\; 73191,\; 73221\}.$$
Note the base-$55$ digit expansions of $U_7$:
$$1329=(24,9)_{55},\; 1359=(24,39)_{55},\; 72609=(24,0,9)_{55},\; 72616=(24,0,16)_{55},\; 72639=(24,0,39)_{55},\; 73191=(24,10,41)_{55},\; 73221=(24,11,16)_{55}.$$
All digits lie in $S_{55}$ and no expansion is a prefix of another, so $U_7$ is strictly base-$55$ prefix-free.

Exhaustive exact search over the finite box $[0, 3\max(X_{13})] = [0, 579336]$ (`verify_erdos_169.py`, Check 2) finds **exactly 9** four-term arithmetic progressions in $(K \cup E(X_{13})) \cap [0, 579336]$ hitting $X_{13}$, with **ZERO cross-cone $4$-APs** (every $4$-AP has pattern $K\text{--}X\text{--}K\text{--}K$):

| # | $4$-AP $(z_0, z_1, z_2, z_3)$ | Inserted $z_1 \in X_{13}$ | Deleted $z_3 \in U_7$ |
|---|---|---|---|
| 1 | $(57,\, 491,\, 925,\, 1359)$ | $491$ | $1359$ |
| 2 | $(72,\, 491,\, 910,\, 1329)$ | $491$ | $1329$ |
| 3 | $(3027,\, 26231,\, 49435,\, 72639)$ | $26231$ | $72639$ |
| 4 | $(3042,\, 26231,\, 49420,\, 72609)$ | $26231$ | $72609$ |
| 5 | $(3825,\, 26957,\, 50089,\, 73221)$ | $26957$ | $73221$ |
| 6 | $(3840,\, 26957,\, 50074,\, 73191)$ | $26957$ | $73191$ |
| 7 | $(4017,\, 26891,\, 49765,\, 72639)$ | $26891$ | $72639$ |
| 8 | $(4032,\, 26891,\, 49750,\, 72609)$ | $26891$ | $72609$ |
| 9 | $(4045,\, 26902,\, 49759,\, 72616)$ | $26902$ | $72616$ |

Every one of the 9 progressions intersects $U_7$. By Theorem 1, $A^{**} := ((K \cup E(X_{13})) \setminus E(U_7)) + 1$ is strictly $4$-AP-free. Moreover:
- **Wave 1 Single-Cone Closed-Form Certificate ($x_0 = 491$, $U = \{1329, 1359\}$):** Applying Lemma 2(2) directly at depth 0 gives the exact rational lower bound
  $$\Delta_1 = C(491) - C(1329) - C(1359) \ge \frac{55}{34 \cdot 492} - \left(\frac{1}{1330} + \frac{21}{34 \cdot 1329}\right) - \left(\frac{1}{1360} + \frac{21}{34 \cdot 1359}\right) = \frac{1311885619}{1488251518320} > 0.000881494561.$$
- **Corollary (Strict Non-Maximality of Walker's $S_{55}$):** Eight cones in $X_{13}$ — namely $\{26286, 26726, 26737, 120061, 120501, 192661, 193101, 193112\}$ — participate in **zero** $4$-APs in $(K \cup E(X_{13})) \cap [0, 579336]$. In particular, $K(S_{55}, 55) \cup E(26286)$ is strictly $4$-AP-free with **zero deletions**, adding $C(26286) \in [0.000061538452,\, 0.000061538466]$.

Applying Lemma 2(2)–(3) in exact scaled integer arithmetic ($M = 10^{15}$, depth 4 for $K$, depth 3 for $491, 1329, 1359$, depth 2 for the remaining cones; `verify_erdos_169.py`, Check 3) yields:
- **Walker's $K(S_{55}, 55) + 1$:** $[4.439753254017,\; 4.439753442697]$,
- **Wave 1 single-cone $A^*$ ($x_0 = 491$):** $[4.440636576243,\; 4.440636764967]$ ($\Delta_1 \in [0.000883322225,\; 0.000883322269]$),
- **Wave 2 13-cone $A^{**}$ ($X_{13}, U_7$):** $[4.441002127480,\; 4.441002316216]$ ($\Delta_{13} \in [0.001248873462,\; 0.001248873519]$).

Thus **$f(4) \ge 4.441002127480 > 4.441$**, strictly beating Walker's 5,603-core-hour record by $> +0.001248684783$. Check 4 independently verifies by brute force that $A^{**} \cap [0, 100000]$ (6,595 elements) contains zero $4$-APs.

---

## 3. Part II — Zero-Free Base-$p$ Kempner Theorem ($f(6) > 8.25828$, $f(8) > 13.76295$, $f(9) > 13.79152$)

### 3.1 Main Theorem

For any prime $p \ge 2$, define the **zero-free base-$p$ Kempner set** (all positive integers with no digit $0$ in base $p$) and its zero-adjoined extension:
$$K^*(p) := \Bigl\{\, \sum_{t=0}^{L-1} d_t p^t : L \ge 1,\; d_t \in \{1, 2, \dots, p - 1\} \,\Bigr\}, \qquad Z_p^{(\infty)} := \{0\} \cup K^*(p).$$

**Theorem 2 (Zero-Free Base-$p$ Kempner Theorem).** *For every prime $p \ge 2$, the set $Z_p^{(\infty)}$ contains NO $(p + 1)$-term arithmetic progression. Consequently, $Z_p^{(\infty)} + 1 \subset \mathbb{Z}_{\ge 1}$ is $(p + 1)$-AP-free and $f(p + 1) \ge H(Z_p^{(\infty)} + 1)$.*

*Proof.* Observe first that $0$ is the **unique** multiple of $p$ in $Z_p^{(\infty)}$, since every $y \in K^*(p)$ has least significant base-$p$ digit $d_0 \in \{1, \dots, p - 1\}$ and hence $y \not\equiv 0 \pmod p$.

Suppose for contradiction that $Z_p^{(\infty)}$ contains a $(p + 1)$-term arithmetic progression $y_0 < y_1 < \dots < y_p$ with minimal positive common difference $d \ge 1$.
- **Case 1: $p \nmid d$.** Because $p$ is prime and $p \nmid d$, the $p$ integers $y_1, y_2, \dots, y_p$ (given by $y_i = y_0 + i d$) form a complete residue system modulo $p$. Hence some $y_i$ ($1 \le i \le p$) is divisible by $p$. Since $y_i > y_0 \ge 0$, we have $y_i \ge 1$ and $p \mid y_i$, contradicting that $0$ is the unique multiple of $p$ in $Z_p^{(\infty)}$.
- **Case 2: $p \mid d$.** Then $y_0 \equiv y_1 \equiv \dots \equiv y_p \pmod p$. Because $y_1 > y_0 \ge 0$, we have $y_1 \in K^*(p)$, so its residue $s := y_1 \bmod p$ lies in $\{1, \dots, p - 1\}$. Every $y_i$ therefore satisfies $y_i \equiv s \not\equiv 0 \pmod p$, so $y_i \in K^*(p)$ for all $0 \le i \le p$. Define $y'_i := (y_i - s)/p$ for $0 \le i \le p$. Writing $y_i = \sum_{t=0}^{L_i - 1} d_{i,t} p^t \in K^*(p)$ with $d_{i,0} = s$:
  - if $L_i = 1$, then $y_i = s$ and $y'_i = 0 \in Z_p^{(\infty)}$;
  - if $L_i \ge 2$, then $y'_i = \sum_{t=1}^{L_i - 1} d_{i,t} p^{t-1} \in K^*(p) \subset Z_p^{(\infty)}$.
  Hence $y'_0 < y'_1 < \dots < y'_p$ is a $(p + 1)$-term arithmetic progression in $Z_p^{(\infty)}$ with positive common difference $d/p < d$, contradicting the minimality of $d$. $\square$

**Proposition 1 (Why $Z_p^{(\infty)} + 1$ Dominates Both Unshifted $K^*(p)$ and Walker's $0 \in S$ Searches).**
1. *Strict dominance over unshifted $K^*(p)$:* Because $\sum_{x=1}^{\infty} \frac{1}{x(x+1)} = 1$ and $K^*(p) \subsetneq \mathbb{Z}_{\ge 1}$,
   $$H(Z_p^{(\infty)} + 1) - H(K^*(p)) = 1 - \sum_{x \in K^*(p)} \left(\frac{1}{x} - \frac{1}{x + 1}\right) = 1 - \sum_{x \in K^*(p)} \frac{1}{x(x + 1)} > 0.$$
2. *Why $G_p$ is strictly beaten:* The greedy set $G_p = K(\{0, \dots, p - 2\}, p) + 1$ avoids **$p$-APs**, whereas $K^*(p)$ permits $p$-APs (e.g., for $p = 5$, $(1, 6, 11, 16, 21) = (1_5, 11_5, 21_5, 31_5, 41_5) \subset K^*(5)$) while avoiding $(p + 1)$-APs — and adjoining $0$ before shifting $+1$ packs all of $\{1, 2, \dots, p\}$ into the start of the set. Walker's 4,199-core-hour search (`arXiv:2203.06045v2`, Section 6) could not discover $Z_5^{(\infty)} + 1$ because both Walker–Walker (2020) and Walker (2025) imposed $0 \in S$ throughout.

**Corollary 1 ($f(p + 2)$ Shift Bound).** *For every prime $p \ge 2$, $\{1\} \cup (Z_p^{(\infty)} + 2)$ is $(p + 2)$-AP-free (any $(p + 2)$-AP in $\{1\} \cup (Z_p^{(\infty)} + 2)$ contains at least $p + 1$ terms in $Z_p^{(\infty)} + 2$, impossible by Theorem 2). Hence $f(p + 2) \ge 1 + H(Z_p^{(\infty)} + 2)$.*

---

### 3.2 Exact Zero-Free Cone Bounds & Certified World Records

For any $x \in K^*(p)$ and shift $\sigma \in \{1, 2\}$, define its zero-free cone $E^*(x) := \{x\} \sqcup \{x p^m + \sum_{t=0}^{m-1} d_t p^t : m \ge 1,\, d_t \in \{1, \dots, p - 1\}\}$ and sum $C^*_\sigma(x) := \sum_{y \in E^*(x)} \frac{1}{y + \sigma}$.

**Lemma 3 (Exact Zero-Free Cone Inequalities).** *For every prime $p \ge 2$, shift $\sigma \ge 1$, and $x \in K^*(p)$:*
$$\frac{p}{x + \sigma} \;\le\; C^*_\sigma(x) \;\le\; \frac{1}{x + \sigma} + \frac{(p - 1)^2}{(p - 1)x + 1}.$$

*Proof.* At level $m \ge 1$, there are $(p - 1)^m$ tails $t = \sum_{i=0}^{m-1} d_i p^i$ satisfying $\frac{p^m - 1}{p - 1} \le t \le p^m - 1$.
- *Lower bound:* For all $m \ge 0$, $x p^m + t + \sigma \le (x + 1) p^m + (\sigma - 1) \le (x + \sigma) p^m$, so $C^*_\sigma(x) \ge \frac{1}{x + \sigma} \sum_{m=0}^{\infty} \left(\frac{p-1}{p}\right)^m = \frac{p}{x + \sigma}$.
- *Upper bound:* For $m = 0$, the exact term is $\frac{1}{x + \sigma}$. For $m \ge 1$, since $\sigma \ge 1$ and $p \ge 2$,
  $$x p^m + t + \sigma \ge x p^m + \frac{p^m - 1}{p - 1} + 1 = \frac{(p - 1)x + 1}{p - 1} p^m + \frac{p - 2}{p - 1} \ge \frac{(p - 1)x + 1}{p - 1} p^m.$$
  Summing $\sum_{m=1}^{\infty} \left(\frac{p - 1}{p}\right)^m = p - 1$ gives $C^*_\sigma(x) \le \frac{1}{x + \sigma} + \frac{(p - 1)^2}{(p - 1)x + 1}$. $\square$

For comparison against Walker's baseline $\{1\} \cup (G_p + 1) = \{1\} \cup (K(\{0, \dots, p - 2\}, p) + 2)$, each standard prefix cone $w \in K(\{0, \dots, p - 2\}, p)$ at shift $2$ satisfies $\frac{p}{w + 2} \le C_2(w) \le \frac{1}{w + 2} + \frac{p - 1}{w}$ (since $0 \le t \le p^m - 1$ implies $w p^m + t + 2 \le (w + 2)p^m$ for all $m \ge 0$, and $w p^m + t + 2 > w p^m$ for $m \ge 1$).

Expanding $Z_p^{(\infty)} = \{0\} \sqcup \bigsqcup_{L=1}^{D-1} K_L^*(p) \sqcup \bigsqcup_{x \in K_D^*(p)} E^*(x)$ in exact integer-scaled arithmetic ($M = 10^{15}$; `verify_erdos_169.py`, Checks 5–7) certifies:

| Target | Construction | Depth $D$ | Exact Certified Interval (`SCALE = 10^{15}`) | Baseline / Prior Record | Strict Certified Gain |
|---|---|---|---|---|---|
| **$f(4) = M_4$** | $A^{**}$ (13-cone surgery on $S_{55}$) | $4$ | $[4.441002127480,\; 4.441002316216]$ | Walker 2025 (5,603 core-hrs): $[4.439753254017,\; 4.439753442697]$ | $> +0.001248684783$ |
| **$f(6) = M_6$** | $Z_5^{(\infty)} + 1$ | $7$ | $[8.2582800242,\; 8.2583140014]$ | Walker 2025 (4,199 core-hrs): $[7.9442461051,\; 7.9443598861]$ | **$> +0.3139201380$** |
| **$f(8) = M_8$** | $Z_7^{(\infty)} + 1$ | $5$ | $[13.7629537655,\; 13.7638155347]$ | $\{1\} \cup (G_7 + 1)$: $[13.5313750923,\; 13.5337964214]$ | **$> +0.2291573441$** |
| **$f(9) = M_9$** | $\{1\} \cup (Z_7^{(\infty)} + 2)$ | $5$ | $[13.7915282500,\; 13.7934237341]$ | $\{1, 2\} \cup (G_7 + 2) \approx 13.563$ | $> +0.228$ |

Check 5 further confirms by exhaustive brute force that $Z_p^{(\infty)}$ has **zero** $(p + 1)$-APs on finite prefixes for $p = 2$ (13 elements, max 4095), $p = 3$ (255 elements, max 2186), $p = 5$ (341 elements, max 624), and $p = 7$ (259 elements, max 342). $\blacksquare$
