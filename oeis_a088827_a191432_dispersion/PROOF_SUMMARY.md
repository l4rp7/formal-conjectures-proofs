# Proof of John Tyler Rascoe's Conjecture on OEIS A088827 and OEIS A191432

- **Author**: Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)
- **Targets**: [OEIS A088827](https://oeis.org/A088827) (Formula Conjecture, Jul 12 2022) & [OEIS A191432](https://oeis.org/A191432) (Comment Conjecture, Jul 12 2022)
- **Verification**: Pure Lean 4 Core `v4.33.1` (zero external imports, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only)

## Statement
Let $S = \text{A088827}$ be the strictly increasing 1-indexed sequence of positive even integers that are even squares or twice squares (equivalently, positive even integers with odd divisor sum $\sigma(m)$, i.e., odd abundance $\sigma(m) - 2m$). Every element of $S$ has a unique representation $(2r+1)^2 \cdot 2^{c+1}$ with $r, c \ge 0$.

Let $D(r, c)$ ($r, c \ge 0$) be the 0-indexed dispersion table of the nonhomogeneous Beatty sequence
$$s(n) = \left\lfloor n\sqrt{2} + \frac{1}{\sqrt{2}} \right\rfloor = \left\lfloor \sqrt{2n(n+1)} \right\rfloor \quad (\text{OEIS A001953}),$$
defined by setting column 0 to be the strictly increasing enumeration of $\mathbb{Z}_{\ge 1} \setminus \{s(k) : k \ge 1\}$ (OEIS A001954) and $D(r, c+1) = s(D(r, c))$ (OEIS A191432).

**Theorem (`rascoe_a088827_a191432_conjecture`)**:
1. For all $r, c \ge 0$, $D(r, c) = \#\{x \in S : x \le (2r+1)^2 \cdot 2^{c+1}\}$.
2. Every integer $n \ge 1$ occurs at a unique $(r, c)$ in $D$.
3. Whenever $D(r, c) = n$, the $n$-th term of OEIS A088827 is
   $$\text{A088827}(n) = (2r+1)^2 \cdot 2^{c+1}.$$

## Proof Overview
1. **Exact Counting Formula (`countA088827_eq_card`)**: Because even squares $4u^2$ ($u \ge 1$) and twice-squares $2v^2$ ($v \ge 1$) are disjoint (by the irrationality of $\sqrt{2}$, `two_mul_sq_ne_sq`), the counting function of $S$ up to $M$ is exactly
   $$N(M) = \left\lfloor \sqrt{\lfloor M/4 \rfloor} \right\rfloor + \left\lfloor \sqrt{\lfloor M/2 \rfloor} \right\rfloor.$$
2. **Exact Integer Characterization of $s(n)$ (`s_spec`)**: Since $(2n+1)^2 = 2 \cdot 2n(n+1) + 1$ is odd, $m = s(n) \iff 2m^2 < (2n+1)^2 < 2(m+1)^2$.
3. **Doubling Identity (`countA088827_double`)**: For every $m \in S$, $N(2m) = s(N(m))$.
   - *Case 1 ($m = 4u^2$)*: With $k = \lfloor \sqrt{2u^2} \rfloor$ ($k^2 < 2u^2 < (k+1)^2$), $N(m) = u + k$ and $N(2m) = 2u + k$, and both bounds $2(2u+k)^2 < (2u+2k+1)^2 < 2(2u+k+1)^2$ reduce to $2(k+1)^2 > 4u^2$ and $4u^2 > 2k^2$.
   - *Case 2 ($m = 2v^2$)*: With $j = \lfloor \sqrt{\lfloor v^2/2 \rfloor} \rfloor$ and $w = \lfloor \sqrt{2v^2} \rfloor \in \{2j, 2j+1\}$, $N(m) = v + j$ and $N(2m) = v + w$, and in both subcases ($w = 2j$ and $w = 2j+1$) the integer inequalities $2(v+w)^2 < (2v+2j+1)^2 < 2(v+w+1)^2$ follow directly from $2j^2 < v^2 < 2(j+1)^2$ and $w^2 < 2v^2 < (w+1)^2$.
4. **Dispersion Identification (`R_is_dispersion_of_s`, `dispersion_unique`)**: Defining $R(r, c) = N((2r+1)^2 \cdot 2^{c+1})$, the doubling identity gives $R(r, c+1) = s(R(r, c))$. Since $R : \mathbb{N}^2 \to \mathbb{N}_{\ge 1}$ is a bijection, $\{R(r, 0) : r \ge 0\} = \mathbb{N}_{\ge 1} \setminus \{s(k) : k \ge 1\}$ in strictly increasing order, with closed form $R(r, 0) = (2r+1) + \lfloor \sqrt{(2r+1)^2 / 2} \rfloor$ (OEIS A001954). Uniqueness of the dispersion forces $D(r, c) = R(r, c)$ for all $r, c \ge 0$, whence $\text{A088827}(n) = (2r+1)^2 \cdot 2^{c+1}$.
