# Unconditional Proof of Divisibility by 36 and Canonical Factorization for OEIS A394815

**Author:** Shlok Bendkule (ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387), GitHub: `l4rp7`)  
**Formal Verification:** Pure Lean 4 Core (`v4.33.1`), zero external imports, zero `sorry`, zero warnings, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Statement of Results

OEIS [A394815](https://oeis.org/A394815) (Aied Sulaiman, May 1, 2026) consists of averages $k$ of twin prime pairs ($k-1$ and $k+1$ both prime) such that $\gcd(k, \sigma(k)) = 2$, where $\sigma(k) = \sum_{d \mid k} d$. The sequence begins:
$$5652,\; 6948,\; 16452,\; 20772,\; 27792,\; 44532,\; 65700,\; 67428,\; \dots$$
The entry states the open conjecture: *"every term is divisible by 36."*

We prove this conjecture unconditionally and establish the complete canonical factorization of all terms in `A394815`:

**Theorem (Divisibility by 36 & Canonical Structure of A394815).** *Let $k \in \mathbb{N}$ satisfy $k-1$ prime, $k+1$ prime, and $\gcd(k, \sigma(k)) = 2$. Then:*
1. **$6 \mid k$** (`a394815_dvd_6`).
2. **$v_2(k) \ge 2$ is even** (`a394815_v2_pos_even`), hence $4 \mid k$.
3. **$v_3(k) \ge 2$ is even** (`a394815_v3_pos_even`), hence $9 \mid k$.
4. **$36 \mid k$** (`a394815_dvd_36`), resolving the open conjecture on OEIS A394815.
5. **Canonical Factorization** (`a394815_canonical_factorization`): Every prime $p$ dividing $k$ to an odd exponent $e$ satisfies $p \equiv 1 \pmod{12}$ and $e \equiv 1 \pmod 4$ (`a394815_odd_exp_prime_congruence`), and there is a **unique** such prime (`a394815_at_most_one_odd_exp_prime`). Consequently, every term of A394815 has the exact form
   $$k = p \cdot s^2 \quad \text{with } p \text{ prime},\; p \equiv 1 \pmod{12},\; \text{and } 6 \mid s.$$

## 2. Elementary Proof

Let $k \in \text{A394815}$. Since $k = 4$ gives $\sigma(4) = 7$ and $\gcd(4, 7) = 1 \neq 2$, we have $k \ge 6$, so $k-1$ and $k+1$ are primes greater than $3$; hence $2 \mid k$ and $3 \mid k$ (i.e., $6 \mid k$).

1. **Evenness of $v_2(k)$ ($\implies 4 \mid k$):** Let $2^e \parallel k$ with $e \ge 1$. If $e = 2r + 1$ were odd, then $\sigma(2^e) = \sum_{i=0}^{2r+1} 2^i = \sum_{j=0}^{r} 2^{2j}(1 + 2)$ is divisible by $3$. By multiplicativity of $\sigma$, $3 \mid \sigma(k)$, so $3 \mid \gcd(k, \sigma(k)) = 2$, a contradiction. Thus $e \ge 2$ is even, and $4 \mid k$.
2. **Evenness of $v_3(k)$ ($\implies 9 \mid k$):** Let $3^f \parallel k$ with $f \ge 1$. If $f = 2r + 1$ were odd, then $\sigma(3^f) = \sum_{j=0}^{r} 3^{2j}(1 + 3)$ is divisible by $4$. By multiplicativity, $4 \mid \sigma(k)$, and since $4 \mid k$, we get $4 \mid \gcd(k, \sigma(k)) = 2$, a contradiction. Thus $f \ge 2$ is even, and $9 \mid k$.
3. **Divisibility by 36:** Since $\gcd(4, 9) = 1$, $4 \mid k$ and $9 \mid k$ imply $36 \mid k$.
4. **Canonical Form $k = p \cdot s^2$:** Notice $k$ cannot be a perfect square $t^2$ (otherwise $t \ge 3$ and $k - 1 = (t - 1)(t + 1)$ is composite). Hence at least one prime $p$ divides $k$ to an odd exponent $e$. Since $v_2(k)$ and $v_3(k)$ are even, $p \ge 5$.
   - If $p \equiv 2 \pmod 3$, then $3 \mid (1 + p) \mid \sigma(p^e) \mid \sigma(k)$, giving $3 \mid \gcd(k, \sigma(k)) = 2$, contradiction; hence $p \equiv 1 \pmod 3$.
   - If $p \equiv 3 \pmod 4$, then $4 \mid (1 + p) \mid \sigma(p^e) \mid \sigma(k)$, giving $4 \mid \gcd(k, \sigma(k)) = 2$, contradiction; hence $p \equiv 1 \pmod 4$, so $p \equiv 1 \pmod{12}$.
   - Since $p \equiv 1 \pmod 4$, $\sigma(p^e) \equiv e + 1 \pmod 4$. If $e \equiv 3 \pmod 4$, then $4 \mid \sigma(p^e) \mid \sigma(k)$, contradiction; hence $e \equiv 1 \pmod 4$.
   - If two distinct primes $p_1 \neq p_2$ divided $k$ to odd exponents $e_1, e_2$, then $2 \mid \sigma(p_1^{e_1})$ and $2 \mid \sigma(p_2^{e_2})$, so $4 \mid \sigma(p_1^{e_1})\sigma(p_2^{e_2}) \mid \sigma(k)$, giving $4 \mid \gcd(k, \sigma(k)) = 2$, contradiction.
   - Thus $p$ is unique, so $k/p$ has all even prime exponents and is a square $s^2$; since $6 \mid k$ and $\gcd(p, 6) = 1$, $6 \mid s$.

## 3. Prior-Art Note
The related conjectures on OEIS `A394757` ($18 \mid k$ and $\gcd(k, \sigma(k)) \in \{2, 3\}$) were previously proved and formalized in Lean by TruReturing (September 2026). The `A394815` conjecture ($36 \mid k$) and the canonical structural classification above are distinct and were unproved across OEIS, GitHub, TruReturing, and arXiv as of December 27, 2026.

## 4. Verification
```bash
ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1" lean OEIS_A394815.lean
```
Produces exit code `0`, zero warnings, zero `sorry`, and standard Lean 4 Core axioms only.
