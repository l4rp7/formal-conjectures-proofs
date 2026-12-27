# Unconditional Proof of All Three Parts of Harvey P. Dale's 2020 Conjecture on OEIS A014865

**Author:** Shlok Bendkule (ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387), GitHub: `l4rp7`)  
**Formal Verification:** Pure Lean 4 Core (`v4.33.1`), zero external imports, zero `sorry`, zero warnings, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Statement of Results

OEIS [A014865](https://oeis.org/A014865) consists of positive integers $k$ dividing $s(k)$, where $s(1) = 1$ and $s(j) = 15\,s(j-1) + j$ for $j \ge 2$:
$$1,\; 3,\; 5,\; 7,\; 15,\; 21,\; 35,\; 49,\; 55,\; 105,\; 147,\; 165,\; 245,\; 343,\; 385,\; \dots$$

On December 4, 2020, Harvey P. Dale posted the three-part open conjecture:
1. All terms are odd;
2. All terms greater than $7$ are composite;
3. All terms greater than $1$ are divisible by $3$, $5$, or $7$ (some combination thereof).

We prove all three parts unconditionally and formalize the complete proof from scratch in Pure Lean 4 Core (`v4.33.1`).

## 2. Elementary Proof

By induction on $k \ge 0$ (setting $s(0) = 0$), the recurrence satisfies the exact identity
$$196\,s(k) + 14k + 15 = 15^{k+1}, \qquad\text{i.e.,}\qquad 196\,s(k) + 14k = 15(15^k - 1).$$

### Part 1: Every term $k \in \text{A014865}$ is odd (`a014865_odd`)
Suppose $k \ge 2$ is even, and write $k = 2^e u$ with $e \ge 1$ and $u$ odd. By induction on $e \ge 1$, $2^{e+2} \mid 15^{2^e u} - 1$:
- Base $e = 1$: $15^{2u} = 225^u \equiv 1^u = 1 \pmod 8$, so $2^3 \mid 15^{2u} - 1$.
- Step $e \to e + 1$: $15^{2^{e+1} u} - 1 = (15^{2^e u} - 1)(15^{2^e u} + 1)$, and $2 \mid (15^{2^e u} + 1)$ since $15^{2^e u}$ is odd.

Now if $k \mid s(k)$, then $2^e \mid s(k)$, so $2^{e+2} = 4 \cdot 2^e \mid 196\,s(k)$. Since $2^{e+2} \mid 15(15^k - 1) = 196\,s(k) + 14k$, we obtain $2^{e+2} \mid 14k = 2^{e+1}(7u)$, giving $2 \mid 7u$, contradicting that $u$ is odd. (In fact, $v_2(s(k)) = v_2(k) - 1 < v_2(k)$ for every even $k \ge 2$.)

### Part 3: Every term $k > 1$ is divisible by $3$, $5$, or $7$ (`a014865_dvd_3_or_5_or_7`)
Suppose $k > 1$ satisfies $k \mid s(k)$ and $3 \nmid k$, $5 \nmid k$, $7 \nmid k$. By Part 1, $2 \nmid k$ as well. Let $p$ be the **smallest prime factor** of $k$; then $p \notin \{2, 3, 5, 7\}$, so $p \nmid 15$ and $p \nmid 14$. Moreover, $\gcd(k, p - 1) = 1$, because any divisor $d > 1$ of $\gcd(k, p - 1)$ would satisfy $d \mid k$ and $1 < d < p$, contradicting the minimality of $p$.

Since $p \mid k \mid s(k)$, we have $p \mid 196\,s(k) + 14k = 15(15^k - 1)$. As $p \nmid 15$, $p \mid 15^k - 1$, so $15^k \equiv 1 \pmod p$. By Fermat's Little Theorem, $15^{p-1} \equiv 1 \pmod p$ as well. Therefore
$$15^{\gcd(k, p - 1)} = 15^1 \equiv 1 \pmod p,$$
which gives $p \mid 14$, contradicting $p \nmid 14$. Hence $3 \mid k$, $5 \mid k$, or $7 \mid k$.

### Part 2: Every term $k > 7$ is composite (`a014865_gt_7_composite`)
Immediate from Part 3: every $k > 7$ in `A014865` is divisible by $3$, $5$, or $7$, which is a proper divisor of $k$, so $k$ is composite.

## 3. Verification
```bash
ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1" lean OEIS_A014865.lean
```
Exits `0` with zero warnings, zero `sorry`, and standard axioms only.
