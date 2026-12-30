# Affirmative Resolution of MathOverflow #512655 (Keccak Cyclic Trace Hyperplane Theorem)

**Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)  
**Date:** 2026-12-30  
**Target:** [MathOverflow #512655](https://mathoverflow.net/questions/512655/does-the-support-of-a-cyclic-trace-of-2-times2-sign-matrices-always-span-a-hyp) (*"Does the support of a cyclic trace of $2\times 2$ sign matrices always span a hyperplane?"*, asked by `ricardorr` on June 26, 2026)  
**Verification:** Pure Lean 4 `v4.33.1` (`1997` lines, zero external dependencies / zero Mathlib imports, exit `0`, `0` errors, `0` warnings, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only)

---

## Theorem Statement

Fix an odd integer $n \ge 1$ and a nonzero vector $b \in \mathbb{Z}_2^n$ (indices taken modulo $n$). For $a \in \mathbb{Z}_2^n$, set
$$g_k = a_{k-1}, \qquad h_k = a_k + a_{k-2} + b_k, \qquad A_k(a)[s,t] = (-1)^{h_k s + g_k s t} \quad (s, t \in \{0,1\}),$$
and define the cyclic trace
$$W_b(a) = \operatorname{Tr}(A_0(a) A_1(a) \cdots A_{n-1}(a)) \in \mathbb{Z}, \qquad \operatorname{Supp}(b) = \{a \in \mathbb{Z}_2^n : W_b(a) \neq 0\}.$$

**Theorem (`KeccakCyclicTrace.mathoverflow_512655`).** For every odd $n \ge 1$ and every nonzero $b \in \mathbb{Z}_2^n$:
1. $\operatorname{Supp}(b)$ is nonempty;
2. $\operatorname{Supp}(b)$ is not contained in any affine subspace of $\mathbb{Z}_2^n$ of codimension $\ge 2$ — i.e., there do not exist linearly independent $c_1, c_2 \in \mathbb{Z}_2^n$ (meaning $c_1 \neq 0$, $c_2 \neq 0$, $c_1 \neq c_2$) and $e_1, e_2 \in \mathbb{Z}_2$ such that $c_1 \cdot a = e_1$ and $c_2 \cdot a = e_2$ for all $a \in \operatorname{Supp}(b)$.

Equivalently, the affine hull of $\operatorname{Supp}(b)$ has dimension at least $n - 1$, and every nonzero component $b \cdot \chi^{-1}$ of the inverse Keccak $\chi$ permutation on $\mathbb{F}_2^n$ (odd $n$) has at most a 1-dimensional space of linear structures.

---

## Proof Overview

The proof combines three completely elementary, self-contained layers:

1. **Exact Trace–Walsh Identity & Bijectivity of $\chi$:**
   Expanding the matrix trace over $s \in \mathbb{Z}_2^n$ gives
   $$W_b(a) = \sum_{s \in \mathbb{Z}_2^n} (-1)^{a \cdot \chi(s) + b \cdot s}, \qquad \chi_i(s) = s_i \oplus s_{i+2} \oplus s_{i+1} s_{i+2}.$$
   For every odd $n \ge 1$, $\chi : \mathbb{Z}_2^n \to \mathbb{Z}_2^n$ is injective (hence bijective): if $\chi(x) = \chi(y)$ with $u = x \oplus y$, a direct Boolean identity shows $u_i = 1 \implies u_{i+2} = 1$. Since $\gcd(2, n) = 1$, $u$ must be constant; $u = \mathbf{1}$ forces $x_{j+1} \oplus x_{j+2} = 1$ for all $j$, which sums to $0 = n \pmod 2$, contradicting odd $n$.

2. **Fourier–Walsh Reduction to Difference-Derivative Sets $U_c$:**
   - **Nonemptiness:** By Parseval/orthogonality over $a \in \mathbb{Z}_2^n$, $\sum_a W_b(a) = 2^n \cdot (-1)^{b \cdot \chi^{-1}(0)} = \pm 2^n \neq 0$, so $\operatorname{Supp}(b) \neq \emptyset$.
   - **Linear-structure criterion:** If $c \cdot a = e$ on $\operatorname{Supp}(b)$ for some $c \neq 0$, then by Walsh inversion on $\chi^{-1}$, every $u \in \mathbb{Z}_2^n$ belonging to the derivative-image set
     $$U_c = \{\, u \in \mathbb{Z}_2^n : \exists x \in \mathbb{Z}_2^n,\; \chi(x \oplus u) \oplus \chi(x) = c \,\}$$
     satisfies $b \cdot u = 0$ (when $e = 0$) or $b \cdot u = 1$ (when $e = 1$). Hence if $\operatorname{Supp}(b)$ lies in a codimension-$\ge 2$ affine subspace defined by linearly independent $c_1, c_2$, then among $\{c_1, c_2, c_1 \oplus c_2\}$ at least one nonzero vector $c$ satisfies $c \cdot a = 0$ identically on $\operatorname{Supp}(b)$, forcing $b \perp U_c$.

3. **Explicit 4-Rule Spanning of $U_c$ for All Odd $n \ge 3$ and All $c \neq 0$:**
   Using the explicit single-zero-run family $z(m, L)$ (zero on $L$ consecutive cyclic coordinates $m+1, \dots, m+L$, one elsewhere) together with the all-ones vector $\mathbf{1}$, four explicit witness rules (`rule_D`, `rule_A`, `rule_B`, `rule_C`) place elements into $U_c$ whenever $c$ has odd weight, adjacent zeros/ones, or a run of zeros following a `1`. By telescoping $b \cdot z(m, L) \oplus b \cdot z(m, L-1) = b_{m+L}$ and analyzing the shortest zero-run / 1-run structure of $c$, any $b \perp U_c$ is forced to satisfy $b = 0$, contradicting $b \neq 0$. (For $n = 1$, no two linearly independent nonzero vectors $c_1, c_2 \in \mathbb{Z}_2^1$ exist.)

---

## Reproducing the Lean 4 Verification

```bash
elan run leanprover/lean4:v4.33.1 lean keccak_cyclic_trace_hyperplane_mo512655.lean
```

Expected output (exit code `0`, zero warnings):
```text
'KeccakCyclicTrace.mathoverflow_512655' depends on axioms: [propext, Classical.choice, Quot.sound]
```
