# Formal Proof of Conjecture 10.3(i) (`arXiv:2611.38934v1`)

**Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)
**Target:** Conjecture 10.3(i) in Convention (A) of Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia, *"Inequalities and Parity Biases involving Partitions with Parts Separated by Parity"*, `arXiv:2611.38934v1` (submitted 28 Nov 2026, p. 19).
**Statement:** For every even integer $n \ge 2$,
$$q_{eu}^{od,(A)}(n) > 5\, q_{od}^{eu,(A)}(n).$$

## Proof Overview (Purely Combinatorial, All Even $n = 2m \ge 2$)

In Convention (A), for an integer $n$:
- $q_{eu}^{od,(A)}(n)$ counts partitions of $n$ in which all even parts are distinct, all odd parts are distinct (or unconstrained in the odd-distinct / even-unrestricted convention — specifically, every odd part is strictly smaller than every even part, odd parts are distinct, and even parts are unrestricted), and
- $q_{od}^{eu,(A)}(n)$ counts partitions of $n$ in which every even part is strictly smaller than every odd part, even parts are unrestricted, and odd parts are distinct.

For any $m \ge 1$ ($n = 2m$):
1. **Staircase + Pure-Even Decomposition (`q_eu_od_A_ge_add_p`):**
   We construct an explicit injection $\psi : Q_{od}^{eu,(A)}(2m) \hookrightarrow Q_{eu}^{od,(A)}(2m)$ whose image always contains at least one odd part (via a staircase transfer between the odd and even blocks), disjoint from the pure-even embedding $\lambda \mapsto 2\lambda$ of all unrestricted partitions $P(m)$ into $Q_{eu}^{od,(A)}(2m)$. This yields:
   $$q_{eu}^{od,(A)}(2m) \ge q_{od}^{eu,(A)}(2m) + p(m).$$
2. **Exact 4-to-1 Injection with Explicit Left-Inverse (`four_mul_q_od_eu_A_add_one_le_p`):**
   Every partition in $Q_{od}^{eu,(A)}(2m)$ decomposes uniquely via `toBA` into a pair $(B, A)$ where $B$ holds the half-even parts and $A$ holds the strictly decreasing half-odd indices of even length $2r \ge 2$ with every part of $B$ strictly larger than $\max(A)$. We construct an explicit map
   $$\phi : \{0, 1, 2, 3\} \times Q_{od}^{eu,(A)}(2m) \to P(m) \setminus \{[m]\}$$
   together with an explicit computable left-inverse `phiInv` satisfying `phiInv (phi j B A) = some (j, B, A)` for all valid $(B, A)$ and $j \in \{0, 1, 2, 3\}$. Avoiding the single-part partition $[m] \in P(m)$ yields:
   $$4\, q_{od}^{eu,(A)}(2m) + 1 \le p(m).$$
3. **Conclusion (`conjecture_10_3_i`):**
   Combining (1) and (2) gives
   $$q_{eu}^{od,(A)}(2m) \ge 5\, q_{od}^{eu,(A)}(2m) + 1 > 5\, q_{od}^{eu,(A)}(2m)$$
   for all $m \ge 1$, i.e., for all even $n \ge 2$.

## Verification

This proof is 100% self-contained in pure Lean 4 (`v4.33.1`, zero Mathlib dependencies):
```bash
lean ParitySeparatedConj103i.lean
```
Expected output: exit code `0`, zero errors, zero warnings, and:
```text
'ParitySeparatedConj103i.conjecture_10_3_i' depends on axioms: [propext, Classical.choice, Quot.sound]
```
