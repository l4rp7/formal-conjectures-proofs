# Unconditional Proof of the OEIS A068991 Conjecture (Benoit Cloitre, 2003)

- **Author:** Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: `l4rp7`)
- **Formal Verification:** Pure Lean 4 Core `v4.33.1` (zero external imports, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only)

## Conjecture Statement (OEIS A068991)
Let $k \ge 1$ be a squarefree positive integer such that
$$S(k) := \sum_{d \mid k} \frac{\sigma(d)}{\phi(d)} \in \mathbb{Z}.$$
Then $k$ divides the denominator of the $2k$-th Bernoulli number $B_{2k}$ (OEIS A002445($k$)).

## Proof Summary
1. **Multiplicative Reduction (`inA068991_squarefree_iff`):**
   Since $\sigma$ and $\phi$ are multiplicative and $k = \prod_{p \mid k} p$ is squarefree,
   $$S(k) = \prod_{p \mid k} \left(1 + \frac{p+1}{p-1}\right) = \prod_{p \mid k} \frac{2p}{p-1} = \frac{2^{\omega(k)} k}{\phi(k)}.$$
   Hence $k \in \text{A068991} \iff \phi(k) \mid 2^{\omega(k)} k$.

2. **Von Staudt–Clausen Reduction:**
   By the von Staudt–Clausen theorem, $\operatorname{denom}(B_{2k}) = \prod_{p \text{ prime},\ (p-1)\mid 2k} p$. Because $k$ is squarefree, $k \mid \operatorname{denom}(B_{2k})$ holds if and only if $(p - 1) \mid 2k$ for every prime $p \mid k$. For any odd prime $p \mid k$, the odd part of $p - 1$ divides the odd part of $\phi(k)$, which divides the odd part of $2^{\omega(k)} k$, namely the odd part of $k$ (hence divides $2k$). It therefore suffices to bound $v_2(p - 1) \le v_2(2k)$.

3. **Odd Prime-Chain Classification (`odd_chain_classification` & `a068991_squarefree_odd_classification`):**
   Let $L = \{q_1 < q_2 < \dots < q_t\}$ be any finite set of odd primes with $v_2(q_i - 1) = 1$ (i.e. $q_i \equiv 3 \pmod 4$) satisfying $\prod_{q \in L} \frac{q-1}{2} \mid \prod_{q \in L} q$.
   - The smallest prime $q_1$ has no prime factors of $(q_1 - 1)/2$ in $L$, so $(q_1 - 1)/2 = 1 \implies q_1 = 3$.
   - The second prime $q_2$ satisfies $(q_2 - 1)/2 \mid 3$ and $q_2 > 3$, so $q_2 = 7$.
   - Since $3$ is already consumed by $(7 - 1)/2 = 3$, any third prime $q_3$ would satisfy $(q_3 - 1)/2 \mid 7$ and $q_3 > 7$, forcing $q_3 = 15$ (composite).
   Hence $L \in \{\emptyset, \{3\}, \{3, 7\}\}$. In particular, the **only odd squarefree terms of A068991 are $k \in \{1, 3, 21\}$**, all of which satisfy $v_2(p - 1) = 1 = v_2(2k)$ for every prime $p \mid k$.

4. **2-adic Obstruction for Even Squarefree $k$ (`a068991_squarefree_v2_le_two`):**
   If $k$ is even and squarefree, $v_2(k) = 1$ and $v_2(2k) = 2$, while $v_2(2^{\omega(k)} k) = \omega(k) + 1 = (\omega(k) - 1) + 2$.
   Thus $\sum_{\text{odd } p \mid k} (v_2(p - 1) - 1) \le 2$.
   Suppose some odd prime $p_0 \mid k$ had $v_2(p_0 - 1) \ge 3$. Then $v_2(p_0 - 1) = 3$ (so $p_0 = 8u + 1$ with $u$ odd) and every other odd prime $q \mid k$ has $v_2(q - 1) = 1$.
   Restricting to the set $L = \{q \mid k : q \text{ odd prime},\ q < p_0\}$, every prime factor of $u$ and of $(q - 1)/2$ ($q \in L$) is odd and strictly less than $p_0$, so
   $$u \cdot \prod_{q \in L} \frac{q - 1}{2} \;\Big|\; \prod_{q \in L} q.$$
   By the odd prime-chain classification, $L \in \{\emptyset, \{3\}, \{3, 7\}\}$:
   - $L = \emptyset \implies u \mid 1 \implies u = 1 \implies p_0 = 9$ (composite);
   - $L = \{3\} \implies u \mid 3 \implies u \in \{1, 3\} \implies p_0 \in \{9, 25\}$ (composite);
   - $L = \{3, 7\} \implies 3u \mid 21 \implies u \mid 7 \implies u \in \{1, 7\} \implies p_0 \in \{9, 57\}$ (composite).
   Contradiction in all cases. Therefore $v_2(p - 1) \le 2 = v_2(2k)$ for every odd prime $p \mid k$, so $(p - 1) \mid 2k$ for all $p \mid k$, and $k \mid \operatorname{denom}(B_{2k})$. Q.E.D.

## Ready-to-Submit OEIS Comment Draft (Stage-Only; Do Not Submit Automatically)
> The conjecture above is true. For squarefree $k$, multiplicativity gives $\sum_{d \mid k} \sigma(d)/\phi(d) = 2^{\omega(k)} k / \phi(k)$, so $k \in \text{A068991} \iff \phi(k) \mid 2^{\omega(k)} k$. By von Staudt–Clausen, $k \mid \text{A002445}(k)$ iff $(p-1) \mid 2k$ for every prime $p \mid k$. For odd primes $p \mid k$, the odd part of $p-1$ divides the odd part of $\phi(k)$, hence divides $k$. For the 2-adic valuation, if $k$ is odd then $v_2(\phi(k)) \le \omega(k)$ forces $v_2(p-1) = 1$ for all $p \mid k$, and an induction on prime factors in increasing order forces $k \in \{1, 3, 21\}$ (so these are the only odd squarefree terms). If $k$ is even and squarefree, $v_2(2k) = 2$ and $\sum_{\text{odd } p \mid k} (v_2(p-1) - 1) \le 2$; if some odd prime $p_0 \mid k$ had $v_2(p_0 - 1) = 3$, then every other odd prime $q \mid k$ would satisfy $v_2(q-1) = 1$, forcing the odd prime factors of $k$ below $p_0$ to form a subset $L \in \{\emptyset, \{3\}, \{3, 7\}\}$ and $u = (p_0 - 1)/8$ to divide $1$, $3$, or $7$ respectively, yielding $p_0 \in \{9, 25, 57\}$, none prime. Thus $v_2(p-1) \le v_2(2k)$ for all $p \mid k$, proving $(p-1) \mid 2k$ and $k \mid \text{A002445}(k)$. - _Shlok Bendkule_, Dec 27 2026
