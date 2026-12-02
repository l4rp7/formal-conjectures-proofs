# Ready-to-Paste OEIS Comments — Dec 2, 2026
**Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`)

## 1. OEIS A189202 (Vladimir Shevelev, May 2, 2011 — PROVED)
```text
The conjecture is true: a(n) > 0 for all n >= 2. Proof: Define r_0 = k_0 = 0, m_j = 2^(r_j) * n^(k_j), r_{j+1} = m_j*(n-1), and k_{j+1} = 2*m_j*(n-1) for j >= 0. Since x < b^x for b >= 2 and x >= 0, (m_j) is strictly increasing, and for 0 <= i < j <= 4 we have m_i*(n-1) <= r_j < 2^(r_j) and 2*m_i*(n-1) <= k_j < n^(k_j). Thus for m = m_i + m_j, the base-2 digits of m_j*(n-1) and m_i*(n-1) do not overlap and the base-n digits of 2*m_j*(n-1) and 2*m_i*(n-1) do not overlap, giving s_2(m*(n-1)) = s_2(m_j*(n-1)) + s_2(m_i*(n-1)) and s_n(2*m*(n-1))/(n-1) = s_n(2*m_j*(n-1))/(n-1) + s_n(2*m_i*(n-1))/(n-1). By the pigeonhole principle on the 5 parity pairs in {0,1}^2 for j = 0..4, there exist 0 <= i < j <= 4 with equal parities, so m = m_i + m_j > 0 satisfies both conditions. - _Shlok Bendkule_, Dec 02 2026
```

## 2. OEIS A228885 (Zhi-Wei Sun, 2013 & Ridouane Oudra, 2025 — PROVED)
```text
Both Zhi-Wei Sun's conjecture (Sep 06 2013) and Ridouane Oudra's conjectured closed-form formulas (Mar 13 2025) are true. Proof: Reindex rows and columns via i -> i mod n to obtain H_n indexed by Z/nZ with (H_n)_{x,y} = [gcd(x+y, n) = 1]; simultaneous row/column reindexing preserves the determinant, so a(n) = det(H_n). For non-squarefree n, a(n) = 0. For coprime u, v >= 1, the Chinese Remainder Theorem isomorphism Z/(uv)Z -> Z/uZ x Z/vZ conjugates H_{uv} to H_u (x) H_v, giving a(uv) = a(u)^v * a(v)^u. For prime p, H_p = J_p*(1*1^T - I_p) where J_p is the permutation matrix of x -> -x mod p, yielding a(p) = (-1)^floor(p/2)*(p - 1). For squarefree n = Product_{p|n} p, induction gives a(n) = Product_{p|n} ((-1)^floor(p/2)*(p-1))^(n/p). The sign exponent satisfies Sum_{p|n} (n/p)*floor(p/2) == floor(n/2) == n*(n-1)/2 (mod 2), and since each p|n divides exactly n/p integers k in 1..n, Product_{p|n} (p-1)^(n/p) = Product_{k=1..n} phi(gcd(n,k)) = Product_{d|n} phi(d)^phi(n/d) > 0. - _Shlok Bendkule_, Dec 02 2026
```

## 3. OEIS A074216 (R. J. Mathar, May 19, 2020 — PROVED)
```text
a(n) = A072864(n)^2. (Conjectured by R. J. Mathar, May 19 2020; proof: writing m = 2^a * u with u odd gives sigma(2*m^2) = (2^(2a+2) - 1) * sigma(u^2), which is always odd, so 2 never divides sigma(2*m^2). Moreover, for any prime p and N >= 1, the divisors of p*N not divisible by p coincide with those of N, so sigma(p*N) == sigma(N) (mod p). Taking p = 3 and N = m^2 gives sigma(3*m^2) == sigma(m^2) (mod 3). Hence the smallest k > 1 dividing sigma(k*m^2) equals 3 iff 3 | sigma(m^2).) - _Shlok Bendkule_, Dec 02 2026
```

## 4. OEIS A060264 (Charles R Greathouse IV, Dec 3, 2022 — PROVED)
```text
The conjecture of Charles R Greathouse IV is true: for every n > 2 and every prime p, the squares 1^2, 2^2, ..., n^2 are pairwise distinct modulo p iff p > 2n. Proof: If p > 2n and 1 <= a < b <= n, then 0 < b - a < b + a <= 2n - 1 < p, so p cannot divide (b - a)(b + a) = b^2 - a^2. Conversely, if p <= 2n, then for p = 2 we have 1^2 == 3^2 (mod 2) (since n >= 3), while for odd p <= 2n - 1, a = (p - 1)/2 and b = (p + 1)/2 satisfy 1 <= a < b <= n and b^2 - a^2 = p, giving a^2 == b^2 (mod p). Hence the least such prime is the smallest prime > 2n, i.e., a(n). - _Shlok Bendkule_, Dec 02 2026
```

## 5. OEIS A059442 (Jianglin Luo, Jan 8, 2024 — DISPROVED)
```text
The Fence conjecture above is false. At (m, n) = (4, 7), A008284_T(9, 4) = 6, so the conjectured upper bound is 7*6 + 4 + 1 = 47, whereas R(4, 7) >= 49 (Exoo 1989; see Radziszowski's Dynamic Survey). Moreover, on the diagonal m = n, A008284_T(3m-6, m) <= A000041(2m-6) < exp(pi*sqrt(4(m-3)/3)) is subexponential in m, while Erdos's 1947 probabilistic lower bound R(m, m) > N whenever binomial(N, m) < 2^(binomial(m, 2) - 1) is exponential; this refutes the bound for every m >= 74 (verified directly for 74 <= m <= 122 and analytically for all m >= 122). - _Shlok Bendkule_, Dec 02 2026
```

## 6. OEIS A239455 (Gus Wiseman, Aug 11, 2025 — PROVED)
```text
Gus Wiseman's Aug 11 2025 conjecture is true. Proof: Let y be a partition of n >= 1 with distinct parts v_1,...,v_k and multiplicities m_1,...,m_k. By definition of LS(p), y is Look-and-Say iff there exist pairwise disjoint nonempty finite sets S_1,...,S_k of positive integers with sum(S_i) = m_i. (<=) Taking S_i to be the run-lengths of v_i in a distinct-run-length permutation gives such disjoint sets. (=>) Choose such (S_1,...,S_k) minimizing N = sum |S_i|. If |S_i| >= 2 + sum_{j != i} |S_j|, let U = Union_{j != i} S_j (|U| <= |S_i| - 2) and a = max(S_i); the |S_i| - 1 distinct sums {a + x : x in S_i \ {a}} lie outside S_i, so by pigeonhole some a + x lies outside U, and replacing {a, x} with {a + x} decreases N by 1, contradiction. Thus 2*|S_i| <= N + 1 for all i, so the labeled runs {(v_i, r)} can be greedily interleaved with no adjacent equal values v_i, yielding a permutation of y with all distinct run-lengths. - _Shlok Bendkule_, Dec 02 2026
```

## 7. OEIS A179929 (Peter Bala, Feb 20, 2026 — PROVED)
```text
Peter Bala's Feb 20 2026 conjecture is true; more precisely, a(n + phi(k)) == a(n) (mod k) for all k >= 1 and all n >= k. Proof: Using Stanislav Sykora's formula a(n) = Sum_{m=0..n} 3^(n-m)*(-1)^m*m!*S(n+1,m+1) with m!*S(n+1,m+1) = Sum_{r=0..m} (-1)^(m-r)*binomial(m,r)*(r+1)^n, it suffices by CRT and multiplicativity of phi to check prime powers k = p^e. Since p^e | m! for all m >= p*e: (i) if p = 3 and n >= 4*e - 1, every term has either 3^e | m! or 3^e | 3^(n-m), so a(n) == 0 (mod 3^e); (ii) if p != 3 and n >= p*e - 1, truncating at m < p*e leaves 3^(n-m) invariant under n -> n + phi(p^e) by Euler's theorem, while (r+1)^n is invariant by Euler's theorem if p does not divide r+1 and vanishes mod p^e if p | (r+1) (as n >= e). Since p*e - 1 <= p^e <= k and 4*e - 1 <= 3^e <= k, the congruence holds for all n >= k, so the minimal eventual period divides phi(k). - _Shlok Bendkule_, Dec 02 2026
```
