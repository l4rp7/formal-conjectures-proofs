# Submission for erdosproblemaday.com/submit — Erdős Problem #301

**Problem:** Erdős Problem #301 (Asymptotic upper bound on $f(N)$)  
**Author:** Shlok Bendkule (ORCID: 0009-0004-8376-4387)  
**Repository & Verification Artifacts:** https://github.com/l4rp7/formal-conjectures-proofs/tree/main/erdos-301

## Summary of New Dual-Verified Record

We improve the asymptotic upper bound for Erdős Problem #301 to:

$$f(N) \le \left(\frac{192041}{244608} + o(1)\right) N \approx 0.78509697\,N.$$

This improves both the Nov 21, 2026 dual-verified bound ($743221/943488 \approx 0.78773763$) and the single-program bound ($2599157/3302208 \approx 0.78709692$).

## Method & Exact Ingredients

Working on $M = 1441440 = 2^5 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ ($\delta_{1441440} = 55/252$), we compute exact divisor-block deficiency profiles $h_m(d) = |D(m) \cap [1, d]| - F_m(d)$ for four divisors of $M$:
1. $m = 10080$ (full profile, all 72 divisors up to $d = 10080$; $F_{10080}(10080) = 19, h = 53$),
2. $m = 110880 = 11 \cdot 10080$ (all 59 divisors up to $d = 180$; $F_{110880}(180) = 25, h = 34$),
3. $m = 131040 = 13 \cdot 10080$ (all 62 divisors up to $d = 234$; $F_{131040}(234) = 26, h = 36$),
4. $m = 720720$ (all 49 divisors up to $d = 91$; $F_{720720}(91) = 26, h = 23$).

Propagating exact disjoint-partition lower bounds $h_m(d) \ge h_{p^{a-1}m_0}(d) + h_{p^{e-a}m_0}(\lfloor d/p^a \rfloor)$ bottom-up across the divisor lattice of $1441440$ yields $W_{1441440} = 157701/160160$ and
$$1 - \frac{55}{252} \cdot \frac{157701}{160160} = \frac{192041}{244608} \approx 0.785096971481.$$

## Independent Dual Verification

- Every one of the 242 exact checkpoints across the four moduli was independently computed and matched 100% by two separate C++17 exact branch-and-bound bitset-DP solvers (`primary_dfs_omp.cpp` using OpenMP task queues, and `indep_verifier_threads.cpp` using `std::thread` dynamic work-stealing + precomputed 2-term Egyptian-fraction conflict masks).
- All 96 witness subsets and the exact rational assembly (`55/252`, `157701/160160`, `192041/244608`) are verified in exact `fractions.Fraction` arithmetic by `verify_record.py` (< 1 second runtime).
