# Erdős Problem #301 — Dual-Verified Asymptotic Upper Bound: $f(N) \le \left(\frac{192041}{244608} + o(1)\right)N \approx 0.78509697\,N$

**Author:** Shlok Bendkule (ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387))  
**Problem:** [Erdős Problem #301](https://www.erdosproblems.com/301) | [erdosproblemaday.com/problem/301](https://erdosproblemaday.com/problem/301) | OEIS [A390394](https://oeis.org/A390394)  
**Status:** Open (new dual-verified asymptotic upper bound)

## Main Result

Let $f(N)$ be the maximum size of a subset $A \subseteq \{1, \dots, N\}$ containing no solution to
$$\frac{1}{a} = \frac{1}{b_1} + \dots + \frac{1}{b_k} \qquad (k \ge 2,\ a, b_1, \dots, b_k \in A \text{ distinct}).$$

Using exact divisor-block deficiency profiles $h_M(t) = |D(M) \cap [1, t]| - F_M(t)$ propagated across the divisor lattice of $M = 1441440 = 2^5 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$, we prove:

$$\limsup_{N \to \infty} \frac{f(N)}{N} \le \frac{192041}{244608} \approx 0.785096971481.$$

Specifically:
- $\delta_{1441440} = \prod_{p^e \parallel 1441440} \frac{1 - 1/p}{1 - p^{-(e+1)}} = \frac{55}{252}$,
- $W_{1441440} = \sum_{d \mid 1441440} \frac{\underline{h}_{1441440}(d) - \underline{h}_{1441440}(d^-)}{d} = \frac{157701}{160160}$,
- $C_{1441440} = 1 - \delta_{1441440} W_{1441440} = 1 - \frac{55}{252} \cdot \frac{157701}{160160} = \frac{192041}{244608} \approx 0.78509697$.

### Comparison with Prior Records

| Source | Modulus $M$ | Verification | Exact Bound | Decimal |
| :--- | :--- | :--- | :--- | :--- |
| Della Pietra (Jul 30, 2026) | $5040$ | Verified | $15437/19344$ | $0.79802523$ |
| C. D. Orakwue (Nov 21, 2026) | $10080$ | Dual-checked | $2233/2808$ | $0.79522792$ |
| Nguyen Trong Nhan (Nov 20, 2026) | $720720$ | Verified | $61487/77376$ | $0.79465209$ |
| erdosproblemaday.com (Nov 21, 2026) | $1441440$ | Dual-verified | $743221/943488$ | $0.78773763$ |
| erdosproblemaday.com (Nov 21, 2026) | $1441440$ | Single-program | $2599157/3302208$ | $0.78709692$ |
| **This work (Dec 10, 2026)** | **$1441440$** | **Dual-verified** | **$192041/244608$** | **$0.78509697$** |

## Exact Dual-Verified Input Profiles

All 242 exact prefix values $(d, F_M(d), h_M(d))$ across the four required moduli were computed independently by two separate C++17 exact branch-and-bound bitset-DP solvers (`solvers/primary_dfs_omp.cpp` using OpenMP task splitting and `solvers/indep_verifier_threads.cpp` using `std::thread` dynamic work-stealing and precomputed 2-term Egyptian-fraction conflict bitmasks), with 100% agreement on every checkpoint and 96 explicit witness subsets independently verified in exact arbitrary-precision arithmetic:

| Modulus $M$ | Factorization | Verified Range | Checkpoints | Final $(F, h)$ | Witnesses Verified |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $10080$ | $2^5 \cdot 3^2 \cdot 5 \cdot 7$ | $d \le 10080$ (full) | 72 | $(19, 53)$ | 19 |
| $110880$ | $2^5 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11$ | $d \le 180$ | 59 | $(25, 34)$ | 25 |
| $131040$ | $2^5 \cdot 3^2 \cdot 5 \cdot 7 \cdot 13$ | $d \le 234$ | 62 | $(26, 36)$ | 26 |
| $720720$ | $2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ | $d \le 91$ | 49 | $(26, 23)$ | 26 |

The key new ingredient over prior $M = 1441440$ bounds is the full exact profile for $M = 10080$ combined with deep exact profiles for both prime refinements $M = 110880 = 11 \cdot 10080$ ($d \le 180$) and $M = 131040 = 13 \cdot 10080$ ($d \le 234$), plus $M = 720720$ ($d \le 91$), propagated via exact disjoint-partition inequalities
$$h_m(d) \ge h_{p^{a-1} m_0}(d) + h_{p^{e-a} m_0}(\lfloor d / p^a \rfloor) \qquad (p^e \parallel m,\ m_0 = m/p^e,\ 1 \le a \le e).$$

## Quick Verification

Verify all 242 checkpoints, all 96 witnesses, and the exact rational bound in under 1 second:

```bash
python3 verify_record.py
```

Reproduce from scratch with both independent C++17 solvers:

```bash
g++ -O3 -march=native -fopenmp -std=c++17 solvers/primary_dfs_omp.cpp -o primary_dfs_omp
g++ -O3 -march=native -pthread -std=c++17 solvers/indep_verifier_threads.cpp -o indep_verifier_threads

./indep_verifier_threads 10080 10080 > profiles/verif_10080.txt
./indep_verifier_threads 110880 180  > profiles/verif_110880.txt
./indep_verifier_threads 131040 234  > profiles/verif_131040.txt
./indep_verifier_threads 720720 91   > profiles/verif_720720.txt
```
