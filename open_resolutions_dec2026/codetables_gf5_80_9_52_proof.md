# Record-Breaking Linear Code: $[80, 9, 52]_5$ over $\mathbb{F}_5$

**Author:** Shlok Bendkule (`l4rp7`) · ORCID: [0009-0004-8376-4387](https://orcid.org/0009-0004-8376-4387) · Portfolio: [https://l4rp7.github.io/](https://l4rp7.github.io/)  
**Date:** December 5, 2026  
**Benchmark:** Markus Grassl's [CodeTables.de](https://www.codetables.de/BKLC/BKLC.php?q=5&n=80&k=9)

## Result Summary

| Parameter | Value |
| :--- | :--- |
| Field | $\mathbb{F}_5 = \mathrm{GF}(5)$ |
| Length $n$ | $80$ |
| Dimension $k$ | $9$ |
| Previous Lower Bound | $d = 51$ (upper bound $57$) |
| **New Lower Bound** | **$d = 52$** ($+1$ improvement) |
| Prior Record Age | Last modified **2008-05-17** (**18 years, 6 months, 18 days** as of Dec 5, 2026; also listed as 51 in Brouwer's table as of 2007-02-13) |
| Prior Construction | Puncturing of a $[81, 9, 52]_5$ quasi-cyclic code of degree 9 at coordinate 81 |

## Algebraic Construction

The new $[80, 9, 52]_5$ code is a 1-generator quasi-cyclic (QC) linear code of index $p = 4$ and co-index $m = 20$ ($n = 4 \times 20 = 80$) over $\mathbb{F}_5$, constructed from a **reducible** degree-9 check polynomial dividing $x^{20} - 1 = (x^4 - 1)^5$:

- **Check polynomial:**
  $$h(x) = (x - 1)^3 (x - 2)^2 (x - 3)^2 (x - 4)^2 = x^9 + 4x^8 + 3x^5 + 2x^4 + x + 4 \in \mathbb{F}_5[x]$$
- **Base generator polynomial:**
  $$g(x) = \frac{x^{20} - 1}{h(x)} = x^{11} + x^{10} + x^9 + x^8 + 3x^7 + 3x^6 + 3x^5 + 3x^4 + x^3 + x^2 + x + 1$$
- **Block multipliers** $a_i(x) \in \mathbb{F}_5[x] / (h(x))$ (coefficients $c_0, \dots, c_8$):
  - $a_0(x) = [3, 4, 0, 2, 4, 4, 1, 1, 0]$
  - $a_1(x) = [3, 3, 1, 2, 2, 4, 0, 1, 0]$
  - $a_2(x) = [2, 2, 1, 3, 3, 4, 1, 0, 0]$
  - $a_3(x) = [2, 0, 0, 0, 0, 0, 0, 0, 1]$

For each basis message $u_r(x) = x^r$ ($0 \le r < 9$), block $i$ of row $r$ of the $9 \times 80$ generator matrix $G$ is given by $((x^r a_i(x)) \bmod h(x)) \cdot g(x)$.

## Exhaustive Independent Verification

Verified independently by two separate implementations (compiled C++ DFS over all $5^9 - 1$ combinations and standalone Python/NumPy blockwise enumeration in [`verify_codetables_gf5_80_9_52.py`](verify_codetables_gf5_80_9_52.py)) directly on the explicit $9 \times 80$ generator matrix $G$ ([`codetables_gf5_80_9_52_generator_matrix.txt`](codetables_gf5_80_9_52_generator_matrix.txt)) without orbit assumptions:

- **Exact rank over $\mathbb{F}_5$:** $9 / 9$ (Gaussian elimination)
- **Nonzero codewords verified:** $1,953,124 / 1,953,124$ ($100\%$ of $5^9 - 1$)
- **Codewords of weight $< 52$:** $0$
- **Exact minimum Hamming weight:** $d = 52$
- **Low-weight distribution:** $A_{52} = 520$, $A_{53} = 6{,}080$, $A_{54} = 9{,}600$, $A_{55} = 7{,}648$, $A_{56} = 16{,}480$, $A_{57} = 30{,}240$, $A_{58} = 62{,}280$
