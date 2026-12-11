# Optimal Low-Average-Swap Sorting Networks (`N = 13..61`)

**Author:** Shlok Bendkule (`l4rp7`)  
**Target Table:** Bert Dobbelaere's [Sorting Networks Optimized for Average Swap Count](https://bertdobbelaere.github.io/sorting_networks_avgswaps.html) (`bertdobbelaere/SorterHunter`)  
**PR #24 Non-Overlap:** All 13 entries (`N = 13, 15, 20, 23, 24, 25, 26, 30, 32, 41, 53, 54, 61`) are completely disjoint from open PR #24 (`bertdobbelaere/SorterHunter#24`).

## Verified Results (10 Strict `AVGSWAPS` World Records + 3 Stale `(L, D)` Upgrades)

Every network below matches the current minimum `(L, D)` in [`sorting_networks_extended.html`](https://bertdobbelaere.github.io/sorting_networks_extended.html), is mathematically proven to sort all $2^N$ binary inputs via exact reachable binary image verification (0-1 principle), and has its `AVGSWAPS` certified exactly to 8 decimal places via the 3-valued refinement of the 0-1 principle (plus independent 2,000,000-sample Monte Carlo cross-checks, and dual exact OR-Tools CP-SAT + Z3 `MAXSWAPS` certification for `N = 13, 15`).

| $N$ | Prev $(L, D)$ | New $(L, D)$ | Previous `AVGSWAPS` | **New Exact `AVGSWAPS`** | $\Delta$ Swaps | Exact `MAXSWAPS` | Type |
|---:|:---:|:---:|---:|---:|---:|---:|:---|
| **13** | `(45, 10)` | `(45, 10)` | `16.71322011` | **`16.60488400`** | `-0.10833611` | 35 | Strict `AVGSWAPS` improvement |
| **15** | `(56, 10)` | `(56, 10)` | `21.07646798` | **`20.97212787`** | `-0.10434011` | 45 | Strict `AVGSWAPS` improvement |
| **20** | `(91, 12)` | `(91, 12)` | `32.64288343` | **`32.51467975`** | `-0.12820368` | — | Strict `AVGSWAPS` improvement |
| **23** | `(114, 14)` | `(114, 14)` | `40.93896933` | **`40.90232253`** | `-0.03664680` | — | Strict `AVGSWAPS` improvement |
| **24** | `(120, 13)` | `(120, 13)` | `43.05845856` | **`42.81396148`** | `-0.24449708` | — | Strict `AVGSWAPS` improvement |
| **25** | `(130, 15)` | `(130, 15)` | `46.81191008` | **`46.20525699`** | `-0.60665309` | — | Strict `AVGSWAPS` improvement |
| **26** | `(138, 15)` | `(138, 15)` | `48.39758018` | **`48.21055422`** | `-0.18702596` | — | Strict `AVGSWAPS` improvement |
| **30** | `(172, 14)` | `(172, 14)` | `61.42619539` | **`61.30627087`** | `-0.11992452` | — | Strict `AVGSWAPS` improvement |
| **32** | `(185, 14)` | `(185, 14)` | `67.44016799` | **`67.40450138`** | `-0.03566661` | — | Strict `AVGSWAPS` improvement |
| **41** | `(282, 19)` | `(281, 18)` | `95.88952840` | **`96.08993354`** | `+0.20040514` | — | Stale `(L,D)` upgrade + exact `AVGSWAPS` |
| **53** | `(411, 22)` | `(410, 22)` | `137.53314779` | **`137.63952623`** | `+0.10637844` | — | Stale `(L,D)` upgrade + exact `AVGSWAPS` |
| **54** | `(421, 20)` | `(421, 20)` | `144.58329145` | **`144.58306999`** | `-0.00022146` | — | Strict `AVGSWAPS` improvement |
| **61** | `(497, 22)` | `(496, 22)` | `168.65349632` | **`170.87423358`** | `+2.22073726` | — | Stale `(L,D)` upgrade + exact `AVGSWAPS` |

## Methodology

1. **Exact 3-Valued Beta-Integral Cluster-Merging Evaluator (`exact_full_verifier.cpp`)**:  
   Evaluates exact per-comparator swap probabilities in topological greedy cluster-merge order using
   $$\sum_{j=0}^{N-c} \frac{\binom{N-c}{j}}{N\binom{N-1}{z+j}} = \frac{1}{c\binom{c-1}{z}},$$
   and simultaneously verifies that the exact reachable binary output set over all $2^N$ inputs has cardinality $N+1$ and contains only sorted bitstrings.
2. **Valid-Space Suffix Topology Tunneling + Knuth Standardization**:  
   Explores distinct valid `(L, D)` sorting-network topologies via $L+1 \dots L+4$ valid-space walks on the exact prefix binary image, paired with exact $O(L)$ input-order optimization via Knuth left-to-right standardization.

## Reproducible Verification

```bash
g++ -O3 -std=c++20 exact_full_verifier.cpp -o exact_full_verifier
python3 -c '
import glob, json, subprocess
for fp in sorted(glob.glob("networks/Sorters_Low_Avg_Swaps/*.json")):
    d = json.load(open(fp))
    inp = f"{d["N"]} {d["L"]}\n" + " ".join(f"{a} {b}" for a, b in d["pairs"]) + "\n"
    print(fp, subprocess.check_output(["./exact_full_verifier"], input=inp, text=True).strip())
'
```
