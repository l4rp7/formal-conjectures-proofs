# Ouyang's All-Prime One-Sided Restricted Sumset Conjecture (Conjecture 1.13)
## Pure Lean 4 (v4.33.1) Partial Breakthrough, Pollard/Cauchy-Davenport Formalization & 2-Element Obstruction

- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)
- **Target Conjecture:** Minghui Ouyang, *On restricted sumsets with bounded degree relations*, *Mathematika* **71** (2025), no. 4, `e70045` (`doi:10.1112/mtk.70045`, `arXiv:2503.09121`), Conjecture 1.13 (all-prime version; tracked **OPEN** at [Left to Solve](https://lefttosolve.com/p/ouyang-one-sided-restricted-sumsets-all-primes)).
- **Status:** **PARTIAL BREAKTHROUGH + STRUCTURAL OBSTRUCTION** (full all-prime conjecture for general $|B| \ge 4$ remains **OPEN**; persistent Campaign Dossier saved for Run 2).

### Conjecture Statement
For every prime $p$, all nonempty $A, B \subseteq \mathbb{F}_p$ with $|B| \le |A|$ and $|A| + 2|B| \le p$, and every function $f: B \to A$:
$$|A +_f B| := |\{a + b : a \in A,\, b \in B,\, a \neq f(b)\}| \ge |A| + |B| - 3.$$

### Kernel-Verified Theorems (`ouyang_restricted_sumsets_all_primes.lean`)
1. **`pollard_theorem_subcritical`, `ouyang_pollard_all_primes`, `ouyang_card_B_le_three`**:
   - Complete zero-Mathlib Pure Lean 4 proof of **Pollard's Theorem (1974)** in $\mathbb{F}_p$ ($\sum_{s \in \mathbb{F}_p} \min(r_{A,B}(s), t) \ge t(|A|+|B|-t)$ for $|A|+|B| \le p$, $1 \le t \le \min(|A|,|B|)$) via Euclid's lemma, prime cyclic transitivity, and Dyson's $(A_1, B_1) + (A_2, B_2)$ representation split.
   - Yields the unconditional all-prime bound $t(|A|+|B|-t) \le t|A +_f B| + |B|$ for all $1 \le t \le |B|$ (giving $|A +_f B| \ge |A| + |B| - \Theta(\sqrt{|B|})$ for *every* prime $p$), and resolves Conjecture 1.13 unconditionally for **all primes $p$ and all $|B| \le 3$**.
2. **`cauchy_davenport`, `ouyang_small_image_le_two`**:
   - Complete zero-Mathlib **Cauchy-Davenport Theorem** in $\mathbb{F}_p$, yielding an unconditional all-prime resolution of Conjecture 1.13 for **arbitrary $|B|$** whenever $|\operatorname{im}(f)| \le 2$.
3. **`ouyang_two_element_rigidity`, `ouyang_high_diffset_all_primes`, `ouyang_sidon_all_primes`**:
   - Exact all-prime dichotomy: either $|A +_f B| \ge |A| + |B| - 3$, or $(|B - B| - 1)(|A| + 2 - |B|) \le |A|(|A| - 1)$.
   - Resolves Conjecture 1.13 unconditionally for all primes $p$ and all **Sidon sets** $B$ satisfying $|B|(|B|-1)(|A|+2-|B|) > |A|(|A|-1)$.
4. **`two_element_obstruction_family`**:
   - Exact infinite punctured-AP family: for every $b \ge 5$ and every prime $p \ge 4b - 4$, $A = [0, 2b-5] \setminus \{b-3\}$ and $B = [0, b-1]$ satisfy $|B| \le |A|$ and $|A| + 2|B| \le p$, yet $\max_{b_1, b_2 \in B} |A + \{b_1, b_2\}| \le |A| + |B| - 2$, proving that the 2-element subset strategy fails for all $|B| \ge 5$.

### Verification Summary
- **Toolchain:** Pure Lean 4 `v4.33.1` (zero external dependencies, zero Mathlib)
- **File:** `ouyang_restricted_sumsets_all_primes.lean` (1763 lines, SHA-256 `91a83f570c0c967b3835cf22f2807082edb6be5f4460ec0ef9c44283d1b00744`)
- **Kernel Check:** Exit code `0`, `0` errors, `0` warnings, `0` `sorry`/`admit`/custom `axiom`/`native_decide`
- **Axioms (`#print axioms`):** `[propext, Classical.choice, Quot.sound]` only across all 8 main theorems.
