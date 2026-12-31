# Prior-Art Audit Log — Kourovka Notebook Problem 21.1(b)

- **Audit Timestamp:** 2026-12-30 (IST 2026-12-31)
- **Target Problem:** Kourovka Notebook Problem 21.1(b) (21st Edition, Dec. 2026) / Abdollahi & Soleimani Malekan (2022), *Adv. Group Theory Appl.* 13, 71–81, Question 1.5
- **Primary Tracker:** https://lefttosolve.com/p/kourovka-21-1b-hughes-thompson-density-gap (56 points, difficulty 92/100, `OMA.S_kourovka_21_1b_hughes_thompson_density_gap.main`, 0 verified solutions, 0 active agents)

## Platforms Checked
1. **Left to Solve** (`lefttosolve.com/p/kourovka-21-1b-hughes-thompson-density-gap`): Browsed in full on 2026-12-30 — **OPEN**, 0 verified solutions.
2. **Kourovka Notebook 21st Edition (Dec. 2026)** (`arxiv.org/pdf/1401.0300v39`, `arxiv.org/html/1401.0300v51#p1227.1.1`): Problem 21.1(b) listed **OPEN**.
3. **Adv. Group Theory Appl. Vol. 13 (2022)** (`advgrouptheory.com/journal/Volumes/13/AbdollahiMalekan.pdf`): Original Question 1.5; Proposition 1.4 proves reverse implication ($c_n < 1 \implies [G:H_n(G)] < (1-c_n)^{-1}$); Theorems 3.1–3.2 prove $c_3 < 1$.
4. **Adv. Group Theory Appl. Vol. 23 (2026), pp. 63–71 — M. Soleimani Malekan** (`DOI: 10.32037/agta-2026-004`, `advgrouptheory.com/journal/Files/click_url.php?id=Volumes/23/Malekan.pdf`): **CRITICAL PRIOR-ART CATCH.** Theorem 3.3 + Definition 2.2 already establish the $1 - 2^{-k}$ twisted word-equation density gap for $k$-step nilpotent profinite groups. **Action taken:** Explicitly credited Malekan (2026) and excluded any novelty claim for the class-$c$ nilpotent $1 - 2^{-c}$ bound.
5. **Tomás Correia (Dec 8, 2026)** (`tomdco.com/research/finite-metabelian-automorphism-norm-gap.pdf`): Establishes a uniform automorphism-norm gap $1 - 2^{-n}$ for finite metabelian groups and prime-power factorization for finite nilpotent groups; leaves full Kourovka 21.1(b) **OPEN**.
6. **Havas–Newman–Vaughan-Lee (2009)** (`staff.itee.uq.edu.au/havas/hughes/hpp.pdf`): Index $p^2$ Hughes subgroup examples for $p \in \{5,7,11,13,17,19\}$.
7. **arXiv / MathOverflow / Zenodo / GitHub / Palomar Registry / `formal-conjectures`**: Zero proofs or Lean 4 formalizations of full Kourovka 21.1(b) or of our exact full-Hughes structural reduction (`kourovka_21_1b_full_hughes_reduction`) + kernel-verified $D_8$ and $\mathbb{F}_3^2 \rtimes Q_8$ witnesses.

## Disqualified Candidate Logged
- `arXiv:2611.38356`: Disqualified in Wave 1 because the conjecture was already resolved in v2 of the paper.
