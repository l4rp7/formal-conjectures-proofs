# Kourovka Notebook Problem 21.1(b) — Full-Hughes Structural Reduction & Sharpness Witnesses

- **Author:** Shlok Bendkule (GitHub: `l4rp7`, ORCID: `0009-0004-8376-4387`)
- **Target Conjecture:** Kourovka Notebook Problem 21.1(b) (Abdollahi & Soleimani Malekan 2022, *Adv. Group Theory Appl.* 13, 71–81, Question 1.5; [Left to Solve](https://lefttosolve.com/p/kourovka-21-1b-hughes-thompson-density-gap))
- **Status:** **Partial Breakthrough (Structural Reduction + Concrete Witnesses, Pure Lean 4 `v4.33.1` Verified)** — Full Kourovka 21.1(b) remains open and is under active multi-run campaign targeting the full-Hughes core $H_n(L) = L$.

## Summary of Kernel-Verified Results

1. **`Kourovka21_1b.kourovka_21_1b_full_hughes_reduction`** (axioms: `[propext, Classical.choice, Quot.sound]`):
   Assuming a uniform Hughes–Thompson index bound $|M| \le K \cdot |H_n(M)|$ for all finite groups $M$ with $H_n(M) \ne \{1\}$, any finite group $G$ with $\alpha \in \operatorname{Aut}(G)$, $\alpha^n = \mathrm{id}$, $0 < |G \setminus X_{n,\alpha}(G)|$, and $K \cdot |G \setminus X_{n,\alpha}(G)| < |G|$ reduces to a normal subgroup $H \trianglelefteq G$ and $\beta \in \operatorname{Aut}(H)$ with $\beta^n = \mathrm{id}$ such that:
   - $[G : H] \le K$ (i.e., $|G| \le K \cdot |H|$),
   - The external split extension $L = H \rtimes_\beta C_n$ is **full-Hughes**: $H_n(L) = L$,
   - $r_n(H, \beta) < 1$ (strictly positive bad-element count), and
   - $1 - r_n(H, \beta) \le K \cdot (1 - r_n(G, \alpha))$ (cross-multiplied exact integer inequality $|H \setminus X_{n,\beta}(H)| \cdot |G| \le K \cdot |G \setminus X_{n,\alpha}(G)| \cdot |H|$).

2. **`Kourovka21_1b.dihedral8_sharpness_witness`** (axioms: **none**):
   Kernel-verified construction of $D_8$ witnessing $|X_{2,\mathrm{id}}(D_8)| = 6$ ($r_2 = 3/4$), $|H_2(D_8)| = 4$, $[D_8 : H_2(D_8)] = 2$ (attaining the sharp nilpotency-class-2 threshold $1 - 2^{-2}$; note that the general class-$c$ nilpotent $1 - 2^{-c}$ bound is already established by M.S. Malekan, *AGTA* 23, 2026, Thm. 3.3).

3. **`Kourovka21_1b.frobenius72_composite_n4_witness`** (axioms: **none**):
   Kernel-verified construction of the Frobenius group $\mathbb{F}_3^2 \rtimes Q_8$ (order 72) witnessing $H_4(G) = \mathbb{F}_3^2 \ne \{1\}$, $|H_4(G)| = 9$, $[G : H_4(G)] = 8 > 4$, and $|X_{4,\mathrm{id}}(G)| = 64$ ($r_4 = 64/72 = 8/9$), proving $c_4 \ge 8/9$ and demonstrating that the naive Hughes index bound $[G : H_n(G)] \le n$ fails for composite $n = 4$.

## Verification

```bash
elan run leanprover/lean4:v4.33.1 lean kourovka_21_1b_full_hughes_reduction.lean
```

- **Lines:** 1320
- **SHA-256:** `7fa44cb25ec1cc00533fac7bc1b715c90bec92cbd6d37fe939143dd5d020701d`
- **Exit Code:** `0` (`0` errors, `0` warnings, `0` `sorry`/`admit`/custom `axiom`/`native_decide`)
