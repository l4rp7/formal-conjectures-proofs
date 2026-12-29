# Disproof of MathOverflow #506166: Principal Ideal Quotient Cardinality in Integral Domains

- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `l4rp7`)
- **Date:** 2026-12-29 (UTC)
- **Target Question:** MathOverflow #506166 — *"On conditions for $|R/(I+J)| \ge |I \cap J / IJ|$"* (asked by Censi LI on Dec 20, 2025; edited Dec 24, 2025; 0 answers as of Dec 29, 2026).
  - URL: https://mathoverflow.net/questions/506166/on-conditions-for-lvert-r-ij-rvert-ge-lvert-i-cap-j-ij-rvert
- **Verbatim Conjecture:** *"For an integral domain $R$ and two nonzero principal ideals $I, J$ of $R$, is it always true that $|R/(I+J)| \ge |I \cap J / IJ|$?"*
- **Verdict:** **FALSE (DISPROVED)** — explicit counterexample $R = \mathbb{F}_2[S]$ with $|R/(I+J)| = 2 < 4 = |(I \cap J)/IJ|$. This also proves that the Noetherian hypothesis silently used in Benjamin Baily's Dec 25, 2025 Math.SE #5115328 answer (via local cohomology $H^0_{\mathfrak{n}}(N)$ and $\mathfrak{n}^r \subseteq \bar{y} S$) is **strictly necessary**.

## Plain-English Mathematical Proof

Define the additive submonoid $S \subseteq \mathbb{Z}^4$ consisting of all quadruples $(a, b, c, d)$ with $c \ge 0, d \ge 0$ such that:
- if $c + d = 0$, then $a \ge 0$ and $b \ge 0$;
- if $c + d = 1$, then $a \ge 0$ or $b \ge 0$;
- if $c + d \ge 2$, then $a, b \in \mathbb{Z}$ are arbitrary.

One checks immediately that $(0,0,0,0) \in S$ and $S + S \subseteq S$. Let $R = \mathbb{F}_2[S]$ be the monoid algebra of $S$ over $\mathbb{F}_2$, and set $x = t^{(1,0,0,0)}$, $y = t^{(0,1,0,0)}$, $I = (x)$, and $J = (y)$.

1. **$R$ is an integral domain:** Under the strict lexicographic total order on $\mathbb{Z}^4$, the product of any two nonzero elements $f, g \in R$ has nonzero coefficient at $m_f + m_g$, where $m_f, m_g$ are the lexicographically largest elements of $\operatorname{supp}(f)$ and $\operatorname{supp}(g)$. Thus $R$ has no zero divisors, and $1 \ne 0$.
2. **$|R / (I + J)| = 2$:** Neither $(-1,0,0,0)$ nor $(0,-1,0,0)$ lies in $S$, so every element of $I + J$ has zero constant term ($1 \notin I + J$). Conversely, every nonzero $e = (a,b,c,d) \in S \setminus \{0\}$ satisfies either $e - (1,0,0,0) \in S$ or $e - (0,1,0,0) \in S$, so every element of $R$ with zero constant term lies in $I + J$. Hence evaluation at $(0,0,0,0)$ induces a bijection $R / (I + J) \cong \mathbb{F}_2$.
3. **$|(I \cap J) / IJ| \ge 4$ (in fact $= 4$):** Let $e_1 = (0,0,1,0) \in S$ and $e_2 = (0,0,0,1) \in S$. Because $(-1,0,1,0), (0,-1,1,0), (-1,0,0,1), (0,-1,0,1)$ all belong to $S$, both $t^{e_1}$ and $t^{e_2}$ lie in $I \cap J$. On the other hand, $I \cdot J = (xy) = (t^{(1,1,0,0)})$, and neither $e_1 - (1,1,0,0) = (-1,-1,1,0)$ nor $e_2 - (1,1,0,0) = (-1,-1,0,1)$ belongs to $S$. Hence every element of $IJ$ has zero coefficients at both $e_1$ and $e_2$. The four elements $0, t^{e_1}, t^{e_2}, t^{e_1} + t^{e_2} \in I \cap J$ therefore represent four pairwise distinct classes modulo $IJ$.
4. **Conclusion:** By the pigeonhole principle ($4 > 2$), there exists neither an injection $(I \cap J)/IJ \hookrightarrow R/(I+J)$ nor a surjection $R/(I+J) \twoheadrightarrow (I \cap J)/IJ$.

## Lean 4 Kernel Verification Receipt

- **Toolchain:** Pure Lean 4 `v4.33.1` (`leanprover/lean4:v4.33.1`, zero external dependencies)
- **Exit code:** `0` (0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms)
- **Verbatim `#print axioms` output:**
```text
'PrincipalIdealQuotientDisproof.mo506166_disproof_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrincipalIdealQuotientDisproof.mo506166_disproof_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Multi-Platform Prior-Art Audit Log (Checked 2026-12-29 UTC)

- **MathOverflow #506166** (https://mathoverflow.net/questions/506166/on-conditions-for-lvert-r-ij-rvert-ge-lvert-i-cap-j-ij-rvert): Browsed live Dec 29, 2026 — **0 answers**, open since Dec 20, 2025.
- **Math.SE #5115026** (https://math.stackexchange.com/questions/5115026/on-relation-between-r-ij-and-i-cap-j-ij): Browsed live Dec 29, 2026 — only disproved *equipotence* via $R = \mathbb{Z}[x], I=(2), J=(x)$ ($2 > 1$).
- **Math.SE #5115328** (https://math.stackexchange.com/questions/5115328/on-conditions-for-lvert-r-ij-rvert-ge-lvert-i-cap-j-ij-rvert): Browsed live Dec 29, 2026 — Benjamin Baily's Dec 25, 2025 answer proves only the *Noetherian* case via local cohomology; no counterexample to the general integral-domain statement exists.
- **Palomar Registry, Zenodo, arXiv, Figshare, Open Problem Garden, `google-deepmind/formal-conjectures` (open & closed PRs), GitHub, Lean Zulip:** Searched Dec 29, 2026 — zero proofs, disproofs, or formalizations of MathOverflow #506166 found.
