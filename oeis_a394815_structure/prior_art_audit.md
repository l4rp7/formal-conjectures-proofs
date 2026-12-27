# Prior-Art Audit — OEIS A394815 (and Adjacent A394757)

- **Audit Date**: 2026-12-27
- **Target**: OEIS `A394815` — *"Numbers k in A014574 (averages of twin prime pairs) such that gcd(k, sigma(k)) = 2."* (Author: Aied Sulaiman, May 1, 2026; last modified Dec 17, 2026; https://oeis.org/A394815)
- **Open Conjecture**: *"Conjecture: every term is divisible by 36."*

## Platform Checks
1. **OEIS `A394815`** (`https://oeis.org/A394815/internal`): Conjecture *"every term is divisible by 36"* remains explicitly open as of Dec 27, 2026.
2. **GitHub (`site:github.com "A394815"`)**: **0 hits**.
3. **TruReturing (`site:trureturing.org "A394815"`)**: **0 hits**.
4. **Thesis / Open Board (`site:thsis.org "A394815"`)**: **0 hits**.
5. **arXiv (`site:arxiv.org "A394815"`)**: **0 hits**.

## Honest Prior-Art Boundary on Adjacent Sequence `A394757`
- **OEIS `A394757`** (*"all terms are divisible by 18"* and *"gcd(k, sigma(k)) is in {2, 3}"*): **ALREADY PROVED** by TruReturing in September 2026 (`https://github.com/the-omega-institute/trureturing/issues/6375`, PR `#6400`, `https://www.trureturing.org/research/oeis-a394757-twin-prime-sigma-gcd/`, `https://www.trureturing.org/research/oeis-a394757-sigma-gcd-two-or-three/`).
- Accordingly, **no novelty is claimed** for `A394757`. Our novel contribution is strictly:
  1. Unconditional proof of the open **OEIS `A394815`** divisibility conjecture ($36 \mid k$), including the stronger $2$-adic and $3$-adic parity theorems ($v_2(k), v_3(k) \ge 2$ both even), and
  2. Complete canonical structural classification of `A394815` ($k = p \cdot s^2$ with $6 \mid s$ and a unique odd-exponent prime $p \equiv 1 \pmod{12}$ occurring to exponent $e \equiv 1 \pmod 4$).
