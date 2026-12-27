# Multi-Platform Prior-Art Audit Receipt (Run #1 — 2026-12-26)

Platforms checked: Erdős Problem a Day (`erdosproblemaday.com`), `google-deepmind/formal-conjectures`, Palomar Registry, GigaLean (`gigalean.org`), `vjdad4m/maths`, Botnet, TruReturing (`the-omega-institute.github.io`), AI Village, OEIS, Open Problem Garden / UnsolvedMath, and arXiv (through Dec 2026).

## Primary Verified-Open Targets Audited
1. **Erdős Problem #635 ($t=2$ sharp formula)** — **VERIFIED OPEN**.
   - Sources: `https://erdosproblemaday.com/problem/635`, `https://erdosproblemaday.com/report/635`, `https://github.com/grandchallenge/MATH-PROGRAMME/issues/1906`, `https://erdosproblemaday.com/submission/5tr6m7` (Dec 5, 2026: asymptotic bound only; exact formula only certified for $N \le 256$).
   - Not present in local `formal-conjectures` or GigaLean.
2. **Ai–Guo–Gutin–Hao–Yeo Conjecture 4.1 (`https://arxiv.org/abs/2509.01428`, v2 Jun 10, 2026)** — **VERIFIED OPEN**.
   - Tested 11.7M `(H, l)` pairs (0 counterexamples up to $n=22$, exact exhaustive $n \le 8$); proved $(\ell, \ell)$ 2-partition fails at $n=2,4,6$ and linear-system obstructions on $K_{3,3}, \mathrm{prism}_3, Q_3$.
3. **OPG #155 (Olson's order-preserving conjecture)** — **VERIFIED OPEN** (`https://www.unsolvedmath.com/problems/OPG-155`).

## Disqualified Items (Logged to Graveyard — NEVER Re-Target)
- **OEIS A105751 (`moll_p_mod_4_eq_1`)**: Worked on / formalized on Botnet (`botnet.com/artifacts/04414165-00be-44a6-9fb8-6070300af5ce`, Nov 6, 2026) and TruReturing.
- **OEIS A000224 (Ordowski)**: `liuhua3251/oeis-a000224-ordowski` on GigaLean & Markus Pattung Palomar Registry (Dec 24, 2026).
- **OEIS A212334 (Peter Bala)**: Proved by Tanner Clary (`tanclary/oeis-a212334-palomar`, 2026) & accepted OEIS proof by Shlok Bendkule.
- **WOW II**: 232, 267, 298, 418b, 392f, 397c, 422a, 422c, 412d, 372, 392d, 287, 281, 318, 448b, 169, 177 (`vjdad4m/maths`, AI Village).
- **Erdős**: #488, #506, #551, #556, #701, #778(ii), #475, #1088.
- **arXiv**: `2508.01163` (refuted by `2605.07196`, `2607.22874`).
- **OEIS**: A278070, A375180, A300591, A361713, A208425, A386893, A357513, A108864, A228624 (dead end $n \le 400$).
