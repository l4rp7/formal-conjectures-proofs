# Multi-Platform Prior-Art Audit Log

- **Audit Timestamp (UTC):** 2026-12-28T10:32:00Z
- **Author:** Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: `l4rp7`)
- **Primary Locked Target:** **DeVos's Choosability in $\mathbb{Z}_p$ Conjecture** (*"A nowhere-zero point in a linear mapping"*)
- **Canonical Source URL:** `https://www.openproblemgarden.org/op/a_nowhere_zero_point_in_a_linear_mapping` (Matt DeVos, posted March 8, 2007)
- **Non-OEIS Compliance:** Confirmed non-OEIS (Open Problem Garden additive combinatorics / finite-field linear algebra problem).

## 1. Primary Target Multi-Platform Verification (DeVos's Conjecture)

| Platform / Index | Scope Checked | Result |
|---|---|---|
| Open Problem Garden | Problem page & comments (`a_nowhere_zero_point_in_a_linear_mapping`) | **OPEN** (no proof or disproof recorded 2007–2026) |
| arXiv (`math.CO`, `math.NT`, `math.AC`) | Searches for `"DeVos" "choosable" "Z_p"`, `"nowhere-zero point in a linear mapping"`, `"(k+2, p-k)-choosable"` | **No proof or disproof** (known related work: Alon's Combinatorial Nullstellensatz, Alon–Tarsi Permanent Conjecture, Sun's additive combinatorics bounds; no resolution of DeVos's conjecture) |
| Palomar Registry (`palomar-registry.org`) | Searches for DeVos, choosability in $\mathbb{Z}_p$, invertible matrix choosability | **0 matches** |
| certXiv / aiXiv / HAL / Zenodo / Figshare / Preprints.org | Searches for DeVos choosability / nowhere-zero point linear mapping | **0 matches** |
| MathOverflow & MathStackExchange | Searches for DeVos choosable / `(k+2, p-k)-choosable` | **0 resolutions** |
| `google-deepmind/formal-conjectures` & Lean Zulip | Open/closed PRs, issues, `#maths`, `#AI authored projects` | **0 matches** |
| Local `attempted_graveyard.json` & `staged_proofs/` | Anti-duplication check | **Not previously attempted** |

**Status Verdict:** Verified genuinely open as of 2026-12-28. Unconditional elementary resolution for $n = 1$ and $n = 2$ (all primes $p$, all $0 \le k \le p - 2$) formalized and kernel-verified in Pure Lean 4 `v4.33.1`; general $n \ge 3$ remains open (Permanent-Conjecture-hard obstruction logged).

## 2. Disqualified Candidates Caught by the Zero-Doubt Prior-Art Gate

During Wave 1–2 discovery, the following non-OEIS candidates were **immediately disqualified** and logged to `attempted_graveyard.json` as `ALREADY_SOLVED_OR_AMBIGUOUS` after uncovering recent 2026 resolutions on external registries/forums:

1. **`MO_516913`** (Unique Hamiltonian cycles boundedness):
   - Source: `https://mathoverflow.net/questions/516913/a-boundedness-question-for-unique-hamiltonian-cycles`
   - Disqualification: Solved on cross-posted Math.SE `#5154584` (`https://math.stackexchange.com/questions/5154584/a-boundedness-question-for-unique-hamiltonian-cycles`, Nov 25, 2026; exact $m=6$ Dec 13, 2026).
2. **`MO_519804`** ($\gamma \le \nu - \delta + 2$ in triangle-free graphs):
   - Source: `https://mathoverflow.net/questions/519804/domination-matching-and-minimum-degree-in-triangle-free-graphs-is-%CE%B3-%E2%89%A4-%CE%BD-%E2%88%92-%CE%B4`
   - Disqualification: Proved on Palomar Registry (`https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000331&version=1`, Dec 24, 2026).
3. **`MO_519876`** (Random leaf removal collision probability):
   - Source: `https://mathoverflow.net/questions/519876/does-the-path-minimize-the-collision-probability-of-the-survivor-under-random-le`
   - Disqualification: Disproved on Palomar Registry (`https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000330&version=1`, Dec 24, 2026).
4. **`Sun_1309_1679_Remark_1_4`** (Reduced systems of residues circular differences for odd $n > 2$):
   - Source: `https://arxiv.org/pdf/1309.1679`
   - Disqualification: Proved on certXiv (`https://certxiv.org/abs/certxiv:2612.00061/a-daisy-chain-for-every-odd-modulus`, Dec 12, 2026).
5. **`Kourovka_16_14`**:
   - Disqualification: Solved Dec 22, 2026 (`https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/16.14.pdf`).
6. **`WOWII_389a`**:
   - Disqualification: Resolved on Palomar Registry (`https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000020&version=1`, Dec 15, 2026).
