# Zero-Doubt Multi-Platform Prior-Art Audit Log

- **Audit Date (UTC):** 2026-12-28
- **Target Conjecture:** MathOverflow #513835 — Fabius Wiesner's Conjecture on Finite Commutative Medial (Entropic) Magmas (posted 2026-08-02)
- **Primary URL:** https://mathoverflow.net/questions/513835/conjecture-on-finite-medial-entropic-magmas
- **Verdict:** **PASSED (OPEN / UNSOLVED)** across all audited platforms prior to disproof.

## Platform-by-Platform Audit

| Platform / Registry | Query / URL Checked | Result |
|---|---|---|
| MathOverflow | https://mathoverflow.net/questions/513835/conjecture-on-finite-medial-entropic-magmas | 0 answers, open as of 2026-12-28 (proposer verified $n \le 6$ via `ortools.sat.python`) |
| Palomar Registry | `site:palomar-registry.org "513835" OR "medial" OR "entropic" OR "Wiesner"` | 0 hits |
| Left to Solve | `site:lefttosolve.com "513835" OR "medial" OR "entropic"` | 0 hits (distinct sibling `MO #513823` on self-distributive magmas was refuted Dec 4, 2026 at https://lefttosolve.com/p/mo-513823) |
| arXiv (2025–2026) | `site:arxiv.org "medial" "magma" "union-closed" 2025 OR 2026` | 0 hits |
| Zenodo / aiXiv | `site:zenodo.org OR site:aixiv.org "medial" "magma" 2026` | 0 hits |
| GitHub | `site:github.com "513835" lean OR mathoverflow` | 0 hits |

## Disqualified Candidate Caught by Prior-Art Gate

- **MathOverflow #519804** (domination/matching in triangle-free graphs): Had 0 answers on MathOverflow, but was caught on Palomar Registry as already solved on 2026-12-24 (`PALOMAR-2026-12-24-000331`, Lean 4.35.0 by Ranbaixin, https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000331&version=1). Immediately disqualified and logged to `attempted_graveyard.json`.
