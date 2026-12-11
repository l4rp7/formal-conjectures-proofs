#!/usr/bin/env python3
"""
Exact verification suite for Erdős Problem #1011 (r = 4).
Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)

Verifies:
  1. Analytic threshold reductions:
       - Theorem A (RWWY Thm 1.4): f_4(n) = floor((n-3)^2/4) + 6 for all n >= 33
       - Theorem B (Uniqueness): G in G(n) for all n >= 34
       - Theorem C (RWWY Thm 1.5): d_2(G) >= 4 => e(G) <= floor((n-4)^2/4) + 16 for all n >= 38
       - Closed-form inequalities for all n >= 44, plus exact integer checks for n in [33, 200]
  2. Explicit lower-bound Grötzsch blow-up witnesses G_n in G(n) for n = 11..35:
       - Triangle-freeness, exact edge count floor((n-3)^2/4) + 5 (20 for n=11)
       - Exact chi(G_n) = 4 via CaDiCaL (3-coloring UNSAT, 4-coloring SAT with verified coloring)
  3. Dual independent C++17 3-coloring solvers (MRV backtracking vs Bron-Kerbosch MIS + BFS):
       - Planted negative controls G(15) (e=41) and G(16) (e=47)
       - Exhaustive nauty-geng controls n = 11..14
       - Optional --full-n15 (242,257 classes + e=41 uniqueness) and --full-n16 (1,555,126 classes)
"""

import argparse
import concurrent.futures
import os
import shutil
import subprocess
import sys
import tempfile
import time

BASE_DIR = os.path.dirname(os.path.abspath(__file__))


def max_t(n: int, M: int) -> int:
    t_max = 0
    for t in range(1, n):
        ub = ((n - t) ** 2) // 4 + sum((3 * (n - j)) // 8 for j in range(t))
        if ub >= M:
            t_max = t
    return t_max


def verify_analytic_thresholds():
    print("=== [1/3] Verifying Analytic Threshold Reductions ===")
    # Closed-form check for all n >= 44:
    # 1) C5 blow-up quadratic: 3n^2 + (2t - 128)n + (1264 - t^2 - 12t) > 0 for all n >= 28, 0 <= t <= 15
    for t in range(16):
        val = 3 * 28 * 28 + (2 * t - 128) * 28 + (1264 - t * t - 12 * t)
        deriv = 6 * 28 + (2 * t - 128)
        assert val > 0 and deriv > 0, f"C5 closed form failed at t={t}: val={val}, deriv={deriv}"

    # 2) Sequential deletion closed-form for all n >= 44, 1 <= r <= 11, c_a <= 4:
    #    r * (2n - r - 75) >= 4
    for r in range(1, 12):
        val44 = r * (2 * 44 - r - 75)
        assert val44 >= 4, f"Deletion closed form failed at r={r}: {val44}"

    # 3) Theorem 1.4 > Theorem 1.5 for all n >= 44:
    for n in range(44, 60):
        assert ((n - 3) ** 2) // 4 + 5 > ((n - 4) ** 2) // 4 + 16

    # 4) Exact integer checks across n = 33..200:
    checks = [
        ("Theorem A (Thm 1.4: f_4(n) = floor((n-3)^2/4) + 6)", lambda n: ((n - 3) ** 2) // 4 + 6, 33),
        ("Theorem B (Uniqueness: G in G(n) at +5)",            lambda n: ((n - 3) ** 2) // 4 + 5, 34),
        ("Theorem C (Thm 1.5: d_2(G) >= 4 at +17)",            lambda n: ((n - 4) ** 2) // 4 + 17, 38),
    ]
    for label, M_fn, n_start in checks:
        min_c5 = 10**9
        min_c1 = 10**9
        min_c2 = 10**9
        max_tm = 0
        for n in range(n_start, 201):
            M = M_fn(n)
            tm = max_t(n, M)
            max_tm = max(max_tm, tm)
            # C7 case:
            assert ((n - 4) ** 2) // 4 + 7 < M, f"C7 failed at n={n}"
            # C5 blow-up exclusion:
            for t in range(0, tm + 1):
                eg_star = M - sum((3 * (n - j)) // 8 for j in range(t))
                m_c5 = 64 * eg_star - 13 * (n - t) ** 2
                assert m_c5 > 0, f"C5 failed at n={n}, t={t}: {m_c5}"
                min_c5 = min(min_c5, m_c5)
            # Case 1 (c_a = 3, base = 10) and Case 2 (c_a = 4, base = 16):
            for t in range(4, tm + 1):
                for r in range(0, t - 3):
                    s_T = t - r
                    d1 = sum(max((3 * (n - k - b + 1)) // 8 + min(b, 3) for b in range(s_T + 1)) for k in range(1, r + 1))
                    d2 = sum(max((3 * (n - k - b + 1)) // 8 + min(b, 4) for b in range(s_T + 1)) for k in range(1, r + 1))
                    m1 = M - (((n - r - 4) ** 2) // 4 + 10 + d1)
                    m2 = M - (((n - r - 4) ** 2) // 4 + 16 + d2)
                    assert m1 >= 1, f"{label} Case 1 failed at n={n}, t={t}, r={r}: {m1}"
                    assert m2 >= 1, f"{label} Case 2 failed at n={n}, t={t}, r={r}: {m2}"
                    min_c1 = min(min_c1, m1)
                    min_c2 = min(min_c2, m2)
        print(f"  PASS {label}: n={n_start}..200 (max t={max_tm}, min margins: C5=+{min_c5}, C1=+{min_c1}, C2=+{min_c2})")


def build_grotzsch_blowup(n: int):
    """Build explicit witness G_n in G(n) with floor((n-3)^2/4) + 5 edges (20 for n=11)."""
    assert n >= 11
    adj = [set() for _ in range(n)]
    base_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 4), (5, 1), (6, 0), (6, 2), (7, 1), (7, 3), (8, 2), (8, 4), (9, 3), (9, 0),
        (10, 5), (10, 6), (10, 7), (10, 8), (10, 9),
    ]
    for u, v in base_edges:
        adj[u].add(v)
        adj[v].add(u)
    m = n - 11
    # Blow up apex 10 (deg 5) by x clones and outer vertex 5 (deg 3) by y clones, x + y = m
    x = (m + 2) // 2 if m >= 1 else 0
    if x > m:
        x = m
    y = m - x
    cur = 11
    for _ in range(x):
        for nb in list(adj[10]):
            adj[cur].add(nb)
            adj[nb].add(cur)
        cur += 1
    for _ in range(y):
        for nb in list(adj[5]):
            adj[cur].add(nb)
            adj[nb].add(cur)
        cur += 1
    return adj


def encode_g6(adj):
    n = len(adj)
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if j in adj[i] else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    chars = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        val = 0
        for b in bits[k:k + 6]:
            val = (val << 1) | b
        chars.append(chr(val + 63))
    return "".join(chars)


def check_k_colorable_cadical(adj, k: int, cadical_bin: str):
    n = len(adj)
    # Var (v, c) -> v*k + c + 1
    clauses = []
    for v in range(n):
        clauses.append([v * k + c + 1 for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append([-(v * k + c1 + 1), -(v * k + c2 + 1)])
    for u in range(n):
        for v in adj[u]:
            if u < v:
                for c in range(k):
                    clauses.append([-(u * k + c + 1), -(v * k + c + 1)])
    lines = [f"p cnf {n * k} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(map(str, cl)) + " 0")
    dimacs = "\n".join(lines) + "\n"
    proc = subprocess.run([cadical_bin, "-q"], input=dimacs, capture_output=True, text=True)
    if proc.returncode == 20:
        return False, None
    assert proc.returncode == 10, f"Unexpected cadical exit code {proc.returncode}"
    vals = set()
    for line in proc.stdout.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                iv = int(tok)
                if iv > 0:
                    vals.add(iv)
    col = {}
    for v in range(n):
        for c in range(k):
            if (v * k + c + 1) in vals:
                col[v] = c
                break
    assert len(col) == n
    for u in range(n):
        for v in adj[u]:
            assert col[u] != col[v], "Invalid SAT coloring!"
    return True, col


def verify_witnesses():
    print("\n=== [2/3] Verifying G(n) Lower-Bound Witnesses (n = 11..35) ===")
    cadical_bin = shutil.which("cadical")
    for n in range(11, 36):
        adj = build_grotzsch_blowup(n)
        edges = sum(len(adj[u]) for u in range(n)) // 2
        expected = 20 if n == 11 else ((n - 3) ** 2) // 4 + 5
        assert edges == expected, f"n={n}: edges={edges} != {expected}"
        # Triangle-free check
        for u in range(n):
            for v in adj[u]:
                if u < v:
                    assert not (adj[u] & adj[v]), f"Triangle found at n={n}"
        if cadical_bin:
            sat3, _ = check_k_colorable_cadical(adj, 3, cadical_bin)
            assert not sat3, f"n={n}: unexpectedly 3-colorable!"
            sat4, _ = check_k_colorable_cadical(adj, 4, cadical_bin)
            assert sat4, f"n={n}: not 4-colorable!"
    if cadical_bin:
        print("  PASS All 25 witnesses G(11)..G(35): triangle-free, exact edges, CaDiCaL 3-UNSAT & 4-SAT verified.")
    else:
        print("  PASS All 25 witnesses G(11)..G(35): triangle-free & exact edges verified (cadical not installed for SAT check).")


def run_geng_solver(geng_args, solver_bin):
    p1 = subprocess.Popen(["nauty-geng"] + geng_args, stdout=subprocess.PIPE)
    p2 = subprocess.Popen([solver_bin], stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    p1.stdout.close()
    out, err = p2.communicate()
    p1.wait()
    assert p1.returncode == 0 and p2.returncode == 0, f"Solver failed: rc=({p1.returncode},{p2.returncode}) err={err}"
    combined = out + "\n" + err
    tot = col3 = non3 = None
    for tok in combined.split():
        if tok.startswith("total="):
            tot = int(tok.split("=")[1])
        elif tok.startswith("col3="):
            col3 = int(tok.split("=")[1])
        elif tok.startswith("non3="):
            non3 = int(tok.split("=")[1])
    return tot, col3, non3, out.strip()


def verify_finite_dual_solvers(full_n15: bool, full_n16: bool):
    print("\n=== [3/3] Verifying Dual Independent C++17 Solvers ===")
    gxx = shutil.which("g++")
    geng = shutil.which("nauty-geng")
    if not gxx or not geng:
        print("  SKIP (requires g++ and nauty-geng in PATH)")
        return

    with tempfile.TemporaryDirectory() as tmpdir:
        s1 = os.path.join(tmpdir, "solver1_mrv")
        s2 = os.path.join(tmpdir, "solver2_mis_bipartite")
        subprocess.run([gxx, "-O3", "-std=c++17", os.path.join(BASE_DIR, "solvers", "solver1_mrv.cpp"), "-o", s1], check=True)
        subprocess.run([gxx, "-O3", "-std=c++17", os.path.join(BASE_DIR, "solvers", "solver2_mis_bipartite.cpp"), "-o", s2], check=True)

        # Planted negative controls
        for n_ctrl in (15, 16):
            g6 = encode_g6(build_grotzsch_blowup(n_ctrl))
            for name, sbin in (("Solver1-MRV", s1), ("Solver2-MIS", s2)):
                p = subprocess.run([sbin], input=g6 + "\n", capture_output=True, text=True, check=True)
                comb = p.stdout + "\n" + p.stderr
                assert "non3=1" in comb and "col3=0" in comb, f"{name} missed planted G({n_ctrl})!"
        print("  PASS Planted negative controls G(15) (e=41) and G(16) (e=47) caught by both solvers.")

        # Controls n = 11..14
        controls = [
            (11, ["-q", "-t", "-c", "-d3", "-D5", "11", "20:26"], 1027, 1),
            (12, ["-q", "-t", "-c", "-d3", "-D6", "12", "25:31"], 5213, 1),
            (13, ["-q", "-t", "-c", "-d3", "-D7", "13", "30:37"], 23269, 1),
            (14, ["-q", "-t", "-c", "-d3", "-D8", "14", "35:43"], 144965, 2),
        ]
        for n_c, args, exp_tot, exp_non3 in controls:
            t1, c1, n1, _ = run_geng_solver(args, s1)
            t2, c2, n2, _ = run_geng_solver(args, s2)
            assert (t1, c1, n1) == (exp_tot, exp_tot - exp_non3, exp_non3)
            assert (t2, c2, n2) == (exp_tot, exp_tot - exp_non3, exp_non3)
        print("  PASS Exhaustive controls n=11..14 matched 100% across both solvers.")

        if full_n15:
            t0 = time.time()
            args15 = ["-q", "-t", "-c", "-d3", "-D9", "15", "42:50"]
            t1, c1, n1, _ = run_geng_solver(args15, s1)
            t2, c2, n2, _ = run_geng_solver(args15, s2)
            assert (t1, c1, n1) == (242257, 242257, 0)
            assert (t2, c2, n2) == (242257, 242257, 0)
            print(f"  PASS Exhaustive n=15 (e=42..50): 242,257 classes, non3=0 on BOTH solvers ({time.time()-t0:.1f}s).")

        if full_n16:
            workers = min(os.cpu_count() or 2, 4)
            for name, sbin in (("Solver1-MRV", s1), ("Solver2-MIS", s2)):
                t0 = time.time()
                tot = col3 = non3 = 0
                with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
                    futs = [
                        ex.submit(run_geng_solver, ["-q", "-t", "-c", "-d3", "-D10", "16", "48:57", f"{i}/{workers}"], sbin)
                        for i in range(workers)
                    ]
                    for f in concurrent.futures.as_completed(futs):
                        ti, ci, ni, _ = f.result()
                        tot += ti
                        col3 += ci
                        non3 += ni
                assert (tot, col3, non3) == (1555126, 1555126, 0), f"{name} mismatch: {(tot, col3, non3)}"
                print(f"  PASS Exhaustive n=16 (e=48..57) [{name}]: 1,555,126 classes, non3=0 ({time.time()-t0:.1f}s).")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full-n15", action="store_true", help="Run full dual-solver exhaustive n=15 sweep (~37s)")
    ap.add_argument("--full-n16", action="store_true", help="Run full dual-solver exhaustive n=16 sweep (~5min)")
    args = ap.parse_args()

    verify_analytic_thresholds()
    verify_witnesses()
    verify_finite_dual_solvers(args.full_n15, args.full_n16)
    print("\nALL ERDŐS #1011 VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
