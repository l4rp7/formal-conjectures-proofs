#!/usr/bin/env python3
"""
Dual Independent Verifier (OR-Tools SCIP MILP + CaDiCaL CDCL SAT) for Erdős Problem #796 (OEIS A401834)
Author: Shlok Bendkule (ORCID 0009-0004-8376-4387)
"""

import argparse
import json
import math
import subprocess
import tempfile
import time
from collections import defaultdict
from itertools import combinations
from ortools.linear_solver import pywraplp


def verify_witness_bruteforce(n: int, S: list[int]) -> tuple[bool, dict]:
    if len(S) != len(set(S)):
        return False, {"error": "duplicate elements"}
    if any(x < 1 or x > n for x in S):
        return False, {"error": "out of range"}
    S_sorted = sorted(S)
    prod_map = defaultdict(list)
    for i in range(len(S_sorted)):
        x = S_sorted[i]
        for j in range(i + 1, len(S_sorted)):
            y = S_sorted[j]
            prod_map[x * y].append((x, y))
    bad = {m: pairs for m, pairs in prod_map.items() if len(pairs) >= 3}
    if bad:
        return False, {"error": "3+ representations", "violations": {str(k): v for k, v in list(bad.items())[:5]}}
    return True, {"size": len(S_sorted), "max_reps": max((len(v) for v in prod_map.values()), default=0)}


def get_product_groups(n: int):
    pmap = defaultdict(list)
    for x in range(1, n + 1):
        for y in range(x + 1, n + 1):
            pmap[x * y].append((x, y))
    return {m: pairs for m, pairs in pmap.items() if len(pairs) >= 3}


def solve_scip(n: int, force_n: bool = False, time_limit: float = 90.0):
    t0 = time.time()
    groups = get_product_groups(n)
    solver = pywraplp.Solver.CreateSolver("SCIP")
    solver.SetTimeLimit(int(time_limit * 1000))
    solver.SetNumThreads(1)

    x = {i: solver.BoolVar(f"x_{i}") for i in range(1, n + 1)}
    if force_n:
        solver.Add(x[n] == 1)

    y = {}
    for m, pairs in groups.items():
        pvars = []
        for a, b in pairs:
            if (a, b) not in y:
                yv = solver.NumVar(0.0, 1.0, f"y_{a}_{b}")
                solver.Add(yv >= x[a] + x[b] - 1)
                y[(a, b)] = yv
            pvars.append(y[(a, b)])
        solver.Add(sum(pvars) <= 2)

    solver.Maximize(sum(x[i] for i in range(1, n + 1)))
    st = solver.Solve()
    dt = time.time() - t0
    if st != pywraplp.Solver.OPTIMAL:
        raise RuntimeError(f"SCIP failed on n={n} with status {st} in {dt:.2f}s")
    S = [i for i in range(1, n + 1) if x[i].solution_value() > 0.5]
    ok, info = verify_witness_bruteforce(n, S)
    assert ok, f"SCIP produced invalid witness for n={n}: {info}"
    return len(S), S, round(dt, 3)


def solve_cadical_at_least(n: int, k: int, force_n: bool = False, forced_elements=None):
    t0 = time.time()
    groups = get_product_groups(n)
    next_var = n + 1
    clauses = []

    if force_n:
        clauses.append([n])
    if forced_elements:
        for e in forced_elements:
            clauses.append([e])

    pvar = {}
    for m, pairs in groups.items():
        pvs = []
        for a, b in pairs:
            if (a, b) not in pvar:
                pv = next_var
                next_var += 1
                pvar[(a, b)] = pv
                clauses.append([-a, -b, pv])
            pvs.append(pvar[(a, b)])
        if len(pvs) <= 5:
            for p1, p2, p3 in combinations(pvs, 3):
                clauses.append([-p1, -p2, -p3])
        else:
            m_len = len(pvs)
            s = [[0] * 3 for _ in range(m_len)]
            for i in range(m_len - 1):
                for j in range(1, 3):
                    s[i][j] = next_var
                    next_var += 1
            clauses.append([-pvs[0], s[0][1]])
            clauses.append([-s[0][2]])
            for i in range(1, m_len - 1):
                clauses.append([-pvs[i], s[i][1]])
                clauses.append([-s[i - 1][1], s[i][1]])
                clauses.append([-pvs[i], -s[i - 1][1], s[i][2]])
                clauses.append([-s[i - 1][2], s[i][2]])
                clauses.append([-pvs[i], -s[i - 1][2]])
            clauses.append([-pvs[m_len - 1], -s[m_len - 2][2]])

    R = n - k
    if R < 0:
        return False, None, 0.0
    elif R == 0:
        for i in range(1, n + 1):
            clauses.append([i])
    else:
        lits = [-(i + 1) for i in range(n)]
        s = [[0] * (R + 1) for _ in range(n - 1)]
        for i in range(n - 1):
            for j in range(1, R + 1):
                s[i][j] = next_var
                next_var += 1
        clauses.append([-lits[0], s[0][1]])
        for j in range(2, R + 1):
            clauses.append([-s[0][j]])
        for i in range(1, n - 1):
            clauses.append([-lits[i], s[i][1]])
            clauses.append([-s[i - 1][1], s[i][1]])
            for j in range(2, R + 1):
                clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
                clauses.append([-s[i - 1][j], s[i][j]])
            clauses.append([-lits[i], -s[i - 1][R]])
        clauses.append([-lits[n - 1], -s[n - 2][R]])

    with tempfile.NamedTemporaryFile("w", suffix=".cnf", dir="/tmp/math_build/sa2", delete=True) as tf:
        tf.write(f"p cnf {next_var - 1} {len(clauses)}\n")
        for cl in clauses:
            tf.write(" ".join(map(str, cl)) + " 0\n")
        tf.flush()
        proc = subprocess.run(["cadical", "-q", tf.name], capture_output=True, text=True)
        dt = round(time.time() - t0, 3)
        if proc.returncode == 20:
            return False, None, dt
        elif proc.returncode == 10:
            vals = set()
            for ln in proc.stdout.splitlines():
                if ln.startswith("v "):
                    for tok in ln.split()[1:]:
                        iv = int(tok)
                        if 1 <= iv <= n:
                            vals.add(iv)
            S = sorted(vals)
            ok, info = verify_witness_bruteforce(n, S)
            assert ok, f"CaDiCaL produced invalid witness for n={n}: {info}"
            assert len(S) >= k
            return True, S, dt
        else:
            raise RuntimeError(f"CaDiCaL error code {proc.returncode}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["scip", "cadical", "all"], default="all")
    args = parser.parse_args()

    cert_path = "/tmp/math_build/sa2/erdos_796_certificates.json"
    try:
        with open(cert_path) as f:
            cert = json.load(f)
    except FileNotFoundError:
        cert = {
            "problem": "Erdos #796 (OEIS A401834)",
            "author": "Shlok Bendkule (ORCID 0009-0004-8376-4387)",
            "controls": {},
            "new_terms": {},
            "negative_controls": {},
        }

    oeis_controls = [(20, 17), (30, 25), (40, 32), (65, 50)]
    target_new = [
        (66, 50, "non_jump_composite"),
        (67, 51, "prime_jump"),
        (68, 51, "non_jump_composite"),
        (69, 52, "jump_composite"),
        (70, 53, "jump_composite"),
        (71, 54, "prime_jump"),
        (72, 54, "non_jump_composite"),
        (73, 55, "prime_jump"),
        (74, 56, "jump_composite"),
        (75, 57, "jump_composite"),
    ]

    if args.mode in ("scip", "all"):
        print("=== SOLVER FAMILY 1: OR-TOOLS SCIP MILP ===", flush=True)
        for n, exp_g in oeis_controls:
            val, S, dt = solve_scip(n)
            assert val == exp_g, f"Control mismatch n={n}: got {val}, expected {exp_g}"
            entry = cert["controls"].setdefault(str(n), {"n": n, "g3": val})
            entry["scip_val"] = val
            entry["scip_time_s"] = dt
            entry["scip_witness"] = S
            print(f"CONTROL n={n:2d}: SCIP g_3({n})={val} (expected {exp_g}) in {dt:.3f}s", flush=True)

        for n, exp_g, kind in target_new:
            if kind == "prime_jump":
                prev_S = cert["new_terms"][str(n - 1)]["scip_witness"]
                S = sorted(prev_S + [n])
                ok, _ = verify_witness_bruteforce(n, S)
                assert ok and len(S) == exp_g
                entry = cert["new_terms"].setdefault(str(n), {"n": n, "g3": exp_g, "kind": kind})
                entry["scip_val"] = exp_g
                entry["scip_time_s"] = 0.0
                entry["scip_method"] = "prime_jump_theorem_from_scip(n-1)"
                entry["scip_witness"] = S
                print(f"NEW     n={n:2d}: PRIME JUMP g_3({n})=g_3({n-1})+1={exp_g} (witness verified)", flush=True)
            else:
                val, S, dt = solve_scip(n)
                assert val == exp_g, f"Mismatch n={n}: got {val}, expected {exp_g}"
                entry = cert["new_terms"].setdefault(str(n), {"n": n, "g3": exp_g, "kind": kind})
                entry["scip_val"] = val
                entry["scip_time_s"] = dt
                entry["scip_method"] = "exact_scip_milp"
                entry["scip_witness"] = S
                print(f"NEW     n={n:2d}: SCIP g_3({n})={val} in {dt:.3f}s (witness verified)", flush=True)

        with open(cert_path, "w") as f:
            json.dump(cert, f, indent=2)

    if args.mode in ("cadical", "all"):
        print("\n=== SOLVER FAMILY 2: CADICAL CDCL SAT ===", flush=True)
        for n, exp_g in oeis_controls:
            sat_ok, S, dt_sat = solve_cadical_at_least(n, exp_g, force_n=False)
            assert sat_ok and len(S) >= exp_g
            unsat_ok, _, dt_unsat = solve_cadical_at_least(n, exp_g + 1, force_n=False)
            assert not unsat_ok
            entry = cert["controls"].setdefault(str(n), {"n": n, "g3": exp_g})
            entry["cadical_sat_k"] = exp_g
            entry["cadical_sat_time_s"] = dt_sat
            entry["cadical_unsat_k"] = exp_g + 1
            entry["cadical_unsat_time_s"] = dt_unsat
            entry["cadical_witness"] = S
            print(f"CONTROL n={n:2d}: CaDiCaL SAT(k={exp_g})={dt_sat:.3f}s, UNSAT(k={exp_g+1})={dt_unsat:.3f}s", flush=True)

        for n, exp_g, kind in target_new:
            entry = cert["new_terms"].setdefault(str(n), {"n": n, "g3": exp_g, "kind": kind})
            if kind == "prime_jump":
                prev_S = cert["new_terms"][str(n - 1)]["cadical_witness"]
                S = sorted(prev_S + [n])
                ok, _ = verify_witness_bruteforce(n, S)
                assert ok and len(S) == exp_g
                entry["cadical_method"] = "prime_jump_theorem_from_cadical(n-1)"
                entry["cadical_sat_k"] = exp_g
                entry["cadical_witness"] = S
                print(f"NEW     n={n:2d}: CaDiCaL+PrimeThm g_3({n})={exp_g} (exact)", flush=True)
            elif kind == "non_jump_composite":
                sat_ok, S, dt_sat = solve_cadical_at_least(n, exp_g, force_n=False)
                assert sat_ok and len(S) >= exp_g
                unsat_ok, _, dt_unsat = solve_cadical_at_least(n, exp_g + 1, force_n=True)
                assert not unsat_ok
                entry["cadical_method"] = "exact_sat_and_forced_n_unsat"
                entry["cadical_sat_k"] = exp_g
                entry["cadical_sat_time_s"] = dt_sat
                entry["cadical_unsat_k"] = exp_g + 1
                entry["cadical_unsat_time_s"] = dt_unsat
                entry["cadical_witness"] = S
                print(f"NEW     n={n:2d}: CaDiCaL SAT(k={exp_g})={dt_sat:.3f}s, UNSAT(k={exp_g+1}, force_{n})={dt_unsat:.3f}s", flush=True)
            else:
                sat_ok, S, dt_sat = solve_cadical_at_least(n, exp_g, force_n=True)
                assert sat_ok and len(S) >= exp_g
                entry["cadical_method"] = "exact_sat_witness_plus_monotonicity_from_cadical(n-1)"
                entry["cadical_sat_k"] = exp_g
                entry["cadical_sat_time_s"] = dt_sat
                entry["cadical_witness"] = S
                print(f"NEW     n={n:2d}: CaDiCaL SAT(k={exp_g})={dt_sat:.3f}s + monotonicity <= g_3({n-1})+1={exp_g}", flush=True)

        bad_S = [1, 2, 3, 4, 6, 12]
        ok_bad, _ = verify_witness_bruteforce(12, bad_S)
        assert not ok_bad
        sat_bad, _, dt_bad = solve_cadical_at_least(12, 6, forced_elements=bad_S)
        assert not sat_bad
        cert["negative_controls"]["planted_3rep_collision_12"] = {
            "planted_set": bad_S,
            "product_12_factorizations": [[1, 12], [2, 6], [3, 4]],
            "bruteforce_rejected": not ok_bad,
            "cadical_unsat": not sat_bad,
            "cadical_time_s": dt_bad,
        }
        print(f"NEGATIVE_CONTROL planted collision {bad_S}: bruteforce_rejected=TRUE, CaDiCaL_UNSAT=TRUE ({dt_bad:.3f}s)", flush=True)

        with open(cert_path, "w") as f:
            json.dump(cert, f, indent=2)
        print("ALL_ERDOS_796_DUAL_CHECKS_PASSED", flush=True)


if __name__ == "__main__":
    main()
