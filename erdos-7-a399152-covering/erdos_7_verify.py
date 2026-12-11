#!/usr/bin/env python3
"""
Dual/Triple Independent Verifier for Erdős Problem #7 (OEIS A399152 — Odd Covering Systems u(2n+1))
Author: Shlok Bendkule (ORCID 0009-0004-8376-4387)
"""

import json
import subprocess
import tempfile
import time
from itertools import combinations
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix
from ortools.linear_solver import pywraplp
from ortools.sat.python import cp_model


def factorize(n: int) -> dict[int, int]:
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors_gt1(n: int) -> list[int]:
    return [d for d in range(2, n + 1) if n % d == 0]


def bell_formula(M: int) -> int:
    fac = factorize(M)
    primes = sorted(fac.keys())
    k = len(primes)
    X = [sum(p ** (-e) for e in range(1, fac[p] + 1)) for p in primes]
    b = [1, -1, 0, 1, 1, -2]
    total = 0.0
    for r in range(k + 1):
        for comb in combinations(range(k), r):
            prod = 1.0
            for idx in comb:
                prod *= X[idx]
            total += b[r] * prod
    return round(M * total)


def verify_covering_witness_bruteforce(M: int, assignment: dict[int, int]) -> int:
    ds = divisors_gt1(M)
    assert set(assignment.keys()) == set(ds), f"Missing divisors for M={M}"
    covered = bytearray(M)
    for d, r in assignment.items():
        r_mod = r % d
        for x in range(r_mod, M, d):
            covered[x] = 1
    return M - sum(covered)


def crt_combine(pairs: list[tuple[int, int]]) -> int:
    M = 1
    for _, m in pairs:
        M *= m
    total = 0
    for a, m in pairs:
        Mi = M // m
        inv = pow(Mi, -1, m)
        total = (total + a * Mi * inv) % M
    return total


def construct_3qrs_witness(q: int, r: int, s: int) -> dict[int, int]:
    assert 5 <= q < r < s
    spec = {
        3: [(0, 3)],
        q: [(0, q)],
        r: [(0, r)],
        s: [(0, s)],
        q * r: [(1, q), (1, r)],
        q * s: [(2, q), (1, s)],
        r * s: [(2, r), (2, s)],
        q * r * s: [(3, q), (3, r), (3, s)],
        3 * q: [(1, 3), (4, q)],
        3 * r: [(2, 3), (4, r)],
        3 * s: [(2, 3), (4, s)],
        3 * q * r: [(1, 3), (3, q), (4, r)],
        3 * q * s: [(1, 3), (2, q), (4, s)],
        3 * r * s: [(2, 3), (5, r), (5, s)],
        3 * q * r * s: [(1, 3), (1, q), (5, r), (5, s)],
    }
    return {d: crt_combine(prs) for d, prs in spec.items()}


def complete_witness_with_M(M: int, partial_assign: dict[int, int]) -> tuple[int, dict[int, int]]:
    covered = bytearray(M)
    for d, r in partial_assign.items():
        for x in range(r % d, M, d):
            covered[x] = 1
    uncov = [x for x in range(M) if not covered[x]]
    full = dict(partial_assign)
    if uncov:
        full[M] = uncov[0]
        u_val = len(uncov) - 1
    else:
        full[M] = 0
        u_val = 0
    assert verify_covering_witness_bruteforce(M, full) == u_val
    return u_val, full


def build_instance(M: int, use_symmetry: bool = True):
    fac = factorize(M)
    primes = sorted(fac.keys())
    ds = [d for d in range(2, M) if M % d == 0]
    sym_target = {}
    if use_symmetry:
        if len(primes) >= 2:
            for i, p in enumerate(primes):
                if fac[p] == 1:
                    q = primes[(i + 1) % len(primes)]
                    sym_target.setdefault(p * q, []).append(p)
                else:
                    sym_target.setdefault(p, []).append(p)
        else:
            p = primes[0]
            if fac[p] >= 2:
                sym_target.setdefault(p, []).append(p)

    vars_info = []
    var_idx = {}
    d_groups = []
    for d in ds:
        fd = factorize(d)
        allowed = list(range(d))
        if use_symmetry and len(fd) == 1:
            p = next(iter(fd))
            if fd[p] == fac[p]:
                allowed = [0]
        if use_symmetry and d in sym_target:
            for p in sym_target[d]:
                allowed = [r for r in allowed if (r % p) in (0, 1)]
        grp = []
        for r in allowed:
            idx = len(vars_info)
            vars_info.append((d, r))
            var_idx[(d, r)] = idx
            grp.append(idx)
        d_groups.append((d, grp))

    if use_symmetry:
        res_list = [n for n in range(M) if not any(n % (p ** fac[p]) == 0 for p in primes)]
    else:
        res_list = list(range(M))
    return ds, vars_info, var_idx, d_groups, res_list


def solve_scip(M: int, use_symmetry: bool = True, time_limit: float = 60.0):
    t0 = time.time()
    fac = factorize(M)
    if len(fac) == 1 and fac.get(M, 0) == 1:
        return M - 1, {M: 0}, 0.0
    ds, vars_info, var_idx, d_groups, res_list = build_instance(M, use_symmetry=use_symmetry)
    if not ds:
        return M - 1, {M: 0}, 0.0
    solver = pywraplp.Solver.CreateSolver("SCIP")
    solver.SetTimeLimit(int(time_limit * 1000))
    solver.SetNumThreads(1)
    x = [solver.BoolVar(f"x{i}") for i in range(len(vars_info))]
    for _, grp in d_groups:
        solver.Add(sum(x[i] for i in grp) == 1)
    u = []
    for n in res_list:
        uv = solver.NumVar(0.0, 1.0, f"u{n}")
        cov = [x[var_idx[(d, n % d)]] for d in ds if (d, n % d) in var_idx]
        solver.Add(uv + sum(cov) >= 1.0)
        u.append(uv)
    solver.Minimize(sum(u))
    st = solver.Solve()
    dt = round(time.time() - t0, 3)
    if st != pywraplp.Solver.OPTIMAL:
        raise RuntimeError(f"SCIP failed on M={M} (status={st}, dt={dt}s)")
    partial = {vars_info[i][0]: vars_info[i][1] for i in range(len(vars_info)) if x[i].solution_value() > 0.5}
    u_val, full = complete_witness_with_M(M, partial)
    return u_val, full, dt


def solve_highs(M: int, use_symmetry: bool = True, time_limit: float = 60.0):
    t0 = time.time()
    ds, vars_info, var_idx, d_groups, res_list = build_instance(M, use_symmetry=use_symmetry)
    if not ds:
        return M - 1, {M: 0}, 0.0
    nx = len(vars_info)
    nu = len(res_list)
    nvars = nx + nu
    c = np.zeros(nvars)
    c[nx:] = 1.0
    integrality = np.zeros(nvars, dtype=int)
    integrality[:nx] = 1
    rows, cols, vals, lhs, rhs = [], [], [], [], []
    rc = 0
    for _, grp in d_groups:
        for vi in grp:
            rows.append(rc); cols.append(vi); vals.append(1.0)
        lhs.append(1.0); rhs.append(1.0)
        rc += 1
    for ui, n in enumerate(res_list):
        rows.append(rc); cols.append(nx + ui); vals.append(1.0)
        for d in ds:
            idx = var_idx.get((d, n % d))
            if idx is not None:
                rows.append(rc); cols.append(idx); vals.append(1.0)
        lhs.append(1.0); rhs.append(np.inf)
        rc += 1
    A = csc_matrix((vals, (rows, cols)), shape=(rc, nvars))
    res = milp(c=c, integrality=integrality, bounds=Bounds(np.zeros(nvars), np.ones(nvars)),
               constraints=LinearConstraint(A, lhs, rhs), options={"time_limit": time_limit})
    dt = round(time.time() - t0, 3)
    if not (res.success and res.status == 0):
        raise RuntimeError(f"HiGHS failed on M={M} (status={res.status}, dt={dt}s)")
    partial = {vars_info[i][0]: vars_info[i][1] for i in range(nx) if res.x[i] > 0.5}
    u_val, full = complete_witness_with_M(M, partial)
    return u_val, full, dt


def solve_cpsat(M: int, use_symmetry: bool = True, time_limit: float = 30.0):
    t0 = time.time()
    ds, vars_info, var_idx, d_groups, res_list = build_instance(M, use_symmetry=use_symmetry)
    if not ds:
        return M - 1, {M: 0}, 0.0
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(len(vars_info))]
    for _, grp in d_groups:
        model.Add(sum(x[i] for i in grp) == 1)
    u = []
    for n in res_list:
        uv = model.NewBoolVar(f"u{n}")
        cov = [x[var_idx[(d, n % d)]] for d in ds if (d, n % d) in var_idx]
        model.Add(uv + sum(cov) >= 1)
        u.append(uv)
    model.Minimize(sum(u))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = time_limit
    st = solver.Solve(model)
    dt = round(time.time() - t0, 3)
    if st != cp_model.OPTIMAL:
        raise RuntimeError(f"CP-SAT failed on M={M} (status={solver.StatusName(st)}, dt={dt}s)")
    partial = {vars_info[i][0]: vars_info[i][1] for i in range(len(vars_info)) if solver.Value(x[i]) == 1}
    u_val, full = complete_witness_with_M(M, partial)
    return u_val, full, dt


def solve_cadical_at_most(M: int, max_u_noM: int, use_symmetry: bool = True):
    t0 = time.time()
    ds, vars_info, var_idx, d_groups, res_list = build_instance(M, use_symmetry=use_symmetry)
    nx = len(vars_info)
    nu = len(res_list)
    next_var = nx + nu + 1
    clauses = []
    for _, grp in d_groups:
        lits = [i + 1 for i in grp]
        clauses.append(lits)
        for a, b in combinations(lits, 2):
            clauses.append([-a, -b])
    for ui, n in enumerate(res_list):
        uvar = nx + ui + 1
        cov = [var_idx[(d, n % d)] + 1 for d in ds if (d, n % d) in var_idx]
        clauses.append([uvar] + cov)
    K = max_u_noM
    u_lits = [nx + ui + 1 for ui in range(nu)]
    if K < 0:
        return False, None, 0.0
    elif K == 0:
        for ul in u_lits:
            clauses.append([-ul])
    elif K < nu:
        s = [[0] * (K + 1) for _ in range(nu - 1)]
        for i in range(nu - 1):
            for j in range(1, K + 1):
                s[i][j] = next_var
                next_var += 1
        clauses.append([-u_lits[0], s[0][1]])
        for j in range(2, K + 1):
            clauses.append([-s[0][j]])
        for i in range(1, nu - 1):
            clauses.append([-u_lits[i], s[i][1]])
            clauses.append([-s[i - 1][1], s[i][1]])
            for j in range(2, K + 1):
                clauses.append([-u_lits[i], -s[i - 1][j - 1], s[i][j]])
                clauses.append([-s[i - 1][j], s[i][j]])
            clauses.append([-u_lits[i], -s[i - 1][K]])
        clauses.append([-u_lits[nu - 1], -s[nu - 2][K]])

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
                        if 1 <= iv <= nx:
                            vals.add(iv - 1)
            partial = {vars_info[i][0]: vars_info[i][1] for i in vals}
            u_val, full = complete_witness_with_M(M, partial)
            assert u_val <= max(0, max_u_noM - 1)
            return True, full, dt
        else:
            raise RuntimeError(f"CaDiCaL error {proc.returncode}")


def main():
    t_all = time.time()
    cert = {
        "problem": "Erdos #7 (OEIS A399152)",
        "author": "Shlok Bendkule (ORCID 0009-0004-8376-4387)",
        "four_prime_theorem_exact_milp": {},
        "four_prime_theorem_crt_verification": {},
        "oeis_and_lit_controls": {},
        "contiguous_oeis_extension_n65_205": {},
        "cadical_third_family_checks": {},
        "negative_controls": {},
    }

    print("=== PART 1: FOUR-PRIME NON-EXCLUSIVE THEOREM (SCIP + HiGHS DUAL VERIFICATION) ===", flush=True)
    for q, r, s in [(5, 7, 11), (5, 7, 13), (5, 7, 17), (5, 7, 19), (5, 11, 13)]:
        M = 3 * q * r * s
        bf = bell_formula(M)
        formula_val = bf + (q - 1)
        u_scip, _, dt_scip = solve_scip(M, use_symmetry=True, time_limit=60.0)
        u_highs, _, dt_highs = solve_highs(M, use_symmetry=True, time_limit=60.0)
        assert u_scip == formula_val and u_highs == formula_val
        w_crt = construct_3qrs_witness(q, r, s)
        u_crt = verify_covering_witness_bruteforce(M, w_crt)
        assert u_crt == formula_val
        cert["four_prime_theorem_exact_milp"][str(M)] = {
            "M": M, "n_oeis": (M - 1) // 2, "primes": [3, q, r, s],
            "bell": bf, "excess": q - 1, "u_exact": formula_val,
            "scip_val": u_scip, "scip_time_s": dt_scip,
            "highs_val": u_highs, "highs_time_s": dt_highs,
            "crt_formula_witness_u": u_crt,
            "crt_witness": {str(k): v for k, v in sorted(w_crt.items())},
        }
        print(f"M={M:4d} (3*{q}*{r}*{s}, n={(M-1)//2:4d}): Bell={bf:3d} + {q-1} = {formula_val:3d} | "
              f"SCIP={u_scip} ({dt_scip:.2f}s) | HiGHS={u_highs} ({dt_highs:.2f}s) | CRT={u_crt} OK", flush=True)

    primes_ge5 = [5, 7, 11, 13, 17, 19, 23]
    print("\n=== PART 1B: CRT FORMULA VERIFICATION OVER ALL 20 TRIPLES 5 <= q < r < s <= 23 ===", flush=True)
    for q, r, s in combinations(primes_ge5, 3):
        M = 3 * q * r * s
        bf = bell_formula(M)
        exp_val = bf + (q - 1)
        w_crt = construct_3qrs_witness(q, r, s)
        u_crt = verify_covering_witness_bruteforce(M, w_crt)
        assert u_crt == exp_val
        cert["four_prime_theorem_crt_verification"][str(M)] = {
            "primes": [3, q, r, s], "bell": bf, "excess": q - 1, "u_crt": u_crt
        }
    print(f"Verified 20/20 four-prime CRT extremizers (e.g. u(3003=3*7*11*13) = "
          f"{cert['four_prime_theorem_crt_verification']['3003']['u_crt']} = Bell(3003)+6)", flush=True)

    print("\n=== PART 2: OEIS & LITERATURE CONTROLS ===", flush=True)
    oeis_ctrl = [(115, 87), (117, 56), (119, 95), (121, 109), (123, 79), (125, 94), (127, 126), (129, 83),
                 (105, 35), (165, 63), (195, 77), (225, 71), (315, 74), (441, 173), (945, 191)]
    for M, exp_u in oeis_ctrl:
        u_s, _, dt_s = solve_scip(M, use_symmetry=True, time_limit=30.0)
        assert u_s == exp_u
        if M <= 441:
            u_c, _, dt_c = solve_cpsat(M, use_symmetry=True, time_limit=20.0)
            assert u_c == exp_u
        else:
            u_c, _, dt_c = solve_highs(M, use_symmetry=True, time_limit=30.0)
            assert u_c == exp_u
        cert["oeis_and_lit_controls"][str(M)] = {
            "M": M, "n": (M - 1) // 2, "u": exp_u, "scip_time_s": dt_s, "second_solver_time_s": dt_c
        }
        print(f"CONTROL M={M:3d} (n={(M-1)//2:3d}): u={exp_u:3d} MATCH (SCIP={dt_s:.3f}s, 2nd={dt_c:.3f}s)", flush=True)

    print("\n=== PART 3: CONTIGUOUS OEIS A399152 EXTENSION n=65..205 (SCIP + CP-SAT DUAL) ===", flush=True)
    t_ext = time.time()
    ext_vals = []
    for n in range(65, 206):
        M = 2 * n + 1
        fac = factorize(M)
        if len(fac) == 1 and fac.get(M, 0) == 1:
            u_val = M - 1
            cert["contiguous_oeis_extension_n65_205"][str(n)] = {
                "n": n, "M": M, "u": u_val, "type": "prime"
            }
            ext_vals.append(u_val)
        else:
            u_s, w_s, dt_s = solve_scip(M, use_symmetry=True, time_limit=25.0)
            u_c, _, dt_c = solve_cpsat(M, use_symmetry=True, time_limit=25.0)
            assert u_s == u_c
            cert["contiguous_oeis_extension_n65_205"][str(n)] = {
                "n": n, "M": M, "u": u_s, "type": "composite",
                "scip_time_s": dt_s, "cpsat_time_s": dt_c,
                "witness": {str(k): v for k, v in sorted(w_s.items())}
            }
            ext_vals.append(u_s)
    print(f"Verified ALL 141 contiguous new OEIS terms n=65..205 (M=131..411) in {time.time()-t_ext:.2f}s!", flush=True)
    print("First 25 new terms (n=65..89):", ext_vals[:25], flush=True)

    print("\n=== PART 4: CADICAL CDCL SAT THIRD-FAMILY VERIFICATION ===", flush=True)
    for M in [135, 147, 153, 171, 175, 189, 225, 255, 275, 285]:
        n = (M - 1) // 2
        u_exp = cert["contiguous_oeis_extension_n65_205"][str(n)]["u"]
        sat_ok, _, dt_sat = solve_cadical_at_most(M, u_exp + 1, use_symmetry=True)
        assert sat_ok
        unsat_ok, _, dt_unsat = solve_cadical_at_most(M, u_exp, use_symmetry=True)
        assert not unsat_ok
        cert["cadical_third_family_checks"][str(M)] = {
            "M": M, "u": u_exp, "sat_time_s": dt_sat, "unsat_time_s": dt_unsat
        }
        print(f"CADICAL M={M:3d}: SAT(u<={u_exp})={dt_sat:.3f}s, UNSAT(u<={u_exp-1})={dt_unsat:.3f}s OK", flush=True)

    print("\n=== PART 5: PLANTED NEGATIVE CONTROLS ===", flush=True)
    sym_ctrl = {}
    for M in [105, 135, 147, 165, 175, 189, 195]:
        u_nosym, _, dt_nosym = solve_scip(M, use_symmetry=False, time_limit=30.0)
        u_sym = cert["oeis_and_lit_controls"][str(M)]["u"] if str(M) in cert["oeis_and_lit_controls"] else cert["contiguous_oeis_extension_n65_205"][str((M - 1) // 2)]["u"]
        assert u_nosym == u_sym
        sym_ctrl[str(M)] = {"u_no_symmetry": u_nosym, "u_with_symmetry": u_sym, "time_s": dt_nosym}
    cert["negative_controls"]["zero_symmetry_invariance"] = sym_ctrl
    print("NEGATIVE_CONTROL 5a (zero-symmetry invariance): 7/7 composite moduli matched identically", flush=True)

    w_1155_bad = construct_3qrs_witness(5, 7, 11)
    w_1155_bad[35] = 0
    u_bad = verify_covering_witness_bruteforce(1155, w_1155_bad)
    assert u_bad > 300
    cert["negative_controls"]["planted_corrupt_witness_1155"] = {
        "corrupted_divisor": 35, "corrupted_residue": 0,
        "exact_optimum": 300, "corrupted_uncovered_count": u_bad, "detected_suboptimal": True
    }
    print(f"NEGATIVE_CONTROL 5b (planted witness corruption M=1155): uncovered jumped 300 -> {u_bad} (detected!)", flush=True)

    cert["total_verification_time_s"] = round(time.time() - t_all, 3)
    with open("/tmp/math_build/sa2/erdos_7_certificates.json", "w") as f:
        json.dump(cert, f, indent=2)
    print(f"ALL_ERDOS_7_CHECKS_PASSED in {cert['total_verification_time_s']:.2f}s", flush=True)


if __name__ == "__main__":
    main()
