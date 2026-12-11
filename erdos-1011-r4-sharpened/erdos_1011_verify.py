#!/usr/bin/env python3
"""
Independent Python + nauty-geng + CaDiCaL Verifier for Erdős Problem #1011 (r = 4)
Author: Shlok Bendkule (ORCID 0009-0004-8376-4387)
"""

import json
import subprocess
import tempfile
import time
from itertools import combinations


def parse_graph6(line: str):
    s = line.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def max_indep(adj, mask):
    verts = [i for i in range(8) if (mask >> i) & 1]
    k = len(verts)
    best = 0
    for m in range(1, 1 << k):
        pc = m.bit_count()
        if pc <= best:
            continue
        vm = 0
        ok = True
        for b in range(k):
            if (m >> b) & 1:
                v = verts[b]
                if adj[v] & vm:
                    ok = False
                    break
                vm |= 1 << v
        if ok:
            best = pc
    return best


def find_perfect_matchings(adj):
    res = []
    def bt(rem_mask, cur):
        if rem_mask == 0:
            res.append(list(cur))
            return
        u = (rem_mask & -rem_mask).bit_length() - 1
        nbrs = adj[u] & rem_mask
        while nbrs:
            lsb = nbrs & -nbrs
            v = lsb.bit_length() - 1
            nbrs ^= lsb
            cur.append((u, v))
            bt(rem_mask ^ (1 << u) ^ (1 << v), cur)
            cur.pop()
    bt(255, [])
    return res


def enumerate_via_nauty():
    proc = subprocess.run(["nauty-geng", "-q", "-t", "8"], capture_output=True, text=True, check=True)
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    n_geng = len(lines)

    pareto = {(q, p1, p2): {} for q in range(5) for p1 in range(q + 1) for p2 in range(5 - q)}
    max_C_nonk44 = -1000
    max_C_all = -1000
    total_pm_graphs = 0

    for ln in lines:
        n, adj = parse_graph6(ln)
        assert n == 8
        ec = sum(x.bit_count() for x in adj) // 2
        pms = find_perfect_matchings(adj)
        if not pms:
            continue
        total_pm_graphs += 1
        seen_signatures = set()
        for pm in pms:
            def rec_role(ei, vx, vy, s1_edges, s2_edges, u1_list, u2_list):
                nonlocal max_C_nonk44, max_C_all
                if ei == 4:
                    q = len(s1_edges)
                    p1 = vx.bit_count()
                    p2 = vy.bit_count()
                    s1t = 0
                    for a, b in s1_edges:
                        s1t |= (1 << a) | (1 << b)
                    s1t &= ~vx
                    s2t = 0
                    for a, b in s2_edges:
                        s2t |= (1 << a) | (1 << b)
                    s2t &= ~vy
                    st = 255 ^ vx ^ vy
                    ca = max_indep(adj, st)
                    dm1 = max(((adj[i] & vx).bit_count() for i in range(8) if (s1t >> i) & 1), default=0)
                    dm2 = max(((adj[i] & vy).bit_count() for i in range(8) if (s2t >> i) & 1), default=0)
                    base_c0 = ec - q * (4 - q)
                    dct = pareto[(q, p1, p2)]
                    u1_iter = u1_list if p1 > 0 else [-1]
                    u2_iter = u2_list if p2 > 0 else [-1]
                    max_a = 8 if p1 > 0 else 0
                    max_b = 8 if p2 > 0 else 0
                    for u in u1_iter:
                        dx_u = (adj[u] & vx).bit_count() if u >= 0 else 0
                        dy_u = (adj[u] & vy).bit_count() if u >= 0 else 0
                        for w in u2_iter:
                            dy_w = (adj[w] & vy).bit_count() if w >= 0 else 0
                            dx_w = (adj[w] & vx).bit_count() if w >= 0 else 0
                            uw_edge = (u >= 0 and w >= 0 and bool((adj[u] >> w) & 1))
                            sig = (q, p1, p2, ec, ca, dm1, dm2, dx_u, dy_u, dx_w, dy_w, uw_edge)
                            if sig in seen_signatures:
                                continue
                            seen_signatures.add(sig)
                            for a in range(max_a + 1):
                                du = dx_u + a if p1 > 0 else 0
                                eb1 = a * max(0, du - dy_u) if p1 > 0 else 0
                                DY = max(du, dm1)
                                miss1 = max(du * du, dm1 * dm1)
                                for b in range(max_b + 1):
                                    dw_y = dy_w + b if p2 > 0 else 0
                                    dw_x = dw_y + 1 if p2 > 0 else 0
                                    eb2 = b * max(0, dw_x - dx_w) if p2 > 0 else 0
                                    DX = max(dw_x, dm2 + 1 if dm2 > 0 else 0)
                                    miss2 = max(dw_y * dw_x, dm2 * (dm2 + 1) if dm2 > 0 else 0)
                                    eb_tot = (eb1 + eb2) if uw_edge else max(eb1, eb2)
                                    miss_gt = max(du * du + dw_y * dw_x, miss1, miss2) if uw_edge else max(miss1, miss2)
                                    C = base_c0 + p1 * a + p2 * b - eb_tot
                                    if C > max_C_all:
                                        max_C_all = C
                                    if (q == 4 and ec == 16 and a == 0) or (q == 0 and ec == 16 and b == 0):
                                        continue
                                    if C > max_C_nonk44:
                                        max_C_nonk44 = C
                                    key = (ca, DX, DY, miss_gt)
                                    if C > dct.get(key, -10**9):
                                        dct[key] = C
                    return
                u, v = pm[ei]
                s1_edges.append((u, v))
                rec_role(ei + 1, vx, vy, s1_edges, s2_edges, u1_list, u2_list)
                if (adj[v] & vx) == 0:
                    u1_list.append(u)
                    rec_role(ei + 1, vx | (1 << v), vy, s1_edges, s2_edges, u1_list, u2_list)
                    u1_list.pop()
                if (adj[u] & vx) == 0:
                    u1_list.append(v)
                    rec_role(ei + 1, vx | (1 << u), vy, s1_edges, s2_edges, u1_list, u2_list)
                    u1_list.pop()
                s1_edges.pop()

                s2_edges.append((u, v))
                rec_role(ei + 1, vx, vy, s1_edges, s2_edges, u1_list, u2_list)
                if (adj[v] & vy) == 0:
                    u2_list.append(u)
                    rec_role(ei + 1, vx, vy | (1 << v), s1_edges, s2_edges, u1_list, u2_list)
                    u2_list.pop()
                if (adj[u] & vy) == 0:
                    u2_list.append(v)
                    rec_role(ei + 1, vx, vy | (1 << u), s1_edges, s2_edges, u1_list, u2_list)
                    u2_list.pop()
                s2_edges.pop()

            rec_role(0, 0, 0, [], [], [], [])

    return n_geng, total_pm_graphs, pareto, max_C_nonk44, max_C_all


def max_t_fn(n, M):
    tm = 0
    for t in range(1, n):
        if ((n - t) ** 2) // 4 + sum((3 * (n - j)) // 8 for j in range(t)) >= M:
            tm = t
    return tm


def fast_k44_rwwy_ub(n, t, p, is_q0):
    s_T = 8 - p
    r = t - s_T
    if r < 0:
        return -10**9
    m_gt = n - t
    delta = (3 * m_gt) // 8 + 1
    extra_side = (p + 1 if is_q0 else p) if p >= 1 else (1 if is_q0 else 0)
    if 2 * delta + extra_side > m_gt:
        return -10**9
    del_all = sum((3 * (n - j)) // 8 for j in range(t))
    d2 = sum(max((3 * (n - k - b + 1)) // 8 + min(b, 4) for b in range(s_T + 1)) for k in range(1, r + 1))
    best = -10**9
    miss_gt = (p * extra_side) if p >= 1 else 0
    for big_s in range(delta + extra_side, m_gt - delta + 1):
        small_s = m_gt - big_s
        ub = min(small_s * big_s - miss_gt + del_all, (small_s + (4 - p)) * big_s + 16 + d2)
        if ub > best:
            best = ub
    return best


def max_e_k44_exact(n, t, p, is_q0, M_target):
    fast_ub = fast_k44_rwwy_ub(n, t, p, is_q0)
    if fast_ub < M_target:
        return fast_ub
    s_T = 8 - p
    r = t - s_T
    if r < 0:
        return -10**9
    m_gt = n - t
    delta = (3 * m_gt) // 8 + 1
    extra_side = (p + 1 if is_q0 else p) if p >= 1 else (1 if is_q0 else 0)
    if 2 * delta + extra_side > m_gt:
        return -10**9
    cap = [0] + [(3 * (n - i + 1)) // 8 for i in range(1, t + 1)]
    del_all = sum(cap[1:])
    all_idx = list(range(1, t + 1))
    part_data = []
    for iu in combinations(all_idx, 4):
        iu_s = set(iu)
        rem = [z for z in all_idx if z not in iu_s]
        for ivt in combinations(rem, 4 - p):
            ivt_s = set(ivt)
            ir = [z for z in rem if z not in ivt_s]
            del_R = sum(cap[j] for j in ir)
            R_cap = sum(max(sum(1 for u in iu if u < j), sum(1 for v in ivt if v < j)) for j in ir)
            u_info = []
            ok = True
            for u in iu:
                tot = cap[u] - p - sum(1 for v in ivt if v > u)
                if tot < 0:
                    ok = False
                    break
                u_info.append((tot, sum(1 for j in ir if j > u)))
            if not ok:
                continue
            v_info = []
            for v in ivt:
                tot = cap[v] - sum(1 for u in iu if u > v)
                if tot < 0:
                    ok = False
                    break
                v_info.append((tot, sum(1 for j in ir if j > v)))
            if not ok:
                continue
            part_data.append((del_R, R_cap, u_info, v_info))

    best_e = -10**9
    for big_s in range(delta + extra_side, m_gt - delta + 1):
        small_s = m_gt - big_s
        uy_lo = extra_side
        uy_hi = (big_s - delta) if p >= 1 else big_s
        for u_y in range(uy_lo, uy_hi + 1):
            v_y = big_s - u_y
            e_gt = small_s * big_s - p * u_y
            ub_del_only = e_gt + del_all
            if ub_del_only <= best_e:
                continue
            for del_R, R_cap, u_info, v_info in part_data:
                s1 = sum(min(u_y + ra, tot) for tot, ra in u_info) + sum(min(v_y + ra, tot) for tot, ra in v_info)
                s2 = sum(min(u_y, tot) for tot, _ in u_info) + sum(min(v_y, tot) for tot, _ in v_info)
                e_val = min(ub_del_only, e_gt + 16 + min(s1, s2 + R_cap) + del_R)
                if e_val > best_e:
                    best_e = e_val
    return best_e


def build_grotzsch_blowup(n):
    s1 = (n - 3) // 2
    s2 = (n - 3) - s1
    a = s1 - 2
    b = s2 - 4
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
    for i in range(1, 5):
        u = 4 + i
        edges.append((u, (i + 4) % 5))
        edges.append((u, (i + 1) % 5))
    for i in range(a):
        u = 9 + i
        for v in range(5, 9):
            edges.append((u, v))
    for j in range(b):
        v = 9 + a + j
        edges.append((v, 1))
        edges.append((v, 4))
    for i in range(a):
        for j in range(b):
            edges.append((9 + i, 9 + a + j))
    edges = [(min(u, v), max(u, v)) for u, v in edges]
    assert len(edges) == len(set(edges))
    return n, sorted(edges)


def check_triangle_free(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for u, v in edges:
        if adj[u] & adj[v]:
            return False
    return True


def cadical_3color(n, edges):
    clauses = []
    for v in range(n):
        clauses.append([3 * v + 1, 3 * v + 2, 3 * v + 3])
        clauses.append([-(3 * v + 1), -(3 * v + 2)])
        clauses.append([-(3 * v + 1), -(3 * v + 3)])
        clauses.append([-(3 * v + 2), -(3 * v + 3)])
    for u, v in edges:
        for c in range(1, 4):
            clauses.append([-(3 * u + c), -(3 * v + c)])
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", dir="/tmp/math_build/sa2", delete=True) as tf:
        tf.write(f"p cnf {3*n} {len(clauses)}\n")
        for cl in clauses:
            tf.write(" ".join(map(str, cl)) + " 0\n")
        tf.flush()
        proc = subprocess.run(["cadical", "-q", tf.name], capture_output=True, text=True)
        if proc.returncode == 20:
            return False, None
        elif proc.returncode == 10:
            vals = set()
            for ln in proc.stdout.splitlines():
                if ln.startswith("v "):
                    for tok in ln.split()[1:]:
                        iv = int(tok)
                        if iv > 0:
                            vals.add(iv)
            col = {}
            for v in range(n):
                for c in range(3):
                    if (3 * v + c + 1) in vals:
                        col[v] = c
            for u, v in edges:
                assert col[u] != col[v]
            return True, col
        else:
            raise RuntimeError(f"Unexpected CaDiCaL exit code {proc.returncode}")


def main():
    t0 = time.time()
    n_geng, total_pm_graphs, pareto, max_C_nonk44, max_C_all = enumerate_via_nauty()
    t_enum = time.time() - t0
    print(f"NAUTY_ENUM_STATS geng_tf8={n_geng} with_pm={total_pm_graphs} "
          f"max_C_nonK44={max_C_nonk44} max_C_all={max_C_all} time={t_enum:.3f}s", flush=True)
    assert n_geng == 410
    assert max_C_nonk44 == 15
    assert max_C_all == 16

    cert = {
        "problem": "Erdos #1011 (r=4)",
        "author": "Shlok Bendkule (ORCID 0009-0004-8376-4387)",
        "nauty_tf8_isomorphism_classes": n_geng,
        "nauty_tf8_with_perfect_matching": total_pm_graphs,
        "universal_max_C_nonK44": max_C_nonk44,
        "universal_max_C_all": max_C_all,
        "theorems": {},
        "witnesses": {},
        "negative_controls": {},
    }

    suites = [
        ("Theorem_A", lambda n: ((n - 3) ** 2) // 4 + 6, 28, 45, 29),
        ("Theorem_B", lambda n: ((n - 3) ** 2) // 4 + 5, 30, 45, 31),
        ("Theorem_C", lambda n: ((n - 4) ** 2) // 4 + 17, 33, 45, 34),
    ]

    for name, M_fn, n_lo, n_hi, exp_pass in suites:
        print(f"\n=== PYTHON+NAUTY INDEPENDENT CHECK: {name} ===", flush=True)
        rows = {}
        for n in range(n_lo, n_hi + 1):
            M = M_fn(n)
            tm = max_t_fn(n, M)
            ok_c7 = (((n - 4) ** 2) // 4 + 7) < M
            min_c5 = min(64 * (M - sum((3 * (n - j)) // 8 for j in range(t))) - 13 * (n - t) ** 2 for t in range(tm + 1))
            min_c1 = 10**9
            for t in range(4, tm + 1):
                for r in range(0, t - 3):
                    s_T = t - r
                    d1 = sum(max((3 * (n - k - b + 1)) // 8 + min(b, 3) for b in range(s_T + 1)) for k in range(1, r + 1))
                    min_c1 = min(min_c1, M - (((n - r - 4) ** 2) // 4 + 10 + d1))
            min_k44_q4 = 10**9
            min_k44_q0 = 10**9
            for p in range(5):
                for t in range(8 - p, tm + 1):
                    min_k44_q4 = min(min_k44_q4, M - max_e_k44_exact(n, t, p, False, M))
                    min_k44_q0 = min(min_k44_q0, M - max_e_k44_exact(n, t, p, True, M))
            min_nk = 10**9
            for (q, p1, p2), dct in pareto.items():
                p = p1 + p2
                s_T = 8 - p
                dx_c = q - p1
                dy_c = (4 - q) - p2
                for t in range(s_T, tm + 1):
                    r = t - s_T
                    m_gt = n - t
                    delta = (3 * m_gt) // 8 + 1
                    del_all = sum((3 * (n - j)) // 8 for j in range(t))
                    d2_by_ca = [sum(max((3 * (n - k - b + 1)) // 8 + min(b, ca) for b in range(s_T + 1)) for k in range(1, r + 1)) for ca in range(5)]
                    for (ca, DX, DY, miss_gt), C in dct.items():
                        minX = delta + DX
                        minY = delta + DY
                        if minX + minY > m_gt:
                            continue
                        d2 = d2_by_ca[ca]
                        ub = -10**9
                        for y in range(minY, m_gt - minX + 1):
                            x = m_gt - y
                            ub_val = min(x * y - miss_gt + del_all, (x + dx_c) * (y + dy_c) + C + d2)
                            if ub_val > ub:
                                ub = ub_val
                        if M - ub < min_nk:
                            min_nk = M - ub
            passed = ok_c7 and (min_c5 > 0) and (min_c1 >= 1) and (min_k44_q4 >= 1) and (min_k44_q0 >= 1) and (min_nk >= 1)
            if n >= exp_pass:
                assert passed, f"{name} failed unexpectedly at n={n}"
            else:
                assert not passed, f"{name} negative control passed unexpectedly at n={n}"
            rows[str(n)] = {
                "M": M, "pass": passed, "C7": ok_c7, "C5": min_c5, "C1": min_c1,
                "K44_q4": min_k44_q4, "K44_q0": min_k44_q0, "nonK44": min_nk
            }
            if n <= exp_pass + 4 or n == n_hi:
                print(f"n={n:2d} M={M:3d} PASS={str(passed):5s} C5={min_c5:+4d} C1={min_c1:+3d} "
                      f"K44q4={min_k44_q4:+3d} K44q0={min_k44_q0:+3d} nonK44={min_nk:+3d}", flush=True)
        cert["theorems"][name] = rows

    print("\n=== CADICAL SAT 3-COLORING WITNESS & NEGATIVE CONTROL CHECKS ===", flush=True)
    for n in [29, 30, 31, 32]:
        nv, edges = build_grotzsch_blowup(n)
        assert check_triangle_free(nv, edges)
        sat, _ = cadical_3color(nv, edges)
        assert not sat
        cert["witnesses"][f"G_{n}"] = {
            "n": nv, "edges_count": len(edges), "f4_n": len(edges) + 1,
            "triangle_free": True, "cadical_3colorable": False, "edges": edges
        }
        print(f"WITNESS G_{n}: V={nv} E={len(edges)} K3_free=TRUE CaDiCaL_3color=UNSAT => f_4({n})={len(edges)+1}", flush=True)

    nv, edges = build_grotzsch_blowup(29)
    edges_neg = [e for e in edges if e != (0, 1)]
    sat, col = cadical_3color(nv, edges_neg)
    assert sat
    cert["negative_controls"]["G_29_minus_0_1"] = {
        "n": nv, "edges_count": len(edges_neg), "cadical_3colorable": True, "coloring": col
    }
    print(f"NEGATIVE_CONTROL G_29-(0,1): V={nv} E={len(edges_neg)} CaDiCaL_3color=SAT (valid 3-coloring verified)", flush=True)

    elapsed = time.time() - t0
    cert["verification_time_sec"] = round(elapsed, 3)
    with open("/tmp/math_build/sa2/erdos_1011_certificates.json", "w") as f:
        json.dump(cert, f, indent=2)
    print(f"ALL_PYTHON_NAUTY_CADICAL_CHECKS_PASSED in {elapsed:.3f}s", flush=True)


if __name__ == "__main__":
    main()
