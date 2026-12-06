#!/usr/bin/env python3
"""
Exact Q(sqrt(2)) Generator and Dual Verifier (Symbolic Q(sqrt(2)) + 65-digit mpmath)
for Packing n = 751 Unit Cubes in a Cube of Side s = 4 + 4*sqrt(2) = 9.65685424949238019...

Author: Shlok Bendkule (l4rp7) | ORCID: 0009-0004-8376-4387
Date: December 5, 2026
Target: Erich Friedman's Packing Center - Cubes in Cubes (cubincub), n = 748..751
Prior Record: s = 9 + 1/sqrt(2) = 9.70710678118654752... (Mohsen Karimi, November 2026)
Improvement: 5 - (7/2)*sqrt(2) = 0.05025253169416733...
"""

from fractions import Fraction
import math
import os
import time
import mpmath as mp


class Q2:
    """Exact element a + b*sqrt(2) in Q(sqrt(2)) with a, b in Q."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        if not isinstance(o, Q2):
            o = Q2(o)
        return Q2(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        if not isinstance(o, Q2):
            o = Q2(o)
        return Q2(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __mul__(self, o):
        if not isinstance(o, Q2):
            o = Q2(o)
        return Q2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def sign(self):
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        lhs = self.a * self.a
        rhs = 2 * self.b * self.b
        if self.a > 0:
            return 1 if lhs > rhs else -1
        return 1 if rhs > lhs else -1

    def __lt__(self, o): return (self - o).sign() < 0
    def __le__(self, o): return (self - o).sign() <= 0
    def __gt__(self, o): return (self - o).sign() > 0
    def __ge__(self, o): return (self - o).sign() >= 0
    def __eq__(self, o): return (self - o).sign() == 0
    def __abs__(self): return self if self.sign() >= 0 else -self

    def to_mpf(self):
        return (
            mp.mpf(self.a.numerator) / mp.mpf(self.a.denominator)
            + (mp.mpf(self.b.numerator) / mp.mpf(self.b.denominator)) * mp.sqrt(2)
        )

    def to_float(self):
        return float(self.a) + float(self.b) * math.sqrt(2)

    def to_sym_str(self):
        sa = str(self.a)
        if self.b == 0:
            return sa
        sb = str(self.b)
        if self.a == 0:
            return f"({sb})*sqrt(2)"
        return f"{sa}+({sb})*sqrt(2)"


ZERO = Q2(0)
ONE = Q2(1)
HALF = Q2(Fraction(1, 2))
INV_RT2 = Q2(0, Fraction(1, 2))

R_ID = (
    (ONE, ZERO, ZERO),
    (ZERO, ONE, ZERO),
    (ZERO, ZERO, ONE),
)
R_XY45 = (
    (INV_RT2, -INV_RT2, ZERO),
    (INV_RT2, INV_RT2, ZERO),
    (ZERO, ZERO, ONE),
)
R_XZ45 = (
    (INV_RT2, ZERO, -INV_RT2),
    (ZERO, ONE, ZERO),
    (INV_RT2, ZERO, INV_RT2),
)
R_YZ45 = (
    (ONE, ZERO, ZERO),
    (ZERO, INV_RT2, -INV_RT2),
    (ZERO, INV_RT2, INV_RT2),
)


def build_s66_2d():
    s0 = Q2(3, 4)
    sq = []
    for i in range(3):
        for j in range(3):
            if i + j + 2 <= 3:
                sq.append((Q2(i) + HALF, Q2(j) + HALF, False))
    for i in range(3):
        for j in range(3):
            if i + j + 2 <= 3:
                sq.append((s0 - Q2(i) - HALF, s0 - Q2(j) - HALF, False))
    for i in range(6):
        for j in range(6):
            if i + j + 2 <= 6:
                sq.append((Q2(i) + HALF, s0 - Q2(j) - HALF, False))
    for i in range(7):
        for j in range(7):
            if i + j + 2 <= 7:
                sq.append((s0 - Q2(i) - HALF, Q2(j) + HALF, False))
    u0 = Q2(3) * INV_RT2
    v0 = (Q2(6) - s0) * INV_RT2
    for r in range(8):
        uc = u0 + Q2(r) + HALF
        for c in range(3):
            vc = v0 + Q2(c) + HALF
            cx = (uc + vc) * INV_RT2
            cy = (uc - vc) * INV_RT2
            sq.append((cx, cy, True))
    assert len(sq) == 66
    return s0, sq


def build_751_cubes():
    s0, sq66 = build_s66_2d()
    s1 = s0 + ONE
    cubes = []

    # Box 0: Core [0, s0]^3 -> 8 layers x 66 = 528 cubes
    for k in range(8):
        cz = Q2(k) + HALF
        for (cx, cy, rot45) in sq66:
            R = R_XY45 if rot45 else R_ID
            cubes.append((cx, cy, cz, R, "core_xy45" if rot45 else "core_aa"))

    # Box 1: +Z slab [0, s1]^2 x [s0, s1] -> 66 + 8 + 9 = 83 cubes
    cz_top = s0 + HALF
    for (cx, cy, rot45) in sq66:
        R = R_XY45 if rot45 else R_ID
        cubes.append((cx, cy, cz_top, R, "zslab_xy45" if rot45 else "zslab_aa"))
    for j in range(8):
        cubes.append((s0 + HALF, Q2(j) + HALF, cz_top, R_ID, "zslab_border"))
    for i in range(9):
        cubes.append((Q2(i) + HALF, s0 + HALF, cz_top, R_ID, "zslab_border"))

    # Box 2: +Y slab [0, s1] x [s0, s1] x [0, s0] -> 66 + 8 = 74 cubes
    cy_back = s0 + HALF
    for (cx, cz, rot45) in sq66:
        R = R_XZ45 if rot45 else R_ID
        cubes.append((cx, cy_back, cz, R, "yslab_xz45" if rot45 else "yslab_aa"))
    for k in range(8):
        cubes.append((s0 + HALF, cy_back, Q2(k) + HALF, R_ID, "yslab_border"))

    # Box 3: +X slab [s0, s1] x [0, s0]^2 -> 66 cubes
    cx_right = s0 + HALF
    for (cy, cz, rot45) in sq66:
        R = R_YZ45 if rot45 else R_ID
        cubes.append((cx_right, cy, cz, R, "xslab_yz45" if rot45 else "xslab_aa"))

    assert len(cubes) == 751
    return s1, cubes


def cube_vertices_q2(cx, cy, cz, R):
    verts = []
    for sx in (-HALF, HALF):
        for sy in (-HALF, HALF):
            for sz in (-HALF, HALF):
                vx = cx + R[0][0] * sx + R[0][1] * sy + R[0][2] * sz
                vy = cy + R[1][0] * sx + R[1][1] * sy + R[1][2] * sz
                vz = cz + R[2][0] * sx + R[2][1] * sy + R[2][2] * sz
                verts.append((vx, vy, vz))
    return verts


def verify_exact_q2(s, cubes):
    t0 = time.time()
    n = len(cubes)
    for R in (R_ID, R_XY45, R_XZ45, R_YZ45):
        for i in range(3):
            for j in range(3):
                dot = R[0][i] * R[0][j] + R[1][i] * R[1][j] + R[2][i] * R[2][j]
                expected = ONE if i == j else ZERO
                assert dot == expected, "Orthonormality failure"
        det = (
            R[0][0] * (R[1][1] * R[2][2] - R[1][2] * R[2][1])
            - R[0][1] * (R[1][0] * R[2][2] - R[1][2] * R[2][0])
            + R[0][2] * (R[1][0] * R[2][1] - R[1][1] * R[2][0])
        )
        assert det == ONE, "Determinant != +1"

    aabbs = []
    for idx, (cx, cy, cz, R, tag) in enumerate(cubes):
        verts = cube_vertices_q2(cx, cy, cz, R)
        xs = [v[0] for v in verts]
        ys = [v[1] for v in verts]
        zs = [v[2] for v in verts]
        assert min(xs) >= ZERO and max(xs) <= s, f"X boundary violation on cube {idx}"
        assert min(ys) >= ZERO and max(ys) <= s, f"Y boundary violation on cube {idx}"
        assert min(zs) >= ZERO and max(zs) <= s, f"Z boundary violation on cube {idx}"
        aabbs.append((min(xs), max(xs), min(ys), max(ys), min(zs), max(zs)))

    diag_axes = [
        (ONE, ONE, ZERO), (ONE, -ONE, ZERO),
        (ONE, ZERO, ONE), (ONE, ZERO, -ONE),
        (ZERO, ONE, ONE), (ZERO, ONE, -ONE),
    ]
    exact_sat_checks = 0
    for i in range(n):
        xi0, xi1, yi0, yi1, zi0, zi1 = aabbs[i]
        for j in range(i + 1, n):
            xj0, xj1, yj0, yj1, zj0, zj1 = aabbs[j]
            if xi1 <= xj0 or xj1 <= xi0 or yi1 <= yj0 or yj1 <= yi0 or zi1 <= zj0 or zj1 <= zi0:
                continue
            exact_sat_checks += 1
            vi = cube_vertices_q2(*cubes[i][:4])
            vj = cube_vertices_q2(*cubes[j][:4])
            separated = False
            for ax, ay, az in diag_axes:
                pi = [v[0] * ax + v[1] * ay + v[2] * az for v in vi]
                pj = [v[0] * ax + v[1] * ay + v[2] * az for v in vj]
                if max(pi) <= min(pj) or max(pj) <= min(pi):
                    separated = True
                    break
            assert separated, f"EXACT OVERLAP between cubes {i} and {j}!"
    dt = time.time() - t0
    print(
        f"[PASS 1 - EXACT Q(sqrt(2))] Verified {n} cubes, {n * 8} vertices, {n * (n - 1) // 2} pairs "
        f"({exact_sat_checks} diagonal SAT pairs): 0 overlaps, 0 boundary violations ({dt:.2f}s)"
    )


def export_coords(path, s, cubes):
    mp.mp.dps = 65
    s_mp = s.to_mpf()
    prior_mp = mp.mpf(9) + 1 / mp.sqrt(2)
    diff_mp = prior_mp - s_mp

    with open(path, "w", encoding="utf-8") as f:
        f.write("# Erich Friedman's Packing Center - Cubes in Cubes (cubincub)\n")
        f.write("# Record Break: n = 748, 749, 750, 751 unit cubes in a cube of side s = 4 + 4*sqrt(2)\n")
        f.write("# Author: Shlok Bendkule (l4rp7) | ORCID: 0009-0004-8376-4387\n")
        f.write("# Date: 2026-12-05\n")
        f.write("# Exact Side Length: s = 4 + 4*sqrt(2)\n")
        f.write(f"# Decimal (65 digits): s = {mp.nstr(s_mp, 65)}\n")
        f.write(f"# Prior Record (n=748..771): s = 9 + 1/sqrt(2) = {mp.nstr(prior_mp, 65)} (Mohsen Karimi, Nov 2026)\n")
        f.write(f"# Improvement: Delta_s = 5 - (7/2)*sqrt(2) = {mp.nstr(diff_mp, 65)}\n")
        f.write("# Decomposition: 528 (Core 8x66) + 83 (+Z Slab) + 74 (+Y Slab) + 66 (+X Slab) = 751 unit cubes\n")
        f.write("# Format: idx tag cx cy cz R00 R01 R02 R10 R11 R12 R20 R21 R22 | exact_cx exact_cy exact_cz\n")
        for idx, (cx, cy, cz, R, tag) in enumerate(cubes):
            vals = [cx.to_mpf(), cy.to_mpf(), cz.to_mpf()] + [
                R[r][c].to_mpf() for r in range(3) for c in range(3)
            ]
            dec_str = " ".join(mp.nstr(v, 65) for v in vals)
            sym_str = f"{cx.to_sym_str()} {cy.to_sym_str()} {cz.to_sym_str()}"
            f.write(f"{idx} {tag} {dec_str} | {sym_str}\n")
    print(f"[EXPORT] Wrote {len(cubes)} cubes to {path}")


def verify_mpmath_from_file(path):
    t0 = time.time()
    mp.mp.dps = 65
    s_mp = mp.mpf(4) + 4 * mp.sqrt(2)
    tol = mp.mpf("1e-58")

    cubes_mp = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            left = line.split("|")[0].strip().split()
            idx = int(left[0])
            tag = left[1]
            nums = [mp.mpf(x) for x in left[2:14]]
            c = nums[0:3]
            R = [nums[3:6], nums[6:9], nums[9:12]]
            cubes_mp.append((idx, tag, c, R))

    n = len(cubes_mp)
    assert n == 751, f"Expected 751 cubes, got {n}"

    max_ortho_err = mp.mpf(0)
    max_det_err = mp.mpf(0)
    max_bound_viol = mp.mpf(0)

    aabbs_f = []
    half = mp.mpf("0.5")
    for idx, tag, c, R in cubes_mp:
        for i in range(3):
            for j in range(3):
                dot = R[0][i] * R[0][j] + R[1][i] * R[1][j] + R[2][i] * R[2][j]
                err = abs(dot - (1 if i == j else 0))
                if err > max_ortho_err:
                    max_ortho_err = err
        det = (
            R[0][0] * (R[1][1] * R[2][2] - R[1][2] * R[2][1])
            - R[0][1] * (R[1][0] * R[2][2] - R[1][2] * R[2][0])
            + R[0][2] * (R[1][0] * R[2][1] - R[1][1] * R[2][0])
        )
        derr = abs(det - 1)
        if derr > max_det_err:
            max_det_err = derr

        ext = [half * (abs(R[k][0]) + abs(R[k][1]) + abs(R[k][2])) for k in range(3)]
        for k in range(3):
            lo = c[k] - ext[k]
            hi = c[k] + ext[k]
            if lo < -max_bound_viol:
                max_bound_viol = -lo
            if hi - s_mp > max_bound_viol:
                max_bound_viol = hi - s_mp
        aabbs_f.append((
            float(c[0] - ext[0]) - 1e-6, float(c[0] + ext[0]) + 1e-6,
            float(c[1] - ext[1]) - 1e-6, float(c[1] + ext[1]) + 1e-6,
            float(c[2] - ext[2]) - 1e-6, float(c[2] + ext[2]) + 1e-6,
        ))

    assert max_ortho_err < tol, f"Ortho error too high: {max_ortho_err}"
    assert max_det_err < tol, f"Det error too high: {max_det_err}"
    assert max_bound_viol < tol, f"Boundary violation too high: {max_bound_viol}"

    def cross(a, b):
        return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

    def dot3(a, b):
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    min_sep = mp.mpf(999)
    sat_pairs = 0
    for i in range(n):
        xi0, xi1, yi0, yi1, zi0, zi1 = aabbs_f[i]
        ci, Ri = cubes_mp[i][2], cubes_mp[i][3]
        Ai = [(Ri[0][k], Ri[1][k], Ri[2][k]) for k in range(3)]
        for j in range(i + 1, n):
            xj0, xj1, yj0, yj1, zj0, zj1 = aabbs_f[j]
            if xi1 < xj0 or xj1 < xi0 or yi1 < yj0 or yj1 < yi0 or zi1 < zj0 or zj1 < zi0:
                continue
            sat_pairs += 1
            cj, Rj = cubes_mp[j][2], cubes_mp[j][3]
            Aj = [(Rj[0][k], Rj[1][k], Rj[2][k]) for k in range(3)]
            d = (cj[0] - ci[0], cj[1] - ci[1], cj[2] - ci[2])

            axes = list(Ai) + list(Aj)
            for u in Ai:
                for v in Aj:
                    cr = cross(u, v)
                    nrm = mp.sqrt(dot3(cr, cr))
                    if nrm > mp.mpf("1e-30"):
                        axes.append((cr[0] / nrm, cr[1] / nrm, cr[2] / nrm))

            best_gap = mp.mpf(-999)
            for L in axes:
                dist = abs(dot3(d, L))
                ri = half * (abs(dot3(Ai[0], L)) + abs(dot3(Ai[1], L)) + abs(dot3(Ai[2], L)))
                rj = half * (abs(dot3(Aj[0], L)) + abs(dot3(Aj[1], L)) + abs(dot3(Aj[2], L)))
                gap = dist - (ri + rj)
                if gap > best_gap:
                    best_gap = gap
            if best_gap < min_sep:
                min_sep = best_gap
            assert best_gap > -tol, f"65-digit SAT OVERLAP between {i} and {j}: gap={best_gap}"

    dt = time.time() - t0
    print(f"[PASS 2 - 65-DIGIT MPMATH] Verified {n} cubes from {os.path.basename(path)} ({sat_pairs} close pairs):")
    print(f" max |R^T R - I|       = {mp.nstr(max_ortho_err, 6)}")
    print(f" max |det(R) - 1|      = {mp.nstr(max_det_err, 6)}")
    print(f" max boundary violation= {mp.nstr(max_bound_viol, 6)}")
    print(f" min SAT separation    = {mp.nstr(min_sep, 6)} (>= 0 within 1e-58)")
    print(f" elapsed               = {dt:.2f}s")
    print("DUAL VERIFICATION COMPLETE: 100% PASS (0 OVERLAPS, 0 BOUNDARY VIOLATIONS).")


if __name__ == "__main__":
    out_dir = os.path.dirname(os.path.abspath(__file__))
    coords_path = os.path.join(out_dir, "cubes_s4_plus_4sqrt2_n751.txt")
    s1, cubes = build_751_cubes()
    verify_exact_q2(s1, cubes)
    export_coords(coords_path, s1, cubes)
    verify_mpmath_from_file(coords_path)
