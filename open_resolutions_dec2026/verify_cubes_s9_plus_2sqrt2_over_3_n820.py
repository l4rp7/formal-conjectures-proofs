#!/usr/bin/env python3
"""
Exact Algebraic Construction & Independent Dual Verification of N = 820 Unit Cubes
in a Cube of Exact Side Length s = 9 + 2*sqrt(2)/3 ≈ 9.942809041582063 (< 10).

Author: Shlok Bendkule (l4rp7) | ORCID: 0009-0004-8376-4387
Date: December 4, 2026

Architecture (Recursive L-Shell Decomposition in exact Q(sqrt(2))):
 [0, S_9]^3 = [0, S_8]^3 U Sigma_1 U Sigma_2 U Sigma_3
 where S_8 = 8 + 2*sqrt(2)/3 and S_9 = 9 + 2*sqrt(2)/3 = S_8 + 1:
 1. Inner cube [0, S_8]^3 : 584 cubes (512 I_3 + 24 R_x + 24 R_y + 24 R_z)
 2. Slab Sigma_1 = [S_8, S_9] x [0, S_9]^2 : 88 cubes ( 65 I_3 + 23 R_x)
 3. Slab Sigma_2 = [0, S_8] x [S_8, S_9] x [0, S_9]: 78 cubes ( 59 I_3 + 19 R_y)
 4. Slab Sigma_3 = [0, S_8]^2 x [S_8, S_9] : 70 cubes ( 51 I_3 + 19 R_z)
 TOTAL : 820 cubes (687 I_3 + 47 R_x + 43 R_y + 43 R_z)

Independent Dual Verification:
 - Verifier #1: 100% Exact Q(sqrt(2)) rational-pair arithmetic (zero floating-point comparisons)
   checking orthogonality, det=1, all 6,560 vertices in [0, S_9]^3, and all
   C(820, 2) = 335,790 pairs via exact 15-axis Separating Axis Theorem (SAT).
 - Verifier #2: Completely independent 50-digit mpmath (dps=50) 15-axis SAT + vertex containment
   checker reading directly from the exported coordinate file, plus negative mutation test.
"""

import math
import os
import time
from fractions import Fraction
import mpmath as mp


class QSqrt2:
    """Exact element a + b*sqrt(2) in Q(sqrt(2)) with arbitrary-precision Fraction a, b."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(self.a + other.a, self.b + other.b)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(self.a - other.a, self.b - other.b)

    def __rsub__(self, other):
        return QSqrt2(other) - self

    def __neg__(self):
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __rmul__(self, other):
        return self.__mul__(other)

    def sign(self):
        a, b = self.a, self.b
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        diff = a * a - 2 * b * b
        if diff == 0:
            return 0
        if a > 0:
            return 1 if diff > 0 else -1
        return -1 if diff > 0 else 1

    def __abs__(self):
        return self if self.sign() >= 0 else -self

    def __eq__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return self.a == other.a and self.b == other.b

    def __hash__(self):
        return hash((self.a, self.b))

    def __le__(self, other): return (self - other).sign() <= 0
    def __ge__(self, other): return (self - other).sign() >= 0
    def __lt__(self, other): return (self - other).sign() < 0
    def __gt__(self, other): return (self - other).sign() > 0

    def to_float(self):
        return float(self.a) + float(self.b) * math.sqrt(2.0)

    def fmt_exact(self):
        return f"{self.a}+{self.b}*sqrt(2)"

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt(2))"


ZERO = QSqrt2(0, 0)
ONE = QSqrt2(1, 0)
TWO = QSqrt2(2, 0)
HALF = QSqrt2(Fraction(1, 2), 0)
H = QSqrt2(0, Fraction(1, 2))      # sqrt(2)/2
D = QSqrt2(0, Fraction(2, 3))      # 2*sqrt(2)/3
S8 = QSqrt2(8, Fraction(2, 3))     # 8 + 2*sqrt(2)/3
S9 = QSqrt2(9, Fraction(2, 3))     # 9 + 2*sqrt(2)/3

I3 = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE))
RZ = ((H, -H, ZERO), (H, H, ZERO), (ZERO, ZERO, ONE))
P = ((ZERO, ONE, ZERO), (ZERO, ZERO, ONE), (ONE, ZERO, ZERO))


def mat_mul(A, B):
    return tuple(
        tuple(A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j] for j in range(3))
        for i in range(3)
    )


def mat_T(A):
    return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))


def mat_vec(A, v):
    return tuple(A[i][0] * v[0] + A[i][1] * v[1] + A[i][2] * v[2] for i in range(3))


def mat_det(A):
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def mat_col(A, j):
    return (A[0][j], A[1][j], A[2][j])


def vec_sub(u, v):
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def vec_dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def vec_cross(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


P2 = mat_mul(P, P)
RY = mat_mul(mat_mul(P, RZ), mat_T(P))
RX = mat_mul(mat_mul(P2, RZ), mat_T(P2))
ORIENT_NAME = {I3: "I3", RZ: "Rz", RY: "Ry", RX: "Rx"}


INNER_584_AXIS_REPS = [
    ((0, 0, 0), (0, 0, 0)), ((1, 1, 1), (0, 0, 0)), ((2, 2, 2), (0, 0, 0)), ((3, 3, 3), (0, 0, 0)),
    ((0, 0, 1), (0, 0, 0)), ((0, 0, 2), (0, 0, 0)), ((0, 0, 3), (0, 0, 0)), ((0, 0, 4), (0, 0, 0)),
    ((0, 0, 5), (0, 0, 0)), ((0, 0, 6), (0, 0, 0)), ((0, 0, 7), (0, 0, 1)), ((0, 1, 1), (0, 0, 0)),
    ((0, 1, 2), (0, 0, 0)), ((0, 1, 3), (0, 0, 0)), ((0, 1, 4), (0, 0, 0)), ((0, 1, 5), (0, 0, 0)),
    ((0, 1, 6), (0, 0, 0)), ((0, 1, 7), (0, 1, 1)), ((0, 2, 1), (0, 0, 0)), ((0, 2, 2), (0, 0, 0)),
    ((0, 2, 3), (0, 0, 0)), ((0, 2, 4), (0, 0, 0)), ((0, 2, 5), (0, 0, 0)), ((0, 2, 6), (0, 1, 0)),
    ((0, 2, 7), (0, 1, 1)), ((0, 3, 1), (0, 0, 0)), ((0, 3, 2), (0, 0, 0)), ((0, 3, 3), (0, 0, 0)),
    ((0, 3, 4), (0, 0, 1)), ((0, 3, 5), (0, 1, 1)), ((0, 3, 6), (0, 1, 1)), ((0, 3, 7), (0, 1, 1)),
    ((0, 4, 1), (0, 0, 0)), ((0, 4, 2), (0, 0, 0)), ((0, 4, 3), (0, 0, 0)), ((0, 4, 4), (0, 1, 1)),
    ((0, 4, 5), (0, 1, 1)), ((0, 4, 6), (0, 1, 1)), ((0, 4, 7), (0, 1, 1)), ((0, 5, 1), (0, 0, 0)),
    ((0, 5, 2), (0, 1, 0)), ((0, 5, 3), (0, 1, 1)), ((0, 5, 4), (0, 1, 1)), ((0, 5, 5), (0, 1, 1)),
    ((0, 5, 6), (0, 1, 1)), ((0, 5, 7), (0, 1, 1)), ((0, 6, 1), (0, 0, 0)), ((0, 6, 2), (0, 1, 0)),
    ((0, 6, 3), (0, 1, 0)), ((0, 6, 4), (0, 1, 0)), ((0, 6, 5), (0, 1, 0)), ((0, 6, 6), (0, 1, 0)),
    ((0, 6, 7), (0, 1, 1)), ((1, 1, 2), (0, 0, 0)), ((1, 1, 3), (0, 0, 0)), ((1, 1, 4), (0, 0, 0)),
    ((1, 1, 5), (0, 0, 0)), ((1, 1, 6), (0, 0, 0)), ((1, 2, 2), (0, 0, 0)), ((1, 2, 3), (0, 0, 0)),
    ((1, 2, 4), (0, 0, 0)), ((1, 2, 5), (0, 0, 0)), ((1, 2, 6), (0, 1, 0)), ((1, 3, 2), (0, 0, 0)),
    ((1, 3, 3), (0, 0, 0)), ((1, 3, 4), (0, 0, 0)), ((1, 3, 5), (0, 0, 0)), ((1, 3, 6), (0, 1, 1)),
    ((1, 4, 2), (0, 0, 0)), ((1, 4, 3), (0, 0, 1)), ((1, 4, 4), (0, 0, 1)), ((1, 4, 5), (0, 0, 1)),
    ((1, 4, 6), (0, 1, 1)), ((1, 5, 2), (0, 1, 0)), ((1, 5, 3), (0, 1, 0)), ((1, 5, 4), (0, 1, 1)),
    ((1, 5, 5), (0, 1, 1)), ((1, 5, 6), (0, 1, 1)), ((2, 2, 3), (0, 0, 0)), ((2, 2, 4), (0, 0, 0)),
    ((2, 2, 5), (0, 0, 1)), ((2, 3, 3), (0, 0, 0)), ((2, 3, 4), (0, 0, 0)), ((2, 3, 5), (0, 0, 1)),
    ((2, 4, 3), (0, 0, 1)), ((2, 4, 4), (1, 0, 1)), ((2, 4, 5), (1, 0, 1)), ((3, 3, 4), (1, 0, 0)),
]

INNER_584_ROT_REPS = [
    (QSqrt2(1, Fraction(1, 3)), QSqrt2(7, Fraction(1, 2)), HALF),
    (QSqrt2(2, Fraction(1, 3)), QSqrt2(7, Fraction(1, 6)), HALF),
    (QSqrt2(4, Fraction(1, 3)), QSqrt2(4, Fraction(1, 2)), HALF),
    (QSqrt2(5, Fraction(1, 2)), QSqrt2(3, Fraction(1, 3)), HALF),
    (QSqrt2(1, Fraction(1, 3)), QSqrt2(7, Fraction(1, 2)), QSqrt2(Fraction(3, 2), 0)),
    (QSqrt2(2, Fraction(1, 3)), QSqrt2(7, Fraction(1, 6)), QSqrt2(Fraction(3, 2), 0)),
    (QSqrt2(5, Fraction(1, 6)), QSqrt2(3, Fraction(1, 3)), QSqrt2(Fraction(3, 2), 0)),
    (QSqrt2(5, Fraction(1, 2)), QSqrt2(4, Fraction(1, 3)), QSqrt2(Fraction(3, 2), 0)),
    (QSqrt2(5, Fraction(1, 3)), QSqrt2(3, Fraction(1, 6)), QSqrt2(Fraction(5, 2), 0)),
    (QSqrt2(6, Fraction(1, 3)), QSqrt2(3, Fraction(1, 2)), QSqrt2(Fraction(5, 2), 0)),
    (QSqrt2(5, Fraction(1, 3)), QSqrt2(3, Fraction(1, 6)), QSqrt2(Fraction(7, 2), 0)),
    (QSqrt2(6, Fraction(1, 3)), QSqrt2(3, Fraction(1, 2)), QSqrt2(Fraction(7, 2), 0)),
]


def generate_orbit_s8(center, rot_mat):
    S8_VEC = (S8, S8, S8)
    members = []
    seen = set()
    for M_mat in (I3, P, P2):
        c1 = mat_vec(M_mat, center)
        R1 = mat_mul(mat_mul(M_mat, rot_mat), mat_T(M_mat))
        for c in (c1, vec_sub(S8_VEC, c1)):
            if c not in seen:
                seen.add(c)
                members.append((c, R1))
    return members


def build_2d_exact_45_slab(W, H_dim, L0_int, br_count):
    L0 = QSqrt2(L0_int, 0)
    L1 = L0 + QSqrt2(0, 2)
    squares = []

    w_int = int(W.a)
    h_int = int(H_dim.a)
    for i in range(w_int):
        for j in range(h_int):
            if QSqrt2(i + j + 2, 0) <= L0:
                squares.append((QSqrt2(Fraction(2 * i + 1, 2), 0), QSqrt2(Fraction(2 * j + 1, 2), 0), False))

    for i in range(w_int):
        for j in range(h_int):
            x_min = W - QSqrt2(i + 1, 0)
            y_min = H_dim - QSqrt2(j + 1, 0)
            if x_min + y_min >= L1:
                squares.append((W - QSqrt2(Fraction(2 * i + 1, 2), 0), H_dim - QSqrt2(Fraction(2 * j + 1, 2), 0), False))

    br_boxes = []
    for k in range(br_count):
        bx = W - QSqrt2(k + 1, 0)
        by = ZERO
        br_boxes.append((bx, by))
        squares.append((bx + HALF, HALF, False))

    for r_idx, Lr in [(0, L0 + H), (1, L0 + QSqrt2(0, Fraction(3, 2)))]:
        cand_lo = Lr - H_dim + H
        x_lo = H if H >= cand_lo else cand_lo
        cand_hi = Lr - H
        x_hi = (W - H) if (W - H) <= cand_hi else cand_hi
        for bx, by in br_boxes:
            if (bx + by) < (Lr + H) and (bx + by + TWO) > (Lr - H):
                r1 = bx - H
                r2 = Lr - (by + ONE) - H
                r3 = HALF * (Lr - H + bx - (by + ONE))
                req_x = r1
                if r2 > req_x:
                    req_x = r2
                if r3 > req_x:
                    req_x = r3
                if req_x < x_hi:
                    x_hi = req_x
        x = x_lo
        while x <= x_hi:
            squares.append((x, Lr - x, True))
            x = x + H

    return squares


def build_all_820_cubes():
    cubes = []
    for (i, j, k), (sx, sy, sz) in INNER_584_AXIS_REPS:
        c = (
            QSqrt2(Fraction(2 * i + 1, 2), Fraction(2, 3) * sx),
            QSqrt2(Fraction(2 * j + 1, 2), Fraction(2, 3) * sy),
            QSqrt2(Fraction(2 * k + 1, 2), Fraction(2, 3) * sz),
        )
        for mc, mR in generate_orbit_s8(c, I3):
            cubes.append((mc, mR, "inner584"))
    for rep_c in INNER_584_ROT_REPS:
        for mc, mR in generate_orbit_s8(rep_c, RZ):
            cubes.append((mc, mR, "inner584"))

    slab_c = S9 - HALF
    s1 = build_2d_exact_45_slab(S9, S9, L0_int=8, br_count=1)
    assert len(s1) == 88
    for u, v, is_rot in s1:
        cubes.append(((slab_c, u, v), RX if is_rot else I3, "sigma1"))

    s2 = build_2d_exact_45_slab(S8, S9, L0_int=7, br_count=2)
    assert len(s2) == 78
    for u, v, is_rot in s2:
        cubes.append(((u, slab_c, v), RY if is_rot else I3, "sigma2"))

    s3 = build_2d_exact_45_slab(S8, S8, L0_int=7, br_count=2)
    assert len(s3) == 70
    for u, v, is_rot in s3:
        cubes.append(((u, v, slab_c), RZ if is_rot else I3, "sigma3"))

    return cubes


def export_coordinates(cubes, filename):
    with open(filename, "w", encoding="utf-8") as f:
        f.write("# Exact Q(sqrt(2)) Packing of N = 820 Unit Cubes in [0, 9 + 2*sqrt(2)/3]^3\n")
        f.write("# Author: Shlok Bendkule (l4rp7) | ORCID: 0009-0004-8376-4387 | Date: December 4, 2026\n")
        f.write("# Exact side length: s = 9 + 2*sqrt(2)/3 = 9.942809041582063418...\n")
        f.write("# Decomposition: 584 (inner [0, 8+2sqrt(2)/3]^3) + 88 (Sigma_1) + 78 (Sigma_2) + 70 (Sigma_3) = 820\n")
        f.write("# Format: index region orient cx_exact cy_exact cz_exact cx_float cy_float cz_float\n")
        for idx, (c, R, reg) in enumerate(cubes):
            oname = ORIENT_NAME[R]
            f.write(
                f"{idx} {reg} {oname} "
                f"{c[0].fmt_exact()} {c[1].fmt_exact()} {c[2].fmt_exact()} "
                f"{c[0].to_float():.17g} {c[1].to_float():.17g} {c[2].to_float():.17g}\n"
            )
    return filename


def build_sat_axis_table(orientations):
    table = {}
    for R1 in orientations:
        cols1 = [mat_col(R1, i) for i in range(3)]
        for R2 in orientations:
            if R1 == I3 and R2 == I3:
                continue
            cols2 = [mat_col(R2, i) for i in range(3)]
            axes = cols1 + cols2
            for u in cols1:
                for v in cols2:
                    cr = vec_cross(u, v)
                    if cr != (ZERO, ZERO, ZERO):
                        axes.append(cr)
            entries = []
            seen = set()
            for a in axes:
                if a in seen:
                    continue
                seen.add(a)
                r1 = HALF * (abs(vec_dot(cols1[0], a)) + abs(vec_dot(cols1[1], a)) + abs(vec_dot(cols1[2], a)))
                r2 = HALF * (abs(vec_dot(cols2[0], a)) + abs(vec_dot(cols2[1], a)) + abs(vec_dot(cols2[2], a)))
                entries.append((a, r1 + r2))
            table[(R1, R2)] = entries
    return table


def sat_exact_pair(c1, R1, c2, R2, sat_table):
    dx = c2[0] - c1[0]
    dy = c2[1] - c1[1]
    dz = c2[2] - c1[2]
    if R1 == I3 and R2 == I3:
        for d in (dx, dy, dz):
            gap = abs(d) - ONE
            if gap.sign() >= 0:
                return True, gap
        return False, None
    diff = (dx, dy, dz)
    for a, r_sum in sat_table[(R1, R2)]:
        gap = abs(vec_dot(diff, a)) - r_sum
        if gap.sign() >= 0:
            return True, gap
    return False, None


def run_verifier_1_exact_qsqrt2(cubes):
    print("=== VERIFIER #1: EXACT Q(sqrt(2)) RATIONAL-PAIR 15-AXIS SAT ===")
    t0 = time.time()
    n = len(cubes)
    assert n == 820
    assert len({c for c, _, _ in cubes}) == 820

    for idx, (_, R, _) in enumerate(cubes):
        assert mat_mul(mat_T(R), R) == I3
        assert mat_det(R) == ONE
    print(f" [PASS] All {n} rotation matrices satisfy R^T R = I_3 and det(R) = 1 exactly in Q(sqrt(2)).")

    v_cnt = 0
    for idx, (c, R, _) in enumerate(cubes):
        cols = [mat_col(R, j) for j in range(3)]
        for sx in (-HALF, HALF):
            for sy in (-HALF, HALF):
                for sz in (-HALF, HALF):
                    for d in range(3):
                        coord = c[d] + sx * cols[0][d] + sy * cols[1][d] + sz * cols[2][d]
                        assert coord >= ZERO and coord <= S9, f"Cube {idx} vertex outside [0, S9]^3"
                    v_cnt += 1
    print(f" [PASS] All {v_cnt:,} vertices lie in [0, 9 + 2*sqrt(2)/3]^3 exactly in Q(sqrt(2)).")

    sat_table = build_sat_axis_table([I3, RZ, RY, RX])
    total_pairs = n * (n - 1) // 2
    overlaps = 0
    contacts = 0
    for i in range(n):
        c1, R1, _ = cubes[i]
        for j in range(i + 1, n):
            c2, R2, _ = cubes[j]
            ok, gap = sat_exact_pair(c1, R1, c2, R2, sat_table)
            if not ok:
                overlaps += 1
            elif gap == ZERO:
                contacts += 1
    assert overlaps == 0, f"Found {overlaps} overlaps!"
    print(
        f" [PASS] All {total_pairs:,} pairs verified in exact Q(sqrt(2)): 0 overlaps "
        f"({contacts:,} exact contacts) in {time.time() - t0:.2f}s."
    )


def parse_exact_expr_to_mpf(expr):
    a_str, rest = expr.split("+", 1)
    b_str = rest.replace("*sqrt(2)", "")
    fa = Fraction(a_str)
    fb = Fraction(b_str)
    return (mp.mpf(fa.numerator) / mp.mpf(fa.denominator)) + (
        mp.mpf(fb.numerator) / mp.mpf(fb.denominator)
    ) * mp.sqrt(2)


def run_verifier_2_mpmath_50digit(filename):
    print("\n=== VERIFIER #2: INDEPENDENT 50-DIGIT MPMATH 15-AXIS SAT (FROM EXPORTED FILE) ===")
    t0 = time.time()
    mp.mp.dps = 50
    s_mp = mp.mpf(9) + mp.mpf(2) * mp.sqrt(2) / mp.mpf(3)
    h_mp = mp.sqrt(2) / mp.mpf(2)
    z_mp = mp.mpf(0)
    o_mp = mp.mpf(1)
    half_mp = mp.mpf("0.5")

    or_cols_mp = {
        "I3": ((o_mp, z_mp, z_mp), (z_mp, o_mp, z_mp), (z_mp, z_mp, o_mp)),
        "Rz": ((h_mp, h_mp, z_mp), (-h_mp, h_mp, z_mp), (z_mp, z_mp, o_mp)),
        "Ry": ((h_mp, z_mp, h_mp), (h_mp, z_mp, -h_mp), (z_mp, o_mp, z_mp)),
        "Rx": ((z_mp, h_mp, h_mp), (z_mp, -h_mp, h_mp), (o_mp, z_mp, z_mp)),
    }

    parsed = []
    with open(filename, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            oname = parts[2]
            cx = parse_exact_expr_to_mpf(parts[3])
            cy = parse_exact_expr_to_mpf(parts[4])
            cz = parse_exact_expr_to_mpf(parts[5])
            parsed.append(((cx, cy, cz), oname))

    n = len(parsed)
    assert n == 820

    min_margin = mp.mpf("1e9")
    for idx, (c, oname) in enumerate(parsed):
        cols = or_cols_mp[oname]
        for d in range(3):
            hd = half_mp * (abs(cols[0][d]) + abs(cols[1][d]) + abs(cols[2][d]))
            m_lo = c[d] - hd
            m_hi = s_mp - (c[d] + hd)
            if m_lo < min_margin:
                min_margin = m_lo
            if m_hi < min_margin:
                min_margin = m_hi
            assert m_lo >= -mp.mpf("1e-45") and m_hi >= -mp.mpf("1e-45")
    print(f" [PASS] All 6,560 vertices inside [0, s]^3 at 50-digit precision (min boundary margin = {mp.nstr(min_margin, 8)}).")

    def mp_dot(u, v): return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
    def mp_cross(u, v): return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
    def mp_norm(u): return mp.sqrt(mp_dot(u, u))

    sat_mp = {}
    for o1, c1 in or_cols_mp.items():
        for o2, c2 in or_cols_mp.items():
            axes = list(c1) + list(c2)
            for u in c1:
                for v in c2:
                    cr = mp_cross(u, v)
                    nm = mp_norm(cr)
                    if nm > mp.mpf("1e-30"):
                        axes.append((cr[0] / nm, cr[1] / nm, cr[2] / nm))
            entries = []
            for a in axes:
                r1 = half_mp * (abs(mp_dot(c1[0], a)) + abs(mp_dot(c1[1], a)) + abs(mp_dot(c1[2], a)))
                r2 = half_mp * (abs(mp_dot(c2[0], a)) + abs(mp_dot(c2[1], a)) + abs(mp_dot(c2[2], a)))
                entries.append((a, r1 + r2))
            sat_mp[(o1, o2)] = entries

    flts = [(float(c[0]), float(c[1]), float(c[2])) for c, _ in parsed]
    min_sep = mp.mpf("1e9")
    checked_close = 0
    for i in range(n):
        c1, o1 = parsed[i]
        f1 = flts[i]
        for j in range(i + 1, n):
            f2 = flts[j]
            if abs(f1[0] - f2[0]) > 1.75 or abs(f1[1] - f2[1]) > 1.75 or abs(f1[2] - f2[2]) > 1.75:
                continue
            checked_close += 1
            c2, o2 = parsed[j]
            diff = (c2[0] - c1[0], c2[1] - c1[1], c2[2] - c1[2])
            best_gap = mp.mpf("-1e9")
            for a, rsum in sat_mp[(o1, o2)]:
                g = abs(mp_dot(diff, a)) - rsum
                if g > best_gap:
                    best_gap = g
            if best_gap < min_sep:
                min_sep = best_gap
            assert best_gap >= -mp.mpf("1e-45"), f"Overlap between {i} and {j}: gap={best_gap}"
    print(
        f" [PASS] All {n * (n - 1) // 2:,} pairs verified at 50-digit precision "
        f"({checked_close:,} close pairs evaluated, min_sep = {mp.nstr(min_sep, 8)}) in {time.time() - t0:.2f}s."
    )

    # Negative mutation test
    c0, o0 = parsed[0]
    mut_c0 = (c0[0] + mp.mpf("1e-12"), c0[1], c0[2])
    detected = False
    for j in range(1, n):
        cj, oj = parsed[j]
        diff = (cj[0] - mut_c0[0], cj[1] - mut_c0[1], cj[2] - mut_c0[2])
        best_gap = max(abs(mp_dot(diff, a)) - rsum for a, rsum in sat_mp[(o0, oj)])
        if best_gap < -mp.mpf("1e-15"):
            detected = True
            break
    assert detected, "Negative mutation test failed!"
    print(" [PASS] Negative mutation test: injected 1e-12 penetration cleanly detected.")


if __name__ == "__main__":
    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_file = os.path.join(out_dir, "cubes_s9_plus_2sqrt2_over_3_n820.txt")
    cubes = build_all_820_cubes()
    reg_counts = {}
    or_counts = {}
    for _, R, reg in cubes:
        reg_counts[reg] = reg_counts.get(reg, 0) + 1
        on = ORIENT_NAME[R]
        or_counts[on] = or_counts.get(on, 0) + 1
    print(f"Side length s = 9 + 2*sqrt(2)/3 = {S9.to_float():.15f}")
    print(f"Total cubes: {len(cubes)} | Regions: {reg_counts} | Orientations: {or_counts}")
    fname = export_coordinates(cubes, out_file)
    print(f"Exported exact coordinates to {fname}\n")
    run_verifier_1_exact_qsqrt2(cubes)
    run_verifier_2_mpmath_50digit(fname)
    print("\nALL DUAL INDEPENDENT EXACT VERIFICATIONS PASSED (0 OVERLAPS, 100% INSIDE [0, 9+2*sqrt(2)/3]^3).")
