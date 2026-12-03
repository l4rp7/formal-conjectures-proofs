#!/usr/bin/env python3
"""
Exact algebraic verification in Q(sqrt(2)) of Shlok Bendkule's n = 36
Cubes-in-Cubes packing in a cube of side s = 3 + 2*sqrt(2)/3 ≈ 3.942809041582 < 4.

Decomposition (36 unit cubes total):
  - 24 axis-aligned cubes (orientation I_3)
  - 12 rotated 45-degree cubes (5 R_x, 5 R_y, 2 R_z)

Verifies with 100% exact Q(sqrt(2)) arithmetic (zero floating-point comparisons):
  1. Exactly 36 distinct unit cubes.
  2. Exact orthogonality R_i^T R_i = I_3 and det(R_i) = 1 for all 36 cubes.
  3. All 288 vertices lie in [0, s]^3 in exact Q(sqrt(2)).
  4. All C(36, 2) = 630 pairs have exact Separating Axis Theorem (SAT) gap >= 0 (0 overlaps).
"""

import math
import time
from fractions import Fraction


class QSqrt2:
    """Exact element a + b*sqrt(2) in Q(sqrt(2)) with rational a, b."""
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
        """Exact sign (-1, 0, +1) without floating-point approximation."""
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

    def __le__(self, other):
        return (self - other).sign() <= 0

    def __ge__(self, other):
        return (self - other).sign() >= 0

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __gt__(self, other):
        return (self - other).sign() > 0

    def to_float(self):
        return float(self.a) + float(self.b) * math.sqrt(2.0)

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt(2))"


ZERO = QSqrt2(0, 0)
ONE = QSqrt2(1, 0)
HALF = QSqrt2(Fraction(1, 2), 0)
H = QSqrt2(0, Fraction(1, 2))          # sqrt(2)/2
S = QSqrt2(3, Fraction(2, 3))          # 3 + 2*sqrt(2)/3

I3 = (
    (ONE, ZERO, ZERO),
    (ZERO, ONE, ZERO),
    (ZERO, ZERO, ONE),
)
RZ = (
    (H, -H, ZERO),
    (H, H, ZERO),
    (ZERO, ZERO, ONE),
)
P = (
    (ZERO, ONE, ZERO),
    (ZERO, ZERO, ONE),
    (ONE, ZERO, ZERO),
)


def mat_mul(A, B):
    return tuple(
        tuple(
            A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]
            for j in range(3)
        )
        for i in range(3)
    )


def mat_T(A):
    return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))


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

ROT_MAP = {
    "A": I3,
    "Tx": RX,
    "Ty": RY,
    "Tz": RZ,
}

Q = QSqrt2
F = Fraction

# 36 exact cubes: (orientation_label, (cx, cy, cz))
PACKING_36 = [
    ("A",  (Q(F(1, 2), 0),         Q(F(1, 2), 0),         Q(F(1, 2), 0))),          # 1
    ("A",  (Q(F(1, 2), 0),         Q(F(1, 2), 0),         Q(F(3, 2), F(2, 3)))),    # 2
    ("A",  (Q(F(1, 2), 0),         Q(F(3, 2), F(2, 3)),   Q(F(1, 2), 0))),          # 3
    ("A",  (Q(F(1, 2), 0),         Q(F(3, 2), F(2, 3)),   Q(F(3, 2), F(2, 3)))),    # 4
    ("A",  (Q(F(3, 2), F(2, 3)),   Q(F(1, 2), 0),         Q(F(1, 2), 0))),          # 5
    ("A",  (Q(F(3, 2), F(2, 3)),   Q(F(1, 2), 0),         Q(F(3, 2), F(2, 3)))),    # 6
    ("A",  (Q(F(3, 2), F(2, 3)),   Q(F(3, 2), F(2, 3)),   Q(F(1, 2), 0))),          # 7
    ("A",  (Q(F(3, 2), F(2, 3)),   Q(F(3, 2), F(2, 3)),   Q(F(3, 2), F(2, 3)))),    # 8
    ("Tx", (Q(F(3, 2), F(2, 3)),   Q(1, F(1, 6)),         Q(1, F(1, 3)))),          # 9
    ("Tx", (Q(F(1, 2), 0),         Q(1, F(1, 6)),         Q(1, F(1, 3)))),          # 10
    ("Ty", (Q(1, F(1, 3)),         Q(F(3, 2), F(2, 3)),   Q(1, F(1, 6)))),          # 11
    ("Tz", (Q(1, F(1, 3)),         Q(1, F(1, 2)),         Q(F(3, 2), F(2, 3)))),    # 12
    ("A",  (Q(F(5, 2), F(2, 3)),   Q(F(1, 2), 0),         Q(F(1, 2), 0))),          # 13
    ("A",  (Q(F(5, 2), F(2, 3)),   Q(F(3, 2), 0),         Q(F(1, 2), 0))),          # 14
    ("A",  (Q(F(5, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)),   Q(F(1, 2), 0))),          # 15
    ("A",  (Q(F(5, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)),   Q(F(3, 2), 0))),          # 16
    ("A",  (Q(F(5, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)))),    # 17
    ("A",  (Q(F(5, 2), F(2, 3)),   Q(F(3, 2), 0),         Q(F(5, 2), F(2, 3)))),    # 18
    ("A",  (Q(F(5, 2), F(2, 3)),   Q(F(1, 2), 0),         Q(F(5, 2), F(2, 3)))),    # 19
    ("A",  (Q(F(5, 2), F(2, 3)),   Q(F(1, 2), 0),         Q(F(3, 2), 0))),          # 20
    ("Tx", (Q(F(5, 2), F(2, 3)),   Q(F(3, 2), 0),         Q(F(3, 2), F(1, 2)))),    # 21
    ("Tx", (Q(F(5, 2), F(2, 3)),   Q(F(3, 2), F(1, 2)),   Q(F(3, 2), 0))),          # 22
    ("Tx", (Q(F(5, 2), F(2, 3)),   Q(F(3, 2), F(3, 4)),   Q(F(3, 2), F(3, 4)))),    # 23
    ("A",  (Q(F(1, 2), 0),         Q(F(5, 2), F(2, 3)),   Q(F(1, 2), 0))),          # 24
    ("A",  (Q(F(3, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)),   Q(F(1, 2), 0))),          # 25
    ("A",  (Q(F(1, 2), 0),         Q(F(5, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)))),    # 26
    ("A",  (Q(F(3, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)))),    # 27
    ("Ty", (Q(1, F(5, 6)),         Q(F(5, 2), F(2, 3)),   Q(F(3, 2), F(1, 3)))),    # 28
    ("Ty", (Q(1, F(-1, 6)),        Q(F(5, 2), F(2, 3)),   Q(F(3, 2), F(1, 3)))),    # 29
    ("Ty", (Q(1, F(1, 3)),         Q(F(5, 2), F(2, 3)),   Q(F(3, 2), F(5, 6)))),    # 30
    ("Ty", (Q(1, F(1, 3)),         Q(F(5, 2), F(2, 3)),   Q(F(3, 2), F(-1, 6)))),   # 31
    ("A",  (Q(F(1, 2), 0),         Q(F(1, 2), 0),         Q(F(5, 2), F(2, 3)))),    # 32
    ("A",  (Q(F(3, 2), F(2, 3)),   Q(F(1, 2), 0),         Q(F(5, 2), F(2, 3)))),    # 33
    ("A",  (Q(F(1, 2), 0),         Q(F(3, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)))),    # 34
    ("A",  (Q(F(3, 2), F(2, 3)),   Q(F(3, 2), F(2, 3)),   Q(F(5, 2), F(2, 3)))),    # 35
    ("Tz", (Q(1, F(1, 3)),         Q(1, F(1, 3)),         Q(F(5, 2), F(2, 3)))),    # 36
]


def build_cubes():
    return [(c, ROT_MAP[lbl], lbl) for lbl, c in PACKING_36]


def sat_has_nonnegative_gap(c1, R1, c2, R2):
    """
    Exact SAT separation test in Q(sqrt(2)) for two unit cubes.
    Checks all 15 separating axes (3 face normals of A, 3 of B, 9 edge-edge cross products).
    Scaling any non-zero axis by ||a|| > 0 preserves the exact sign of |diff . a| - (r1 + r2).
    """
    diff = vec_sub(c2, c1)

    if R1 == I3 and R2 == I3:
        for idx in range(3):
            gap = abs(diff[idx]) - ONE
            if gap.sign() >= 0:
                return True, gap
        return False, None

    cols1 = [mat_col(R1, i) for i in range(3)]
    cols2 = [mat_col(R2, i) for i in range(3)]
    axes = cols1 + cols2
    for u in cols1:
        for v in cols2:
            cr = vec_cross(u, v)
            if cr != (ZERO, ZERO, ZERO):
                axes.append(cr)

    for a in axes:
        dist = abs(vec_dot(diff, a))
        r1 = HALF * (abs(vec_dot(cols1[0], a)) + abs(vec_dot(cols1[1], a)) + abs(vec_dot(cols1[2], a)))
        r2 = HALF * (abs(vec_dot(cols2[0], a)) + abs(vec_dot(cols2[1], a)) + abs(vec_dot(cols2[2], a)))
        gap = dist - r1 - r2
        if gap.sign() >= 0:
            return True, gap
    return False, None


def verify():
    t0 = time.time()
    cubes = build_cubes()
    n = len(cubes)
    n_a = sum(1 for _, _, lbl in cubes if lbl == "A")
    n_tx = sum(1 for _, _, lbl in cubes if lbl == "Tx")
    n_ty = sum(1 for _, _, lbl in cubes if lbl == "Ty")
    n_tz = sum(1 for _, _, lbl in cubes if lbl == "Tz")
    print(f"Side length s = 3 + 2*sqrt(2)/3 = {S.to_float():.12f} (< 4)")
    print(f"Total cubes: {n} ({n_a} axis-aligned + {n_tx + n_ty + n_tz} rotated: {n_tx} Rx, {n_ty} Ry, {n_tz} Rz)")
    assert n == 36, f"Expected 36 cubes, got {n}"
    assert len({c for c, _, _ in cubes}) == 36, "Duplicate cube centers found!"

    # 1. Orthogonality & determinant check
    for idx, (c, Rmat, _) in enumerate(cubes):
        assert mat_mul(mat_T(Rmat), Rmat) == I3, f"Cube {idx} not orthogonal"
        assert mat_det(Rmat) == ONE, f"Cube {idx} det != 1"
    print(f"[PASS] All {n} rotation matrices satisfy R^T R = I_3 and det(R) = 1 exactly in Q(sqrt(2)).")

    # 2. Containment check for all 8*N vertices
    vertex_count = 0
    for idx, (c, Rmat, _) in enumerate(cubes):
        cols = [mat_col(Rmat, j) for j in range(3)]
        for sx in (-HALF, HALF):
            for sy in (-HALF, HALF):
                for sz in (-HALF, HALF):
                    v = (
                        c[0] + sx * cols[0][0] + sy * cols[1][0] + sz * cols[2][0],
                        c[1] + sx * cols[0][1] + sy * cols[1][1] + sz * cols[2][1],
                        c[2] + sx * cols[0][2] + sy * cols[1][2] + sz * cols[2][2],
                    )
                    for coord in v:
                        assert coord >= ZERO and coord <= S, f"Cube {idx} vertex {v} outside [0, s]^3"
                    vertex_count += 1
    print(f"[PASS] All {vertex_count:,} vertices lie in [0, s]^3 exactly in Q(sqrt(2)).")

    # 3. Pairwise SAT non-overlap check across all C(36, 2) = 630 pairs
    total_pairs = n * (n - 1) // 2
    overlaps = 0
    touching_pairs = 0
    for i in range(n):
        c1, R1, _ = cubes[i]
        for j in range(i + 1, n):
            c2, R2, _ = cubes[j]
            ok, gap = sat_has_nonnegative_gap(c1, R1, c2, R2)
            if not ok:
                overlaps += 1
                print(f"[FAIL] Overlap between cubes {i} and {j}!")
            elif gap == ZERO:
                touching_pairs += 1

    assert overlaps == 0, f"Found {overlaps} overlapping pairs!"
    elapsed = time.time() - t0
    print(f"[PASS] All {total_pairs:,} pairs verified by exact Q(sqrt(2)) SAT: 0 overlaps ({touching_pairs:,} exact face/edge contacts).")
    print(f"Verification complete in {elapsed:.2f}s.")


if __name__ == "__main__":
    verify()
