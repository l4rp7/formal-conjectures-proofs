#!/usr/bin/env python3
"""
Exact algebraic verification in Q(sqrt(2)) of Shlok Bendkule's n = 156
Cubes-in-Cubes packing in a cube of side s = 5 + 2*sqrt(2)/3 ≈ 5.942809041582 < 6.

Improves upon both Erich Friedman's 149-cube packing and the prior 155-cube
record in the exact same side length s = 5 + 2*sqrt(2)/3, establishing a new
world record for n = 156 (< 6).

Decomposition (156 unit cubes total):
  - 119 axis-aligned cubes (orientation I_3)
  -  37 rotated 45-degree cubes (14 R_x, 13 R_y, 10 R_z)

Each 6-tuple (a0, b0, a1, b1, a2, b2) encodes the exact center:
  (a0/2 + b0*sqrt(2)/6, a1/2 + b1*sqrt(2)/6, a2/2 + b2*sqrt(2)/6)

Verifies with 100% exact Q(sqrt(2)) arithmetic (zero floating-point comparisons):
  1. Exactly 156 distinct unit cubes.
  2. Exact orthogonality R_i^T R_i = I_3 and det(R_i) = 1 for all 156 cubes.
  3. All 1,248 vertices lie in [0, s]^3 in exact Q(sqrt(2)).
  4. All C(156, 2) = 12,090 pairs have exact Separating Axis Theorem (SAT) gap >= 0 (0 overlaps).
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
S = QSqrt2(5, Fraction(2, 3))          # 5 + 2*sqrt(2)/3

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
    "I3": I3,
    "RX": RX,
    "RY": RY,
    "RZ": RZ,
}

PACKING_156 = {
    "I3": [
        (1, 0, 1, 0, 1, 0), (1, 0, 1, 0, 3, 0), (1, 0, 1, 0, 5, 0), (1, 0, 1, 0, 7, 0),
        (1, 0, 1, 0, 9, 4), (1, 0, 3, 0, 1, 0), (1, 0, 3, 0, 3, 0), (1, 0, 3, 0, 5, 2),
        (1, 0, 3, 0, 9, 4), (1, 0, 5, 0, 1, 0), (1, 0, 5, 0, 3, 0), (1, 0, 5, 0, 5, 0),
        (1, 0, 5, 0, 9, 4), (1, 0, 5, 4, 7, 4), (1, 0, 7, 0, 1, 0), (1, 0, 7, 0, 3, 0),
        (1, 0, 7, 0, 9, 4), (1, 0, 7, 4, 7, 4), (1, 0, 9, 4, 1, 0), (1, 0, 9, 4, 3, 4),
        (1, 0, 9, 4, 5, 4), (1, 0, 9, 4, 7, 4), (1, 0, 9, 4, 9, 4), (3, 0, 1, 0, 1, 0),
        (3, 0, 1, 0, 3, 0), (3, 0, 1, 0, 5, 0), (3, 0, 1, 0, 7, 0), (3, 0, 3, 0, 1, 0),
        (3, 0, 3, 0, 3, 0), (3, 0, 3, 0, 5, 0), (3, 0, 3, 0, 7, 0), (3, 0, 3, 0, 9, 4),
        (3, 0, 5, 0, 1, 0), (3, 0, 5, 0, 3, 0), (3, 0, 5, 4, 5, 0), (3, 0, 5, 4, 7, 4),
        (3, 0, 7, 0, 3, 0), (3, 0, 7, 4, 5, 0), (3, 0, 9, 4, 1, 0), (3, 0, 9, 4, 3, 0),
        (3, 0, 9, 4, 5, 0), (3, 0, 9, 4, 7, 4), (3, 2, 9, 4, 9, 4), (3, 4, 1, 0, 9, 4),
        (3, 4, 7, 0, 1, 0), (3, 4, 7, 4, 7, 4), (3, 4, 7, 4, 9, 4), (5, 0, 1, 0, 1, 0),
        (5, 0, 1, 0, 3, 0), (5, 0, 1, 0, 5, 0), (5, 0, 3, 0, 1, 0), (5, 0, 3, 0, 5, 0),
        (5, 0, 3, 0, 7, 4), (5, 0, 3, 0, 9, 4), (5, 0, 3, 4, 3, 0), (5, 0, 5, 0, 1, 0),
        (5, 0, 9, 4, 1, 0), (5, 2, 5, 0, 7, 4), (5, 2, 5, 4, 3, 0), (5, 2, 9, 4, 7, 4),
        (5, 2, 9, 4, 9, 4), (5, 4, 1, 0, 9, 4), (5, 4, 5, 4, 5, 0), (5, 4, 5, 4, 9, 4),
        (5, 4, 7, 4, 1, 0), (5, 4, 7, 4, 3, 0), (5, 4, 7, 4, 5, 0), (5, 4, 7, 4, 7, 4),
        (5, 4, 7, 4, 9, 4), (5, 4, 9, 4, 5, 4), (7, 0, 1, 0, 1, 0), (7, 0, 3, 0, 1, 0),
        (7, 0, 3, 0, 5, 0), (7, 0, 5, 4, 1, 0), (7, 0, 9, 4, 1, 0), (7, 2, 1, 0, 7, 4),
        (7, 2, 5, 0, 7, 4), (7, 2, 9, 4, 7, 4), (7, 2, 9, 4, 9, 4), (7, 4, 1, 0, 5, 4),
        (7, 4, 1, 0, 9, 4), (7, 4, 3, 0, 3, 0), (7, 4, 3, 0, 7, 4), (7, 4, 3, 0, 9, 4),
        (7, 4, 5, 0, 5, 0), (7, 4, 5, 2, 9, 4), (7, 4, 5, 4, 3, 0), (7, 4, 7, 4, 1, 0),
        (7, 4, 7, 4, 3, 0), (7, 4, 7, 4, 5, 0), (7, 4, 7, 4, 7, 0), (7, 4, 7, 4, 9, 4),
        (7, 4, 9, 4, 3, 4), (7, 4, 9, 4, 5, 4), (9, 2, 9, 4, 9, 4), (9, 4, 1, 0, 1, 0),
        (9, 4, 1, 0, 3, 0), (9, 4, 1, 0, 5, 0), (9, 4, 1, 0, 7, 0), (9, 4, 1, 0, 9, 4),
        (9, 4, 3, 0, 3, 0), (9, 4, 3, 0, 5, 0), (9, 4, 3, 4, 1, 0), (9, 4, 3, 4, 7, 4),
        (9, 4, 3, 4, 9, 4), (9, 4, 5, 0, 3, 0), (9, 4, 5, 0, 5, 4), (9, 4, 5, 4, 1, 0),
        (9, 4, 5, 4, 7, 4), (9, 4, 5, 4, 9, 4), (9, 4, 7, 0, 5, 4), (9, 4, 7, 4, 1, 0),
        (9, 4, 7, 4, 3, 0), (9, 4, 7, 4, 7, 4), (9, 4, 7, 4, 9, 4), (9, 4, 9, 4, 1, 0),
        (9, 4, 9, 4, 3, 2), (9, 4, 9, 4, 5, 4), (9, 4, 9, 4, 7, 4),
    ],
    "RX": [
        (1, 0, 2, 2, 8, 1), (1, 0, 4, 2, 6, 3), (1, 0, 6, 2, 6, 1), (1, 0, 8, 1, 4, 2),
        (1, 0, 8, 3, 2, 2), (3, 0, 4, 1, 8, 2), (3, 0, 4, 3, 6, 2), (5, 0, 4, 2, 6, 1),
        (5, 4, 6, 2, 6, 3), (7, 4, 6, 1, 6, 2), (7, 4, 6, 3, 8, 2), (9, 4, 2, 1, 8, 2),
        (9, 4, 6, 2, 4, 1), (9, 4, 8, 2, 4, 3),
    ],
    "RY": [
        (2, 2, 1, 0, 8, 3), (2, 2, 7, 4, 6, 3), (4, 1, 9, 4, 6, 2), (4, 2, 1, 0, 8, 1),
        (4, 2, 7, 4, 6, 1), (4, 3, 9, 4, 4, 2), (6, 1, 1, 0, 6, 2), (6, 2, 3, 0, 6, 3),
        (6, 2, 9, 4, 2, 3), (6, 3, 1, 0, 4, 2), (8, 1, 1, 0, 2, 2), (8, 2, 3, 0, 6, 1),
        (8, 2, 9, 4, 2, 1),
    ],
    "RZ": [
        (2, 1, 8, 2, 9, 4), (2, 2, 8, 1, 1, 0), (2, 3, 6, 2, 9, 4), (4, 1, 8, 2, 3, 0),
        (4, 2, 4, 3, 9, 4), (6, 1, 2, 2, 3, 0), (6, 2, 4, 1, 9, 4), (6, 3, 4, 2, 3, 0),
        (8, 1, 4, 2, 1, 0), (8, 3, 2, 2, 1, 0),
    ],
}


def build_cubes():
    cubes = []
    for label in ("I3", "RX", "RY", "RZ"):
        Rmat = ROT_MAP[label]
        for a0, b0, a1, b1, a2, b2 in PACKING_156[label]:
            c = (
                QSqrt2(Fraction(a0, 2), Fraction(b0, 6)),
                QSqrt2(Fraction(a1, 2), Fraction(b1, 6)),
                QSqrt2(Fraction(a2, 2), Fraction(b2, 6)),
            )
            cubes.append((c, Rmat, label))
    return cubes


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
    n_i3 = sum(1 for _, _, lbl in cubes if lbl == "I3")
    n_rx = sum(1 for _, _, lbl in cubes if lbl == "RX")
    n_ry = sum(1 for _, _, lbl in cubes if lbl == "RY")
    n_rz = sum(1 for _, _, lbl in cubes if lbl == "RZ")
    print(f"Side length s = 5 + 2*sqrt(2)/3 = {S.to_float():.12f} (< 6)")
    print(f"Total cubes: {n} ({n_i3} axis-aligned + {n_rx + n_ry + n_rz} rotated: {n_rx} Rx, {n_ry} Ry, {n_rz} Rz)")
    assert n == 156, f"Expected 156 cubes, got {n}"
    assert len({c for c, _, _ in cubes}) == 156, "Duplicate cube centers found!"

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

    # 3. Pairwise SAT non-overlap check across all C(156, 2) = 12,090 pairs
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
