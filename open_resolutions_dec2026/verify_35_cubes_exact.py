#!/usr/bin/env python3
"""Exact symbolic Q(sqrt(2)) SAT verification of 35 unit cubes in a cube of side 3 + 2*sqrt(2)/3 < 4.
Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387), Dec 2, 2026.
"""
import sympy as sp

h = sp.sqrt(2) / 2
s = 3 + 2 * sp.sqrt(2) / 3
W = s - 1

I3 = sp.eye(3)
Rz = sp.Matrix([[h, -h, 0], [h, h, 0], [0, 0, 1]])
Ry = sp.Matrix([[h, 0, -h], [0, 1, 0], [h, 0, h]])

layer_2d = [
    (I3, (sp.Rational(1, 2), sp.Rational(1, 2))),
    (I3, (sp.Rational(1, 2), s - sp.Rational(1, 2))),
    (I3, (sp.Rational(3, 2), s - sp.Rational(1, 2))),
    (I3, (s - sp.Rational(1, 2), s - sp.Rational(1, 2))),
    (I3, (s - sp.Rational(1, 2), s - sp.Rational(3, 2))),
    (I3, (s - sp.Rational(1, 2), sp.Rational(1, 2))),
    (Rz, (sp.Rational(101, 50), h)),
    (Rz, (sp.Rational(101, 50) - h, 2 * h)),
    (Rz, (h, s - 1 - h)),
    (Rz, (sp.Rational(67, 25), sp.Rational(37, 25))),
    (Rz, (sp.Rational(11, 5), sp.Rational(243, 100))),
]

cubes = [(R, sp.Matrix([cx, cy, cz])) for cz in (sp.Rational(1, 2), sp.Rational(3, 2)) for R, (cx, cy) in layer_2d]
arm1 = [
    (I3, sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(5, 2)])),
    (I3, sp.Matrix([W - sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(5, 2)])),
    (Ry, sp.Matrix([W / 2, sp.Rational(1, 2), s - h])),
]
rot90 = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
center_xy = sp.Matrix([s / 2, s / 2, 0])
for k in range(4):
    Rk = rot90 ** k
    for R, c in arm1:
        cubes.append((Rk * R, Rk * (c - center_xy) + center_xy))
cubes.append((I3, sp.Matrix([sp.Rational(3, 2), sp.Rational(3, 2), sp.Rational(5, 2)])))

assert len(cubes) == 35
for idx, (R, c) in enumerate(cubes):
    assert sp.simplify(R.T * R - I3) == sp.zeros(3, 3)
    for sx in (-1, 1):
        for sy in (-1, 1):
            for sz in (-1, 1):
                v = c + R * sp.Matrix([sp.Rational(sx, 2), sp.Rational(sy, 2), sp.Rational(sz, 2)])
                for coord in v:
                    val = sp.simplify(coord)
                    assert val >= 0 and sp.simplify(s - val) >= 0

def sat_separated(c1, R1, c2, R2):
    d = c2 - c1
    axes = [R1[:, i] for i in range(3)] + [R2[:, i] for i in range(3)]
    for i in range(3):
        for j in range(3):
            cr = R1[:, i].cross(R2[:, j])
            if cr != sp.zeros(3, 1):
                axes.append(cr)
    for ax in axes:
        dist = sp.Abs(d.dot(ax))
        r1 = sum(sp.Abs(R1[:, i].dot(ax)) for i in range(3)) / 2
        r2 = sum(sp.Abs(R2[:, i].dot(ax)) for i in range(3)) / 2
        if sp.simplify(dist - (r1 + r2)) >= 0:
            return True
    return False

for i in range(35):
    for j in range(i + 1, 35):
        assert sat_separated(cubes[i][1], cubes[i][0], cubes[j][1], cubes[j][0]), f"Overlap {i},{j}"

print(f"CERTIFIED: 35 unit cubes packed in s = 3 + 2*sqrt(2)/3 = {float(s):.12f} < 4 (0 overlaps across 595 pairs).")
