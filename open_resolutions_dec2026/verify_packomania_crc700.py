#!/usr/bin/env python3
"""
Independent 65-digit mpmath verifier for Packomania crc_700 circle packings
(1 x 0.7 rectangle, domain [-0.5, 0.5] x [-0.35, 0.35]) for N = 50, 63, 67.

Author: Shlok (l4rp7)
Date: 2026-12-04
"""

from pathlib import Path
import mpmath as mp

mp.mp.dps = 65

CLAIMED = {
    50: (
        mp.mpf("0.059514023601592984608844620683871970226167615821167"),
        mp.mpf("0.05939183126502771172"),
    ),
    63: (
        mp.mpf("0.053392419532760240129565999981934687120858979052932"),
        mp.mpf("0.05333397221530244250"),
    ),
    67: (
        mp.mpf("0.051792786147589794963067815122369814095529560497758"),
        mp.mpf("0.05176308676332392962"),
    ),
}

HALF_W = mp.mpf("0.5")
HALF_H = mp.mpf("0.35")


def parse_packings(path: Path) -> dict[int, list[tuple[int, mp.mpf, mp.mpf]]]:
    packings: dict[int, list[tuple[int, mp.mpf, mp.mpf]]] = {}
    current_n = None
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("[N=") and line.endswith("]"):
            current_n = int(line[3:-1])
            packings[current_n] = []
            continue
        parts = line.split()
        idx = int(parts[0])
        x = mp.mpf(parts[1])
        y = mp.mpf(parts[2])
        packings[current_n].append((idx, x, y))
    return packings


def verify() -> None:
    data_path = Path(__file__).with_name("packomania_crc700_N50_N63_N67.txt")
    packings = parse_packings(data_path)

    for n, (r_claimed, r_live) in CLAIMED.items():
        pts = packings[n]
        assert len(pts) == n, f"Expected {n} circles, found {len(pts)}"
        assert [p[0] for p in pts] == list(range(1, n + 1)), f"Non-sequential indices for N={n}"

        boundary_violations = 0
        min_wall_margin = mp.inf
        for idx, x, y in pts:
            mx = HALF_W - abs(x)
            my = HALF_H - abs(y)
            m = min(mx, my)
            if m < min_wall_margin:
                min_wall_margin = m
            if m < r_claimed:
                boundary_violations += 1

        overlaps = 0
        min_half_dist = mp.inf
        for i in range(n):
            _, xi, yi = pts[i]
            for j in range(i + 1, n):
                _, xj, yj = pts[j]
                d = mp.hypot(xi - xj, yi - yj)
                hd = d / 2
                if hd < min_half_dist:
                    min_half_dist = hd
                if hd < r_claimed:
                    overlaps += 1

        r_cert = min(min_wall_margin, min_half_dist)
        print(f"N={n}:")
        print(f"  claimed r   = {mp.nstr(r_claimed, 52)}")
        print(f"  certified r = {mp.nstr(r_cert, 52)}")
        print(f"  live record = {mp.nstr(r_live, 22)}")
        print(f"  improvement = +{mp.nstr(r_cert - r_live, 12)}")
        print(f"  overlaps = {overlaps}, boundary_violations = {boundary_violations}")

        assert overlaps == 0, f"N={n} has {overlaps} overlapping pairs"
        assert boundary_violations == 0, f"N={n} has {boundary_violations} boundary violations"
        assert r_cert >= r_claimed, f"N={n} certified radius {r_cert} < claimed {r_claimed}"
        assert r_cert > r_live, f"N={n} certified radius {r_cert} <= live {r_live}"

    print("ALL PACKOMANIA crc_700 RECORDS VERIFIED (0 overlaps, 0 boundary violations).")


if __name__ == "__main__":
    verify()
