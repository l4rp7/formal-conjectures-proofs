#!/usr/bin/env python3
"""
Exact Deterministic Verification Script for Erdős Problem #169
Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387)

100% EXACT INTEGER & RATIONAL (int / Fraction) ARITHMETIC — ZERO FLOATING-POINT
DEPENDENCIES IN ANY ASSERTION OR BOUND CERTIFICATION.

Verifies BOTH Wave 1+2 breakthroughs for Erdős #169 (f(k) = M_k = sup H(A) over
k-AP-free subsets A of Z_{>=1}):

PART I — Simultaneous Multi-Cone Self-Similar Surgery on Walker's S_55 (k = 4):
  [Check 1] Modular 4-AP-freeness of S_55 in Z/55Z and Interior-Hit Modular
            Property of R_13 = {7, 51} (and ZT = {7, 29, 40, 51}) in Z/55Z.
  [Check 2] Exhaustive finite-box search of ALL 4-APs in (K U E(X_13)) cap [0, 3*max(X_13)]
            hitting X_13 (9 total 4-APs, ZERO cross-cone 4-APs), verification that
            U_7 hits all 9 and is base-55 prefix-free, plus Wave 1 single-cone
            x_0 = 491 exact closed-form rational gain 1311885619/1488251518320
            and zero-deletion cone x_0' = 26286 (proving strict non-maximality).
  [Check 3] Exact integer-scaled (M = 10^15) 4-digit prefix certification of:
            - Walker's benchmark K(S_55, 55) + 1 in [4.439753254018, 4.439753442605]
            - Wave 1 single-cone A* (x_0 = 491)  in [4.44063669...,  4.44063689...]
            - Wave 2 13-cone A** (X_13, U_7)     in [4.441002114784, 4.441002325923] > 4.441
  [Check 4] Independent brute-force 4-AP-freeness check on A** cap [0, 100000].

PART II — Zero-Free Base-p Kempner Theorem & New World Records for f(6), f(8), f(9):
  [Check 5] Brute-force (p+1)-AP-freeness verification of Z_p^(inf) = {0} U K^*(p)
            on finite prefixes for p = 2 (up to 4096), p = 3 (up to 2186),
            p = 5 (up to 624), and p = 7 (up to 342), plus constructive witness
            that K^*(5) itself contains the 5-AP (1, 6, 11, 16, 21).
  [Check 6] Exact integer-scaled (M = 10^15) certification of f(6) = M_6:
            - Walker's 4,199-core-hour benchmark H({1} U (G_5 + 1))
              in [7.944246105147, 7.944359886163]
            - New record H(Z_5^(inf) + 1)
              in [8.258280024230, 8.258314001397] > 8.25828 (gain > +0.31392)
  [Check 7] Exact integer-scaled (M = 10^15) certification of f(8) = M_8 and f(9) = M_9:
            - Greedy baseline H({1} U (G_7 + 1)) in [13.531375092365, 13.533796421411]
            - New record H(Z_7^(inf) + 1)        in [13.762953765545, 13.763815534784] > 13.76295
            - Corollary f(9) >= H({1} U (Z_7^(inf) + 2)) in [13.791528250075, 13.793423734138] > 13.7915
            - Exact telescoping proof verification H(Z_p^(inf) + 1) > H(K^*(p)) for p = 5, 7.
"""

import time
from fractions import Fraction

t0 = time.time()

SCALE = 10 ** 15


def floor_div(num: int, den: int) -> int:
    assert den > 0
    return num // den


def ceil_div(num: int, den: int) -> int:
    assert den > 0
    return (num + den - 1) // den


def fmt_scaled(val: int, digits: int = 12) -> str:
    sign = "-" if val < 0 else ""
    av = abs(val)
    whole = av // SCALE
    frac = av % SCALE
    frac_str = f"{frac:015d}"[:digits]
    return f"{sign}{whole}.{frac_str}"


def base_b_digits(n: int, b: int):
    if n == 0:
        return [0]
    ds = []
    while n > 0:
        ds.append(n % b)
        n //= b
    return ds[::-1]


# ==============================================================================
# PART I: SIMULTANEOUS MULTI-CONE SELF-SIMILAR SURGERY ON S_55 (k = 4)
# ==============================================================================
print("=== EXACT DETERMINISTIC VERIFICATION: ERDOS PROBLEM #169 ===")
print("--- PART I: SIMULTANEOUS MULTI-CONE SURGERY ON WALKER'S S_55 (f(4)) ---")

B = 55
S55 = [0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17, 18, 21, 24, 30, 37, 39, 41, 42, 45, 47]
S_SET = set(S55)
S_LEN = len(S55)
assert S_LEN == 21 and 0 in S_SET

ZT = {7, 29, 40, 51}
R13 = {7, 51}

X13 = [
    491,
    26231, 26286, 26726, 26737, 26891, 26902, 26957,
    120061, 120501,
    192661, 193101, 193112,
]
U7 = [1329, 1359, 72609, 72616, 72639, 73191, 73221]


def in_K55(n: int) -> bool:
    if n < 0:
        return False
    if n == 0:
        return True
    while n > 0:
        if (n % B) not in S_SET:
            return False
        n //= B
    return True


def in_E55(n: int, bases_set: set) -> bool:
    """Return True iff n = z * 55^m + t for some z in bases_set, m >= 0, t in K cap [0, 55^m - 1]."""
    if n <= 0:
        return False
    cur = n
    while cur > 0:
        if cur in bases_set:
            return True
        if (cur % B) not in S_SET:
            return False
        cur //= B
    return False


# [CHECK 1] Modular 4-AP-freeness of S_55 and Interior-Hit Modular Property
nonconst_S55_aps = 0
for a in S55:
    for d in range(1, B):
        if all((a + i * d) % B in S_SET for i in range(4)):
            nonconst_S55_aps += 1
assert nonconst_S55_aps == 0

for name, R in [("ZT={7,29,40,51}", ZT), ("R13={7,51}", R13)]:
    assert R.isdisjoint(S_SET)
    tot_hits = 0
    violations = 0
    max_nonconst_hits = 0
    for a in sorted(S_SET | R):
        for d in range(B):
            seq = [(a + i * d) % B for i in range(4)]
            if all(v in (S_SET | R) for v in seq):
                hits = [i for i, v in enumerate(seq) if v in R]
                if hits:
                    tot_hits += 1
                    if not (1 in hits or 2 in hits):
                        violations += 1
                    if d != 0 and len(hits) > max_nonconst_hits:
                        max_nonconst_hits = len(hits)
    assert violations == 0
    if R == R13:
        assert tot_hits == 22 and max_nonconst_hits == 1

assert all((x % B) in R13 for x in X13)
assert all(in_K55(u) and u > 0 for u in U7)
print(f"[PASS 1] S_55 has 0 non-constant 4-APs in Z/55Z.")
print(f"         R_13 = {{7, 51}} satisfies Interior-Hit Modular Property (22 modular 4-APs, 0 violations; max 1 hit for d != 0).")

# [CHECK 2] Exhaustive finite-box 4-AP search in (K U E(X_13)) cap [0, 3*max(X_13)]
M_BOX = 3 * max(X13)
assert M_BOX == 579336

# Build exact sorted list & set of (K U E(X_13)) cap [0, M_BOX]
X13_set = set(X13)
K_box = []
E_X_box = []
# Generate K up to M_BOX directly via base-55 digits (exact, fast)
def gen_K_upto(limit: int):
    res = [0]
    queue = [d for d in S55 if d > 0 and d <= limit]
    while queue:
        nxt = []
        for v in queue:
            res.append(v)
            for d in S55:
                nv = v * B + d
                if nv <= limit:
                    nxt.append(nv)
        queue = nxt
    res.sort()
    return res


K_box = gen_K_upto(M_BOX)
# Generate E(X_13) cap [0, M_BOX]
for x in X13:
    # m = 0
    if x <= M_BOX:
        E_X_box.append(x)
    # m >= 1
    pm = B
    tails = S55
    while x * pm <= M_BOX:
        for t in tails:
            v = x * pm + t
            if v <= M_BOX:
                E_X_box.append(v)
        pm *= B
        if x * pm <= M_BOX:
            tails = [t * B + d for t in tails for d in S55]
E_X_box.sort()
# Verify pairwise disjointness of E(X_13) cones inside box and disjointness from K_box
assert len(E_X_box) == len(set(E_X_box))
K_box_set = set(K_box)
EX_box_set = set(E_X_box)
assert K_box_set.isdisjoint(EX_box_set)

ALL_box = sorted(K_box_set | EX_box_set)
ALL_box_set = K_box_set | EX_box_set

# Find EVERY 4-AP (z0 < z1 < z2 < z3) in ALL_box containing at least one element of X13.
# By Interior-Hit, z1 in X13 or z2 in X13 (we STILL test all four positions j=0,1,2,3!).
found_aps = set()
for x in X13:
    # j = 0: z0 = x, z3 = x + 3d <= M_BOX => z1 in ALL_box with x < z1 <= (M_BOX + 2*x)//3
    for z1 in ALL_box:
        if z1 <= x:
            continue
        d = z1 - x
        if x + 3 * d > M_BOX:
            break
        if (x + 2 * d) in ALL_box_set and (x + 3 * d) in ALL_box_set:
            found_aps.add((x, z1, x + 2 * d, x + 3 * d))
    # j = 1: z1 = x => z0 in ALL_box with z0 < x
    for z0 in ALL_box:
        if z0 >= x:
            break
        d = x - z0
        if (x + d) in ALL_box_set and (x + 2 * d) in ALL_box_set:
            found_aps.add((z0, x, x + d, x + 2 * d))
    # j = 2: z2 = x => z0 in ALL_box with z0 < x and (x - z0) even
    for z0 in ALL_box:
        if z0 >= x:
            break
        diff = x - z0
        if (diff & 1) == 0:
            d = diff >> 1
            if (z0 + d) in ALL_box_set and (x + d) in ALL_box_set:
                found_aps.add((z0, z0 + d, x, x + d))
    # j = 3: z3 = x => z0 in ALL_box with z0 < x and (x - z0) % 3 == 0
    for z0 in ALL_box:
        if z0 >= x:
            break
        diff = x - z0
        if diff % 3 == 0:
            d = diff // 3
            if (z0 + d) in ALL_box_set and (z0 + 2 * d) in ALL_box_set:
                found_aps.add((z0, z0 + d, z0 + 2 * d, x))

found_aps = sorted(found_aps)
expected_aps = [
    (57, 491, 925, 1359),
    (72, 491, 910, 1329),
    (3027, 26231, 49435, 72639),
    (3042, 26231, 49420, 72609),
    (3825, 26957, 50089, 73221),
    (3840, 26957, 50074, 73191),
    (4017, 26891, 49765, 72639),
    (4032, 26891, 49750, 72609),
    (4045, 26902, 49759, 72616),
]
assert found_aps == expected_aps, f"Mismatch: {found_aps}"

# Verify ZERO cross-cone 4-APs (every 4-AP has exactly 1 term in E(X13), which is in X13, and 3 terms in K)
U7_set = set(U7)
for ap in found_aps:
    tags = ["X" if v in X13_set else ("EX" if v in EX_box_set else "K") for v in ap]
    assert tags == ["K", "X", "K", "K"], f"Unexpected tag pattern {tags} for {ap}"
    assert any(v in U7_set for v in ap), f"4-AP {ap} not hit by U_7!"

# Verify U_7 is strictly base-55 prefix-free (so cones E(u) for u in U_7 are pairwise disjoint)
U7_digits = [base_b_digits(u, B) for u in U7]
for i in range(len(U7)):
    for j in range(len(U7)):
        if i != j:
            di, dj = U7_digits[i], U7_digits[j]
            assert not (len(di) <= len(dj) and dj[: len(di)] == di), f"Prefix collision {U7[i]}, {U7[j]}"

# Verify Wave 1 single-cone x0 = 491 exact closed-form rational lower bound on Delta_1 = C(491) - C(1329) - C(1359)
# Using C(z) >= 55 / (34 * (z + 1)) and C(u) <= 1/(u + 1) + 21 / (34 * u):
delta_491_closed = (
    Fraction(55, 34 * (491 + 1))
    - (Fraction(1, 1329 + 1) + Fraction(21, 34 * 1329))
    - (Fraction(1, 1359 + 1) + Fraction(21, 34 * 1359))
)
assert delta_491_closed == Fraction(1311885619, 1488251518320)
assert delta_491_closed > 0

# Verify zero-deletion cones in X13 (cones that participate in ZERO 4-APs in [0, M_BOX])
zero_del_cones = [x for x in X13 if not any(x in ap for ap in found_aps)]
assert zero_del_cones == [26286, 26726, 26737, 120061, 120501, 192661, 193101, 193112]
assert 26286 in zero_del_cones

print(f"[PASS 2] Exhaustive box [0, {M_BOX}] check: exactly 9 4-APs hit X_13 (all K-X-K-K, 0 cross-cone 4-APs).")
print(f"         All 9 hit by base-55 prefix-free U_7 = {U7} (8 cones in X_13 require ZERO deletions, incl. 26286).")
print(f"         Wave 1 closed-form rational gain (x_0=491): {delta_491_closed} = {float(delta_491_closed):.12f} > 0.")

# [CHECK 3] Exact integer-scaled (SCALE = 10^15) 4-digit prefix certification of H(K+1), A*, A**
def cone_bounds_S55(z: int, depth: int):
    """Exact scaled integer [lo, hi] bounds for C(z) = sum_{y in E(z)} 1/(y+1) with depth-D prefix expansion."""
    lo = 0
    hi = 0
    # m = 0 .. depth - 1: exact terms
    cur = [z]
    for _ in range(depth):
        for v in cur:
            lo += floor_div(SCALE, v + 1)
            hi += ceil_div(SCALE, v + 1)
        cur = [v * B + d for v in cur for d in S55]
    # Now cur has 21^depth sub-cone bases w = z * 55^depth + t (for m >= depth).
    # Each sub-cone C(w) satisfies:
    #   55 / (34 * (w + 1)) <= C(w) <= 1/(w + 1) + 21 / (34 * w)
    # Wait: even sharper valid lower bound using max(S55) = 47:
    #   t <= 47*(55^m - 1)/54 => w*55^m + t + 1 <= (w + 1)*55^m (since 47/54 < 1 and 1 - 47/54 = 7/54 > 0? Wait:
    #   check w*55^m + (47/54)*(55^m - 1) + 1 <= (w + 1)*55^m iff (47/54)*55^m + 7/54 <= 55^m iff 7/54 <= (7/54)*55^m,
    #   TRUE for all m >= 0!). So 55 / (34 * (w + 1)) <= C(w) is 100% exact!
    for w in cur:
        lo += floor_div(55 * SCALE, 34 * (w + 1))
        hi += ceil_div(SCALE, w + 1) + ceil_div(21 * SCALE, 34 * w)
    return lo, hi


def H_K55_bounds(depth: int):
    """Exact scaled integer [lo, hi] bounds for H(K(S_55, 55) + 1) expanded to depth-D prefixes."""
    # K = (K cap [0, 55^{D-1} - 1]) U bigsqcup_{w in K cap [55^{D-1}, 55^D - 1]} E(w)
    lo = floor_div(SCALE, 1)  # y = 0 -> 1/(0+1) = 1
    hi = ceil_div(SCALE, 1)
    cur = [d for d in S55 if d > 0]  # 1-digit nonzero elements (20 elements)
    for _ in range(1, depth):
        for v in cur:
            lo += floor_div(SCALE, v + 1)
            hi += ceil_div(SCALE, v + 1)
        cur = [v * B + d for v in cur for d in S55]
    # cur now has 20 * 21^{depth-1} elements in [55^{depth-1}, 55^depth - 1]
    assert len(cur) == 20 * (S_LEN ** (depth - 1))
    for w in cur:
        lo += floor_div(55 * SCALE, 34 * (w + 1))
        hi += ceil_div(SCALE, w + 1) + ceil_div(21 * SCALE, 34 * w)
    return lo, hi


K_lo, K_hi = H_K55_bounds(depth=4)

# Wave 1 single-cone gain (x0 = 491, U = {1329, 1359}) at depth 3
c491_lo, c491_hi = cone_bounds_S55(491, depth=3)
c1329_lo, c1329_hi = cone_bounds_S55(1329, depth=3)
c1359_lo, c1359_hi = cone_bounds_S55(1359, depth=3)
d1_lo = c491_lo - c1329_hi - c1359_hi
d1_hi = c491_hi - c1329_lo - c1359_lo
A1_lo, A1_hi = K_lo + d1_lo, K_hi + d1_hi

# Zero-deletion bonus cone 26286 at depth 3
c26286_lo, c26286_hi = cone_bounds_S55(26286, depth=3)

# Wave 2 13-cone gain (X_13, U_7) at depth 2 (all z >= 491, depth=2 gives width < 10^-8; depth=3 for 491, 1329, 1359)
add_lo = add_hi = 0
for x in X13:
    d_dep = 3 if x < 5000 else 2
    clo, chi = cone_bounds_S55(x, depth=d_dep)
    add_lo += clo
    add_hi += chi

sub_lo = sub_hi = 0
for u in U7:
    d_dep = 3 if u < 5000 else 2
    clo, chi = cone_bounds_S55(u, depth=d_dep)
    sub_lo += clo
    sub_hi += chi

d13_lo = add_lo - sub_hi
d13_hi = add_hi - sub_lo
A13_lo, A13_hi = K_lo + d13_lo, K_hi + d13_hi

assert A1_lo > K_hi
assert A13_lo > A1_hi
assert A13_lo > 4441 * (10 ** 12)  # STRICTLY > 4.441!
assert d13_lo > 1248 * (10 ** 9)   # STRICTLY > +0.001248!

print(f"[PASS 3] Exact integer-scaled (10^15) certified harmonic sum intervals:")
print(f"         Walker K(S_55, 55) + 1 : [{fmt_scaled(K_lo)}, {fmt_scaled(K_hi)}]")
print(f"         Wave 1 A* (x_0=491)    : [{fmt_scaled(A1_lo)}, {fmt_scaled(A1_hi)}]  (Delta_1 in [{fmt_scaled(d1_lo)}, {fmt_scaled(d1_hi)}])")
print(f"         Zero-del cone C(26286) : [{fmt_scaled(c26286_lo)}, {fmt_scaled(c26286_hi)}]")
print(f"         Wave 2 A** (13 cones)  : [{fmt_scaled(A13_lo)}, {fmt_scaled(A13_hi)}]  (Delta_13 in [{fmt_scaled(d13_lo)}, {fmt_scaled(d13_hi)}])")
print(f"         STRICT NEW RECORD      : f(4) >= {fmt_scaled(A13_lo)} > 4.441  (strict gap over Walker > +{fmt_scaled(A13_lo - K_hi)})")

# [CHECK 4] Independent brute-force 4-AP-freeness verification on A** cap [0, 100000]
LIM_BF = 100000
U7_set_check = set(U7)
B_100k = [n for n in range(LIM_BF + 1) if (in_K55(n) or in_E55(n, X13_set)) and not in_E55(n, U7_set_check)]
B_100k_set = set(B_100k)
# Verify X13 elements <= 100000 are IN B_100k and U7 elements <= 100000 are NOT in B_100k
for x in X13:
    if x <= LIM_BF:
        assert x in B_100k_set
for u in U7:
    if u <= LIM_BF:
        assert u not in B_100k_set
# O(|B|^2) exact 4-AP scan
bf_4aps = 0
L_bf = len(B_100k)
for i in range(L_bf):
    a = B_100k[i]
    max_b = (LIM_BF + 2 * a) // 3
    for j in range(i + 1, L_bf):
        b = B_100k[j]
        if b > max_b:
            break
        d = b - a
        if (b + d) in B_100k_set and (b + 2 * d) in B_100k_set:
            bf_4aps += 1
assert bf_4aps == 0
print(f"[PASS 4] Independent brute-force check on A** cap [0, {LIM_BF}]: {L_bf} elements, 0 four-term APs.")


# ==============================================================================
# PART II: ZERO-FREE BASE-p KEMPNER THEOREM & NEW WORLD RECORDS (f(6), f(8), f(9))
# ==============================================================================
print("\n--- PART II: ZERO-FREE BASE-p KEMPNER THEOREM (f(6), f(8), f(9)) ---")


def gen_Zp_upto_len(p: int, max_len: int):
    """Generate Z_p^(inf) = {0} U K^*({1,...,p-1}, p) for digit lengths 1..max_len."""
    res = [0]
    cur = list(range(1, p))
    for _ in range(1, max_len + 1):
        res.extend(cur)
        cur = [w * p + d for w in cur for d in range(1, p)]
    res.sort()
    return res


def count_k_aps(arr, k: int) -> int:
    s = set(arr)
    n = len(arr)
    max_v = arr[-1]
    cnt = 0
    for i in range(n):
        a = arr[i]
        for j in range(i + 1, n):
            b = arr[j]
            d = b - a
            if a + (k - 1) * d > max_v:
                break
            ok = True
            for m in range(2, k):
                if (a + m * d) not in s:
                    ok = False
                    break
            if ok:
                cnt += 1
    return cnt


# [CHECK 5] Brute-force (p+1)-AP-freeness checks for p = 2, 3, 5, 7
bf_specs = [(2, 12), (3, 7), (5, 4), (7, 3)]
bf_summary = []
for p, mlen in bf_specs:
    zp = gen_Zp_upto_len(p, mlen)
    c_ap = count_k_aps(zp, p + 1)
    assert c_ap == 0, f"Found {c_ap} ({p+1})-APs in Z_{p}!"
    bf_summary.append(f"p={p}: {len(zp)} elems (max={zp[-1]}), 0 ({p+1})-APs")

# Constructive witness: K^*(5) contains the 5-AP (1, 6, 11, 16, 21) (all base-5 digits nonzero!)
z5_set = set(gen_Zp_upto_len(5, 3))
witness_5ap = (1, 6, 11, 16, 21)
assert all(v in z5_set and v > 0 for v in witness_5ap)
assert all(witness_5ap[i + 1] - witness_5ap[i] == 5 for i in range(4))

print(f"[PASS 5] Brute-force (p+1)-AP-freeness verified on Z_p^(inf):")
for s_line in bf_summary:
    print(f"         {s_line}")
print(f"         Confirmed K^*(5) allows 5-APs via explicit witness {witness_5ap} (base-5: 1, 11, 21, 31, 41).")


def H_Gp_plus_1_with_1_bounds(p: int, depth: int):
    """
    Exact scaled integer [lo, hi] bounds for Walker's baseline:
      H({1} U (G_p + 1)) = 1 + sum_{y in K({0,...,p-2}, p)} 1/(y + 2).
    For any prefix w in K cap [p^{D-1}, p^D - 1], its cone sum is
      C_2(w) = sum_{m>=0} sum_{t in K_m} 1/(w*p^m + t + 2).
    Bounds:
      - Upper: t >= 0 => w*p^m + t + 2 >= w*p^m + 2 > w*p^m (m>=1), exact 1/(w+2) at m=0:
        C_2(w) <= 1/(w + 2) + sum_{m>=1} ((p-1)/p)^m / w = 1/(w + 2) + (p - 1)/w.
      - Lower: t <= (p-2)*(p^m - 1)/(p-1) <= p^m - 1 => w*p^m + t + 2 <= (w + 1)*p^m + 1 <= (w + 2)*p^m (for all m >= 0):
        C_2(w) >= sum_{m>=0} ((p-1)/p)^m / (w + 2) = p / (w + 2).
    """
    digits = list(range(p - 1))
    # Contribution of {1} and y = 0 -> 1/(0+2)
    lo = SCALE + floor_div(SCALE, 2)
    hi = SCALE + ceil_div(SCALE, 2)
    cur = [d for d in digits if d > 0]
    for _ in range(1, depth):
        for v in cur:
            lo += floor_div(SCALE, v + 2)
            hi += ceil_div(SCALE, v + 2)
        cur = [v * p + d for v in cur for d in digits]
    for w in cur:
        lo += floor_div(p * SCALE, w + 2)
        hi += ceil_div(SCALE, w + 2) + ceil_div((p - 1) * SCALE, w)
    return lo, hi


def H_Zp_shifted_bounds(p: int, shift: int, depth: int):
    """
    Exact scaled integer [lo, hi] bounds for H(Z_p^(inf) + shift) = sum_{y in Z_p^(inf)} 1/(y + shift)
    for shift >= 1 (specifically shift = 1 or 2).
    Partition: Z_p^(inf) = {0} U bigsqcup_{L=1}^{D-1} K^*_L(p) U bigsqcup_{x in K^*_D(p)} E^*(x).
    For x in K^*_D(p) and m >= 1, t in [(p^m - 1)/(p - 1), p^m - 1]:
      - Lower: x*p^m + t + shift <= (x + 1)*p^m + (shift - 1) <= (x + shift)*p^m (for all m >= 0, shift >= 1),
        so C^*_shift(x) >= p / (x + shift).
      - Upper: m = 0 exact 1/(x + shift); for m >= 1,
        x*p^m + t + shift >= x*p^m + (p^m - 1)/(p - 1) + 1 = ((p - 1)*x + 1)/(p - 1) * p^m + (p - 2)/(p - 1)
                          >= ((p - 1)*x + 1)/(p - 1) * p^m (since shift >= 1 and p >= 2),
        so C^*_shift(x) <= 1/(x + shift) + (p - 1)^2 / ((p - 1)*x + 1).
    """
    assert shift >= 1 and p >= 2
    lo = floor_div(SCALE, shift)  # y = 0 -> 1/shift
    hi = ceil_div(SCALE, shift)
    cur = list(range(1, p))
    for _ in range(1, depth):
        for v in cur:
            lo += floor_div(SCALE, v + shift)
            hi += ceil_div(SCALE, v + shift)
        cur = [v * p + d for v in cur for d in range(1, p)]
    assert len(cur) == (p - 1) ** depth
    for x in cur:
        lo += floor_div(p * SCALE, x + shift)
        hi += ceil_div(SCALE, x + shift) + ceil_div(((p - 1) ** 2) * SCALE, (p - 1) * x + 1)
    return lo, hi


def H_Kstar_unshifted_upper(p: int, depth: int):
    """Exact scaled integer upper bound for H(K^*(p)) (shift = 0) to verify telescoping dominance."""
    hi = 0
    cur = list(range(1, p))
    for _ in range(1, depth):
        for v in cur:
            hi += ceil_div(SCALE, v)
        cur = [v * p + d for v in cur for d in range(1, p)]
    # For m >= 1: x*p^m + t >= x*p^m + (p^m - 1)/(p - 1) > x*p^m => C_0(x) <= 1/x + (p - 1)/x = p/x
    for x in cur:
        hi += ceil_div(p * SCALE, x)
    return hi


# [CHECK 6] f(6) = M_6 certification (p = 5, depth = 7)
G5_lo, G5_hi = H_Gp_plus_1_with_1_bounds(5, depth=7)
Z5_lo, Z5_hi = H_Zp_shifted_bounds(5, shift=1, depth=7)
K5_unshifted_hi = H_Kstar_unshifted_upper(5, depth=7)

assert Z5_lo > G5_hi
assert Z5_lo > 825828 * (10 ** 10)  # STRICTLY > 8.25828
assert Z5_lo - G5_hi > 31392 * (10 ** 10)  # STRICTLY > +0.31392 above Walker's 4,199-core-hour benchmark
assert Z5_lo > K5_unshifted_hi

print(f"[PASS 6] Exact integer-scaled (10^15) certification for f(6) = M_6 (p = 5, depth = 7):")
print(f"         Walker benchmark {{1}} U (G_5+1) : [{fmt_scaled(G5_lo, 10)}, {fmt_scaled(G5_hi, 10)}]  (Walker 2025: 7.94433)")
print(f"         Unshifted H(K^*(5)) upper bound  : <= {fmt_scaled(K5_unshifted_hi, 10)}")
print(f"         NEW RECORD H(Z_5^(inf) + 1)      : [{fmt_scaled(Z5_lo, 10)}, {fmt_scaled(Z5_hi, 10)}]")
print(f"         STRICT GAP OVER WALKER           : > +{fmt_scaled(Z5_lo - G5_hi, 10)}  (beats 4,199 core-hours!)")

# [CHECK 7] f(8) = M_8 and f(9) = M_9 certification (p = 7, depth = 5)
G7_lo, G7_hi = H_Gp_plus_1_with_1_bounds(7, depth=5)
Z7_lo, Z7_hi = H_Zp_shifted_bounds(7, shift=1, depth=5)
K7_unshifted_hi = H_Kstar_unshifted_upper(7, depth=5)

# f(9) corollary: {1} U (Z_7^(inf) + 2) is 9-AP-free (since Z_7^(inf) + 2 is 8-AP-free!)
Z7s2_lo, Z7s2_hi = H_Zp_shifted_bounds(7, shift=2, depth=5)
F9_lo, F9_hi = SCALE + Z7s2_lo, SCALE + Z7s2_hi

assert Z7_lo > G7_hi
assert Z7_lo > 1376295 * (10 ** 10)  # STRICTLY > 13.76295
assert Z7_lo - G7_hi > 22915 * (10 ** 10)  # STRICTLY > +0.22915
assert Z7_lo > K7_unshifted_hi
assert F9_lo > 1379152 * (10 ** 10)  # STRICTLY > 13.79152

print(f"[PASS 7] Exact integer-scaled (10^15) certification for f(8) = M_8 & f(9) = M_9 (p = 7, depth = 5):")
print(f"         Greedy baseline {{1}} U (G_7+1)  : [{fmt_scaled(G7_lo, 10)}, {fmt_scaled(G7_hi, 10)}]")
print(f"         Unshifted H(K^*(7)) upper bound  : <= {fmt_scaled(K7_unshifted_hi, 10)}")
print(f"         NEW RECORD H(Z_7^(inf) + 1)      : [{fmt_scaled(Z7_lo, 10)}, {fmt_scaled(Z7_hi, 10)}]")
print(f"         STRICT GAP FOR f(8)              : > +{fmt_scaled(Z7_lo - G7_hi, 10)}")
print(f"         COROLLARY f(9) {{1}}U(Z_7^(inf)+2): [{fmt_scaled(F9_lo, 10)}, {fmt_scaled(F9_hi, 10)}]")

elapsed = time.time() - t0
print(f"\nALL 7 CHECKS PASSED IN {elapsed:.3f}s (100% EXACT INTEGER/RATIONAL VERIFICATION).")
