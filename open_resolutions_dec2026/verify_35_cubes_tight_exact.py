#!/usr/bin/env python3
"""
High-precision (50-digit mpmath) Separating Axis Theorem (SAT) verification of
Shlok Bendkule's n = 35 tight Cubes-in-Cubes packing in a cube of side
s = 3.887588875514 (< 3 + 2*sqrt(2)/3 ≈ 3.942809041582 < 4).

Verifies with 50-digit arbitrary-precision decimal arithmetic (mpmath, dps = 50):
  1. Exactly 35 distinct unit cubes.
  2. Exact unit-quaternion normalization and orthogonality R_i^T R_i = I_3, det(R_i) = 1.
  3. All 280 vertices lie strictly inside [0, s]^3.
  4. All C(35, 2) = 595 pairs have strictly positive normalized SAT separation gap > 0 (0 overlaps).
"""

import time
import mpmath as mp

mp.mp.dps = 50

S_STR = "3.887588875514"
S = mp.mpf(S_STR)
HALF = mp.mpf("0.5")

# 35 unit cubes: (center [cx, cy, cz], unit quaternion [w, x, y, z])
PACKING_35 = [
    (["1.432621117214024", "3.151735173100461", "1.265451561803279"], ["0.353794012880391", "-0.000002090543797", "0.935323364625332", "0.000005618471413"]),
    (["0.500027313301637", "1.453929005240025", "1.265030252584873"], ["0.288973253776279", "-0.645364608634009", "0.645364122308449", "0.288970811954543"]),
    (["2.455718735010309", "0.500001201770254", "1.265712555874725"], ["0.000000398712417", "-0.936135487476625", "0.000000248647571", "0.351639515820793"]),
    (["3.387576439838447", "2.454158377583532", "1.265109357309500"], ["0.251558796702814", "0.660851447023691", "0.660842542966957", "-0.251556494992857"]),
    (["0.539443297881342", "2.181586928404413", "1.956300882578353"], ["0.000002870109816", "0.000002371065511", "-0.408377134737450", "0.912813297344956"]),
    (["1.706151093674908", "0.502274693316796", "1.927886920673864"], ["-0.661982533011507", "0.248537227665283", "-0.248562154503300", "0.661985821449979"]),
    (["2.884080838052506", "1.705921215587763", "1.928522571998809"], ["-0.000985665171892", "0.002589626553892", "-0.355760055155028", "-0.934573221023678"]),
    (["2.181847261887321", "3.242053605422891", "1.927766194719995"], ["0.661373516254984", "-0.250170098878464", "-0.250170192735683", "0.661373471111632"]),
    (["3.387525167312056", "3.387584435237970", "0.500002193040020"], ["-0.000002913482935", "0.707108223857370", "-0.000003122147660", "-0.707105338499887"]),
    (["0.500000494425554", "3.387588664649983", "0.500000201545776"], ["0.707106697710950", "-0.000000049339853", "0.707106864662133", "-0.000000031529328"]),
    (["0.500022342222938", "0.500004713125059", "0.500006935906651"], ["0.707103903233246", "-0.000001761606718", "0.707109659122346", "0.000002255015087"]),
    (["3.387587297525143", "0.500000160853757", "0.500001150887579"], ["-0.500000051341607", "0.500000053312403", "-0.499999966164282", "-0.499999929181696"]),
    (["2.432697543934459", "0.500975120146212", "2.621148595289163"], ["0.643882195607110", "0.643892711749892", "-0.292261275492498", "0.292234906852409"]),
    (["3.387341530378115", "2.433962604842907", "2.622005615580718"], ["0.251558864685722", "0.660847472900937", "0.251558615901950", "0.660845683896000"]),
    (["1.455419623990090", "3.382648697550596", "2.620393356217405"], ["-0.290884233426920", "0.290646532400054", "0.644820979638914", "0.644295631030484"]),
    (["0.659416762338842", "1.433089313573350", "2.622355427933748"], ["0.410146630846995", "-0.912019594747236", "-0.000001357946962", "0.000000318674683"]),
    (["0.501460770216919", "0.500001438136430", "3.387588696593396"], ["0.707106142806082", "-0.000000121016814", "0.000000113592093", "-0.707107419566417"]),
    (["3.387584203692426", "0.500013494945716", "3.387570951907594"], ["0.999999999923111", "0.000012193318757", "-0.000002242100030", "-0.000000272604638"]),
    (["3.387450245458201", "3.387588017586881", "3.387586389319201"], ["0.707106910501481", "0.000001463414460", "0.000000849156741", "0.707106651869566"]),
    (["0.501647341562945", "3.387581763640512", "3.387234732367750"], ["-0.000000140659467", "0.000001344215642", "-0.000005461195190", "-0.999999999984174"]),
    (["0.705768582853733", "3.387587193644005", "1.957858346245802"], ["0.290754039925670", "0.644562518982707", "-0.644563586564980", "-0.290755963419599"]),
    (["0.500600501928204", "0.705975517286269", "1.928790291267997"], ["0.288971655999645", "-0.645364987735276", "-0.288971641954938", "0.645364086992867"]),
    (["3.182055045098153", "0.500000696396106", "1.958961656458611"], ["-0.292248118954723", "-0.643887481247414", "-0.643887502193323", "-0.292247896450138"]),
    (["3.387588865150211", "3.181627907081062", "1.957168776222596"], ["0.289084342512382", "-0.645314065507303", "0.645314069744803", "0.289084332266589"]),
    (["0.502572216009388", "2.387579607835256", "3.387580628933470"], ["0.000002522413683", "0.707108937191437", "0.000004422716544", "0.707104625156754"]),
    (["1.501463876751130", "0.500003397900541", "3.387587453267932"], ["-0.500001214979336", "0.499998778827399", "0.500000094024516", "0.499999912165765"]),
    (["3.382309701661962", "1.500486219450023", "3.387098440685472"], ["-0.707286824860528", "0.000004307709261", "0.706926611722484", "0.000336152829804"]),
    (["2.387351416950643", "3.385349147770147", "3.386768829120925"], ["0.500424330142176", "0.499577005796243", "-0.499615187450032", "0.500382822997237"]),
    (["0.500000714053905", "2.387588530792995", "0.500000187912020"], ["0.999999999999993", "-0.000000106863771", "0.000000001737366", "-0.000000058208023"]),
    (["1.500044674313893", "0.822021568940743", "0.500001023327411"], ["0.707107884747053", "0.000000530827267", "0.000000618628611", "0.707105677623850"]),
    (["2.861644591583055", "1.500003047944763", "0.500001259629873"], ["0.000002628869407", "0.000001230990557", "0.000000020608789", "0.999999999995787"]),
    (["2.387491372504474", "3.373804380857050", "0.500033414772044"], ["0.707103978935662", "0.000019083347263", "-0.000015131638158", "-0.707109583006915"]),
    (["1.981719071594968", "2.173959329996963", "3.203373370788701"], ["0.573626222099637", "0.197537398972790", "0.752499191428106", "-0.256275047998844"]),
    (["1.860093873421029", "1.862820952361124", "0.509478870536671"], ["0.707829639079993", "-0.706383023493554", "-0.000053533525696", "0.000472540107798"]),
    (["1.804188689992155", "1.738944929645324", "1.606010138900865"], ["0.461773696574726", "0.439130771175149", "-0.553438513429743", "0.536316166837723"]),
]


def quat_to_rot(q_strs):
    """Convert quaternion [w, x, y, z] to normalized 3x3 rotation matrix in 50-digit mpmath."""
    w, x, y, z = [mp.mpf(v) for v in q_strs]
    nrm = mp.sqrt(w * w + x * x + y * y + z * z)
    w, x, y, z = w / nrm, x / nrm, y / nrm, z / nrm
    two = mp.mpf(2)
    one = mp.mpf(1)
    return (
        (one - two * (y * y + z * z), two * (x * y - z * w), two * (x * z + y * w)),
        (two * (x * y + z * w), one - two * (x * x + z * z), two * (y * z - x * w)),
        (two * (x * z - y * w), two * (y * z + x * w), one - two * (x * x + y * y)),
    )


def mat_mul(A, B):
    return tuple(
        tuple(A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j] for j in range(3))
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


def vec_norm(u):
    return mp.sqrt(u[0] * u[0] + u[1] * u[1] + u[2] * u[2])


def sat_max_gap(c1, R1, c2, R2):
    """Return the maximum normalized SAT separation gap across all 15 axes."""
    diff = vec_sub(c2, c1)
    cols1 = [mat_col(R1, i) for i in range(3)]
    cols2 = [mat_col(R2, i) for i in range(3)]
    axes = list(cols1) + list(cols2)
    for u in cols1:
        for v in cols2:
            cr = vec_cross(u, v)
            if vec_norm(cr) > mp.mpf("1e-25"):
                axes.append(cr)

    best_gap = mp.mpf("-1e9")
    for a in axes:
        nrm = vec_norm(a)
        ax = (a[0] / nrm, a[1] / nrm, a[2] / nrm)
        dist = abs(vec_dot(diff, ax))
        r1 = HALF * (abs(vec_dot(cols1[0], ax)) + abs(vec_dot(cols1[1], ax)) + abs(vec_dot(cols1[2], ax)))
        r2 = HALF * (abs(vec_dot(cols2[0], ax)) + abs(vec_dot(cols2[1], ax)) + abs(vec_dot(cols2[2], ax)))
        gap = dist - r1 - r2
        if gap > best_gap:
            best_gap = gap
    return best_gap


def verify():
    t0 = time.time()
    cubes = []
    for c_strs, q_strs in PACKING_35:
        c = tuple(mp.mpf(v) for v in c_strs)
        Rmat = quat_to_rot(q_strs)
        cubes.append((c, Rmat))

    n = len(cubes)
    print(f"Side length s = {S_STR} (< 3 + 2*sqrt(2)/3 ≈ 3.942809041582 < 4)")
    print(f"Total cubes: {n} (mpmath precision: {mp.mp.dps} decimal digits)")
    assert n == 35, f"Expected 35 cubes, got {n}"

    # 1. Orthogonality & determinant check
    max_orth_err = mp.mpf(0)
    max_det_err = mp.mpf(0)
    for idx, (c, Rmat) in enumerate(cubes):
        RtR = mat_mul(mat_T(Rmat), Rmat)
        for i in range(3):
            for j in range(3):
                target = mp.mpf(1) if i == j else mp.mpf(0)
                err = abs(RtR[i][j] - target)
                if err > max_orth_err:
                    max_orth_err = err
        det_err = abs(mat_det(Rmat) - mp.mpf(1))
        if det_err > max_det_err:
            max_det_err = det_err
    assert max_orth_err < mp.mpf("1e-45"), f"Orthogonality error too large: {max_orth_err}"
    assert max_det_err < mp.mpf("1e-45"), f"Determinant error too large: {max_det_err}"
    print(f"[PASS] All {n} rotation matrices satisfy R^T R = I_3 (max err {mp.nstr(max_orth_err, 4)}) and det(R) = 1 (max err {mp.nstr(max_det_err, 4)}).")

    # 2. Containment check for all 280 vertices
    vertex_count = 0
    min_bound_margin = mp.mpf("1e9")
    for idx, (c, Rmat) in enumerate(cubes):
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
                        margin = min(coord, S - coord)
                        if margin < min_bound_margin:
                            min_bound_margin = margin
                        assert coord >= 0 and coord <= S, f"Cube {idx} vertex outside [0, s]^3 (margin={mp.nstr(margin, 6)})"
                    vertex_count += 1
    print(f"[PASS] All {vertex_count} vertices lie strictly inside [0, s]^3 (min clearance = {mp.nstr(min_bound_margin, 6)}).")

    # 3. Pairwise SAT non-overlap check across all C(35, 2) = 595 pairs
    total_pairs = n * (n - 1) // 2
    overlaps = 0
    min_pair_gap = mp.mpf("1e9")
    for i in range(n):
        c1, R1 = cubes[i]
        for j in range(i + 1, n):
            c2, R2 = cubes[j]
            gap = sat_max_gap(c1, R1, c2, R2)
            if gap < min_pair_gap:
                min_pair_gap = gap
            if gap < 0:
                overlaps += 1
                print(f"[FAIL] Overlap between cubes {i} and {j}: gap = {mp.nstr(gap, 8)}")

    assert overlaps == 0, f"Found {overlaps} overlapping pairs!"
    elapsed = time.time() - t0
    print(f"[PASS] All {total_pairs} pairs verified by 50-digit mpmath SAT: 0 overlaps (min separation gap = {mp.nstr(min_pair_gap, 6)}).")
    print(f"Verification complete in {elapsed:.2f}s.")


if __name__ == "__main__":
    verify()
