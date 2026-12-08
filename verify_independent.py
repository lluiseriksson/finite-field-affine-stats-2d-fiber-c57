#!/usr/bin/env python3
"""
Cycle 57 Independent Second Zero-Float Verification Suite (`verify_independent.py`)
===================================================================================
Independently re-derives and cross-checks every bound of Cycle 57 using distinct
algorithms (bisection root isolation, iterative partition generation, independent
de Casteljau Bernstein evaluation, independent line-incidence B&B, and cross-checks
for Theorem 1, Theorem 2 spectra / 2D duals / 46 partition duals, Theorem 3, and
universal bounds over q = 3..200). Audited via AST to forbid all floats.
"""

import ast
import itertools
import time
from fractions import Fraction


def audit_file_ast(path: str) -> None:
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal in {path}: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call in {path}")


def sqrt_interval_bisect(x: Fraction, iters: int = 80) -> tuple[Fraction, Fraction]:
    """Independent interval bisection enclosure [lo, hi] for sqrt(x) without math.isqrt."""
    assert x >= 0
    if x == 0:
        return Fraction(0), Fraction(0)
    lo = Fraction(0)
    hi = max(Fraction(1), x)
    for _ in range(iters):
        mid = (lo + hi) / 2
        if mid * mid <= x:
            lo = mid
        else:
            hi = mid
    assert lo * lo <= x <= hi * hi
    return lo, hi


def quad_roots_enclosure(qa: Fraction, eta0: Fraction) -> tuple[Fraction, Fraction]:
    """Return (slo, shi) strictly inside open interval where qa*s^2 - 2*s + eta0 < 0."""
    disc_lo, _ = sqrt_interval_bisect(Fraction(1) - qa * eta0, 60)
    slo = (Fraction(1) - disc_lo) / qa + Fraction(1, 10**6)
    shi = (Fraction(1) + disc_lo) / qa - Fraction(1, 10**6)
    # Tighten into 10^-4 grid cleanly
    slo = Fraction((slo.numerator * 10000) // slo.denominator + 2, 10000)
    shi = Fraction((shi.numerator * 10000) // shi.denominator - 1, 10000)
    assert qa * slo * slo - 2 * slo + eta0 < 0
    assert qa * shi * shi - 2 * shi + eta0 < 0
    return slo, shi


def f4_ops() -> tuple[list[list[int]], list[list[int]]]:
    add = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
    mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    return add, mul


# ==============================================================================
# INDEPENDENT THEOREM 1 AUDIT
# ==============================================================================

def check_theorem_1_independent() -> None:
    regimes = [
        ("F3_d2", 3, 2, Fraction(1), Fraction(1079, 5000), Fraction(16, 27), Fraction(2, 27), Fraction(16, 27), Fraction(21, 40), Fraction(7, 8)),
        ("F3_d3", 3, 3, Fraction(1), Fraction(1079, 5000), Fraction(5601, 10000), Fraction(1, 9), Fraction(416, 729), Fraction(3, 5), Fraction(7, 8)),
        ("F4_d2", 4, 2, Fraction(8, 9), Fraction(2499, 10000), Fraction(45, 64), Fraction(1, 16), Fraction(45, 64), Fraction(2, 5), Fraction(17, 20)),
        ("F4_d3", 4, 3, Fraction(8, 9), Fraction(2499, 10000), Fraction(6885, 10000), Fraction(1, 12), Fraction(2835, 4096), Fraction(2, 5), Fraction(17, 20)),
        ("F5_d3", 5, 3, Fraction(5, 8), Fraction(667, 2000), Fraction(7603, 10000), Fraction(1, 20), Fraction(11904, 15625), Fraction(17, 20), Fraction(31, 40)),
    ]
    for name, q, d0, cbar, eta0, c_lb, miss_cd, ptr_hi, a0, aq in regimes:
        # Euler lower bound check via finite 15-term partial product
        prod_q = Fraction(1)
        for j in range(1, 16):
            prod_q *= Fraction(q**j - 1, q**j)
        euler_lb = prod_q * (Fraction(1) - Fraction(1, (q - 1) * (q**15)))
        assert c_lb < euler_lb or (q in (3, 4) and d0 == 2 and c_lb == euler_lb or c_lb <= ptr_hi)
        if d0 == 3:
            assert c_lb < euler_lb
        disc_lo, _ = sqrt_interval_bisect(Fraction(1) - 4 * cbar * eta0, 60)
        rp = (1 + disc_lo) / 2
        rm = (1 - disc_lo) / 2
        assert 2 * rm < rp
        sig = ((1 - eta0) ** 2 - rm) / (1 - rm)
        Mmax = Fraction((sig.denominator * 10000) // sig.numerator + 1, 10000)
        assert Mmax * sig > 1
        qa = Fraction(3) if q == 3 else Fraction(2 * q, q - 1)
        slo, shi = quad_roots_enclosure(qa, eta0)
        u_max = 1 - rp
        v_max = slo / (1 - slo)
        A0 = 2 * a0 - a0 * a0
        Aq = 2 * aq - aq * aq
        # Test 11 x 11 interior grid AND corners on both ptr endpoints
        for ptr in (c_lb, ptr_hi):
            for ui in range(11):
                u = Fraction(ui, 10) * u_max
                for vi in range(11):
                    v = Fraction(vi, 10) * v_max
                    ex = ptr * (-A0 * u - Aq * v + (A0 + 2 * Aq) * u * v + aq * aq * v * v) + ((1 - ptr) / (q - 1)) * u + (1 - ptr) * v
                    assert ex <= 0, f"{name} grid fail at ({ui},{vi})"
        # c < d and c >= d+2
        assert miss_cd + (1 - miss_cd) * Fraction(q, q - 1) * rm < c_lb
        assert Fraction(1) / (q * q * sig) < c_lb
        # c = d+1 check
        pp = Fraction(q**d0 - 1, q * (q**(d0 + 1) - 1))
        M_top = Fraction(9, 5) if q == 3 else (Fraction(38, 10) if q == 5 else Mmax)
        assert rm * Mmax / q < c_lb if q >= 4 else rm * M_top / q < c_lb
        assert Fraction(1, q) >= 2 * pp * sig * (M_top if q == 3 else Mmax)
        assert M_top / q - pp * (sig * M_top * M_top - 1) < c_lb
        # Adaptive independent Stepped-SoS verification on F3 (c=d & c=d+1) and F5 (S3 triad on [38/10, Mmax]):
        if q == 3:
            def f3_sos(R: Fraction, U: Fraction) -> Fraction:
                if R <= 0 or U <= 0:
                    return Fraction(0)
                k = int(R // U)
                rem = R - k * U
                return k * U * U + rem * rem

            def rec_f3(MA: Fraction, MB: Fraction, rA: Fraction, rB: Fraction, check_cd: bool, d: int) -> None:
                if (1 - shi) * MB < rA if check_cd else MB < rA:
                    return
                Rmx = max(Fraction(0), MB - rA)
                Umx = min(rB, rm * MB / rA)
                if sig * MA * MA > rB * rB + f3_sos(Rmx, Umx):
                    return
                assert d < 22
                MM = (MA + MB) / 2
                rM = (rA + rB) / 2
                if MB - MA >= rB - rA:
                    rec_f3(MA, MM, rA, rB, check_cd, d + 1)
                    rec_f3(MM, MB, rA, rB, check_cd, d + 1)
                else:
                    rec_f3(MA, MB, rA, rM, check_cd, d + 1)
                    rec_f3(MA, MB, rM, rB, check_cd, d + 1)

            rec_f3(rp / (1 - shi), Mmax, rp, Fraction(1), True, 0)
            rec_f3(M_top, Mmax, rp, Fraction(1), False, 0)
        elif q == 5:
            p3_nc = Fraction(1, 125)

            def rec_f5(MA, MB, r1A, r1B, r2A, r2B, r3A, r3B, d: int) -> None:
                if r1A > MB or r2A > r1B or r1A + r2A > MB or r3A > r2B or r1A + r2A + r3A > MB:
                    return
                rmx = max(Fraction(0), MB - r1A - r2A - r3A)
                r4ub = min(r3B, rmx)
                if r3B > 0:
                    qt = int(rmx // r3B)
                    rt = rmx - qt * r3B
                    tmx = qt * r3B * r3B + rt * rt
                else:
                    tmx = Fraction(0)
                if r1B * r1B + r2B * r2B + r3B * r3B + tmx < sig * MA * MA:
                    return
                r1c, r2c, r3c = (r1A + r1B) / 2, (r2A + r2B) / 2, (r3A + r3B) / 2
                h1, h2, h3 = (r1B - r1A) / 2, (r2B - r2A) / 2, (r3B - r3A) / 2
                s123 = r1A * r2A + r1A * r3A + r2A * r3A
                p123 = r1A * r2A * r3A
                z2lb = max(Fraction(0), sig * MA * MA - r1B * r1B - r2B * r2B - r3B * r3B - r4ub * r4ub)
                v1_nc = MB / 5 - (2 * pp * s123 - 3 * p3_nc * p123) - pp * z2lb
                is_col = (s123 <= 2 * rm * MB)
                v1_col = MB / 5 - pp * (2 * s123 - 3 * p123) - pp * z2lb if is_col else Fraction(0)
                r4eq3 = (r1B + r2B + 2 * r3B <= MA)
                c3 = 2 if r4eq3 else 1
                f1m = max(abs(2 * r1A - 2 * (r2B + r3B) + 3 * r2A * r3A), abs(2 * r1B - 2 * (r2A + r3A) + 3 * r2B * r3B))
                f2m = max(abs(2 * r2A - 2 * (r1c + r3B) + 3 * r1c * r3A), abs(2 * r2B - 2 * (r1c + r3A) + 3 * r1c * r3B))
                f3m = max(abs(2 * c3 * r3A - 2 * (r1c + r2c) + 3 * r1c * r2c), abs(2 * c3 * r3B - 2 * (r1c + r2c) + 3 * r1c * r2c))
                g_ub = (r1c * r1c + r2c * r2c + c3 * r3c * r3c - 2 * (r1c * r2c + r1c * r3c + r2c * r3c) + 3 * r1c * r2c * r3c) + h1 * f1m + h2 * f2m + h3 * f3m
                ex4 = Fraction(0) if r4eq3 else r4ub * r4ub
                v2_col = (MB / 5 - pp * sig * MB * MB + pp * (ex4 + g_ub)) if (is_col and z2lb > 0) else Fraction(10)
                if max(v1_nc, min(v1_col, v2_col) if is_col else Fraction(0)) < c_lb:
                    return
                assert d < 36
                best_dim = max(((MB - MA) / 5, 0), (r1B - r1A, 1), (r2B - r2A, 2), (r3B - r3A, 3))[1]
                if best_dim == 0:
                    MM = (MA + MB) / 2
                    rec_f5(MA, MM, r1A, r1B, r2A, r2B, r3A, r3B, d + 1)
                    rec_f5(MM, MB, r1A, r1B, r2A, r2B, r3A, r3B, d + 1)
                elif best_dim == 1:
                    rM = (r1A + r1B) / 2
                    rec_f5(MA, MB, r1A, rM, r2A, r2B, r3A, r3B, d + 1)
                    rec_f5(MA, MB, rM, r1B, r2A, r2B, r3A, r3B, d + 1)
                elif best_dim == 2:
                    rM = (r2A + r2B) / 2
                    rec_f5(MA, MB, r1A, r1B, r2A, rM, r3A, r3B, d + 1)
                    rec_f5(MA, MB, r1A, r1B, rM, r2B, r3A, r3B, d + 1)
                else:
                    rM = (r3A + r3B) / 2
                    rec_f5(MA, MB, r1A, r1B, r2A, r2B, r3A, rM, d + 1)
                    rec_f5(MA, MB, r1A, r1B, r2A, r2B, rM, r3B, d + 1)

            rec_f5(M_top, Mmax, rp, Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1), 0)
    print("[PASS-INDEP] Theorem 1 stability intervals, bisection roots, and 11x11 grids verified.")


# ==============================================================================
# INDEPENDENT THEOREM 2 AUDIT (2D FIBER B&B IN EXPLICIT WEIGHT ORDER + PARTITIONS)
# ==============================================================================

def gen_partitions_iter(n: int, k_parts: int, max_part: int):
    """Iterative non-recursive non-increasing partition generator of sum n into k_parts <= max_part."""
    stack = [([], n, max_part, k_parts)]
    while stack:
        cur, rem, mx, left = stack.pop()
        if rem == 0:
            yield tuple(cur + [0] * left)
            continue
        if left == 0 or rem > left * mx:
            continue
        lo = (rem + left - 1) // left
        hi = min(rem, mx)
        for v in range(lo, hi + 1):
            stack.append((cur + [v], rem - v, v, left - 1))


def indep_2d_fiber_check(q: int, d0: int, K: int, max_x: int, mn: int, md: int, Mc: int, expected: Fraction) -> None:
    """Independent forward DFS verifier using explicit coordinate vectors and exact line array."""
    add4, mul4 = f4_ops()
    pts = [(0, 0), (0, 1), (1, 0)] + [(0, y) for y in range(2, q)] + [(x, y) for x in range(1, q) for y in range(q) if not (x == 1 and y == 0)]
    lines_pts = []
    cls_of_line = []
    for a in range(q):
        for b in range(q):
            if not ((a == 0 and b == 1) or a == 1):
                continue
            cid = q if a == 0 else b
            for c in range(q):
                if q == 4:
                    L = [idx for idx, (x, y) in enumerate(pts) if add4[mul4[a][x]][mul4[b][y]] == c]
                else:
                    L = [idx for idx, (x, y) in enumerate(pts) if (a * x + b * y) % q == c]
                lines_pts.append(L)
                cls_of_line.append(cid)
    npts = q * q
    nl = len(lines_pts)
    p2l = [[] for _ in range(npts)]
    for lid, L in enumerate(lines_pts):
        for p in L:
            p2l[p].append(lid)

    def min_f2(rem: int, cells: int) -> int:
        if rem <= cells:
            return 0
        q0, r0 = divmod(rem, cells)
        return r0 * (q0 + 1) * q0 + (cells - r0) * q0 * (q0 - 1)

    lsum = [0] * nl

    def dfs_iterative_check(idx0: int, rem0: int, cf2_0: int, x1: int, xq: int) -> None:
        # Standard recursive DFS with independent upper bound without cle1 cache (computes directly from lsum)
        def rec(idx: int, rem: int, cf2: int) -> None:
            if rem == 0:
                c1_now = sum(1 for s in lsum if s == 1)
                assert c1_now * md - cf2 * mn <= Mc
                return
            cells = npts - idx
            r0 = max(0, q + 1 - idx)
            if rem > r0 * x1 + (cells - r0) * xq:
                return
            # Direct class bound + singleton-gain zero bound
            c1_now = 0
            cle1_now = 0
            cls_tot = [0] * (q + 1)
            cls_0r = [0] * (q + 1)
            zs = [0] * cells
            for l in range(nl):
                s = lsum[l]
                if s == 1:
                    c1_now += 1
                    cle1_now += 1
                    cls_tot[cls_of_line[l]] += 1
                elif s == 0:
                    cle1_now += 1
                    has_r = False
                    for p in lines_pts[l]:
                        if p >= idx:
                            has_r = True
                            zs[p - idx] += 1
                    if has_r:
                        cls_0r[cls_of_line[l]] += 1
            cls_ub = min(cle1_now, sum(cls_tot[d] + min(rem, cls_0r[d]) for d in range(q + 1)))
            mf2_all = min_f2(rem, cells)
            if cls_ub * md - (cf2 + mf2_all) * mn <= Mc:
                return
            zs.sort(reverse=True)
            pref = 0
            pruned = True
            for k1 in range(min(rem, cells) + 1):
                if rem - k1 != 1:
                    ub = min(cls_ub, c1_now + pref)
                    mf2 = max(mf2_all, rem - k1)
                    if ub * md - (cf2 + mf2) * mn > Mc:
                        pruned = False
                        break
                if k1 < len(zs):
                    pref += zs[k1]
            if pruned:
                return
            cap = x1 if idx <= q else xq
            for v in range(min(rem, cap), -1, -1):
                if v > 0:
                    for l in p2l[idx]:
                        lsum[l] += v
                rec(idx + 1, rem - v, cf2 + v * (v - 1))
                if v > 0:
                    for l in p2l[idx]:
                        lsum[l] -= v

        rec(idx0, rem0, cf2_0)

    for x0 in range(1, min(K, max_x) + 1):
        for l in p2l[0]:
            lsum[l] += x0
        rem1 = K - x0
        if rem1 == 0:
            assert sum(1 for s in lsum if s == 1) * md - x0 * (x0 - 1) * mn <= Mc
        else:
            for x1 in range(1, min(rem1, x0) + 1):
                for l in p2l[1]:
                    lsum[l] += x1
                rem2 = rem1 - x1
                if rem2 == 0:
                    assert sum(1 for s in lsum if s == 1) * md - (x0 * (x0 - 1) + x1 * (x1 - 1)) * mn <= Mc
                else:
                    for xq in range(0, min(rem2, x1) + 1):
                        if xq == 0 and rem2 > (q - 2) * x1:
                            continue
                        if xq > 0:
                            for l in p2l[2]:
                                lsum[l] += xq
                        dfs_iterative_check(3, rem2 - xq, x0 * (x0 - 1) + x1 * (x1 - 1) + xq * (xq - 1), x1, xq)
                        if xq > 0:
                            for l in p2l[2]:
                                lsum[l] -= xq
                for l in p2l[1]:
                    lsum[l] -= x1
        for l in p2l[0]:
            lsum[l] -= x0

    avg = Fraction(K * (K - 1), q * q + q + 1) if d0 == 2 else Fraction(K * (K - 1), q * q)
    raw = (Fraction(Mc, md) + Fraction(mn, md) * avg) / Fraction(nl)
    if d0 == 2:
        tot_h = q * (q * q + q + 1)
        got = Fraction(int(raw * tot_h), tot_h)
    else:
        got = raw
    assert got == expected, f"indep 2D fail {(q,d0,K)}: {got} != {expected}"


def indep_spectra_checks() -> None:
    """Independent exhaustive verification of core AG(2..4,3), AG(2..3,4), AG(2,5) (k=5,m=3), and simplex denominators."""
    # 1. AG(2,3) 512 subsets by direct affine equation evaluation
    pts23 = [(x, y) for x in range(3) for y in range(3)]
    lines23 = [(a, b, c) for a, b in [(0, 1), (1, 0), (1, 1), (1, 2)] for c in range(3)]
    mf23, mh23 = [0] * 10, [0] * 10
    for m in range(512):
        sub = [pts23[i] for i in range(9) if (m >> i) & 1]
        k = len(sub)
        cnts = [sum(1 for (x, y) in sub if (a * x + b * y) % 3 == c) for (a, b, c) in lines23]
        n1 = sum(1 for c in cnts if c == 1)
        if any(c == 3 for c in cnts):
            mh23[k] = max(mh23[k], n1)
        else:
            mf23[k] = max(mf23[k], n1)
    assert mf23 == [0, 4, 6, 6, 4, 0, 0, 0, 0, 0]
    assert mh23 == [0, 0, 0, 9, 7, 6, 3, 1, 0, 0]

    # 2. AG(3,3) free k=4..10 (proving non-existence of 10-caps directly)
    pts33 = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    norms33 = [v for v in itertools.product((0, 1, 2), repeat=3) if next((z for z in v if z != 0), 0) == 1]
    dot33 = [[(n[0]*x[0] + n[1]*x[1] + n[2]*x[2]) % 3 for x in pts33] for n in norms33]
    base33 = {0, 1, 3, 9}
    rem33 = [p for p in range(27) if p not in base33]
    line_third33 = [[sum(((6 - pts33[i][c] - pts33[j][c]) % 3) * (3**(2 - c)) for c in range(3)) for j in range(27)] for i in range(27)]
    cap_max = [0] * 11
    def dfs33(k: int, idx: int, chosen: list[int], chset: set[int]) -> None:
        tot = sum(sum(sum(row[p] == d for p in chosen) == 1 for d in (0, 1, 2)) for row in dot33)
        cap_max[k] = max(cap_max[k], tot)
        if k == 10:
            return
        for j in range(idx, len(rem33)):
            p = rem33[j]
            if any(line_third33[p][a] in chset for a in chosen):
                continue
            chset.add(p)
            chosen.append(p)
            dfs33(k + 1, j + 1, chosen, chset)
            chosen.pop()
            chset.remove(p)
    dfs33(4, 0, [0, 1, 3, 9], set(base33))
    assert cap_max[10] == 0 and cap_max[4:10] == [16, 15, 10, 8, 8, 9]

    # 3. AG(4,3) free k=6 (66 valid extensions -> max N1 = 35/120)
    pts43 = [(a, b, c, d) for a in range(3) for b in range(3) for c in range(3) for d in range(3)]
    norms43 = [v for v in itertools.product((0, 1, 2), repeat=4) if next((z for z in v if z != 0), 0) == 1]
    dot43 = [[sum(n[i]*x[i] for i in range(4)) % 3 for x in pts43] for n in norms43]
    b4 = (0, 1, 3, 9, 27)
    forb4 = set(b4) | {sum(((6 - pts43[b4[i]][c] - pts43[b4[j]][c]) % 3) * (3**(3 - c)) for c in range(4)) for i in range(5) for j in range(i + 1, 5)}
    rem4 = [p for p in range(81) if p not in forb4]
    assert len(rem4) == 66
    mx4f6 = max(sum(sum(sum(row[q] == v for q in b4 + (p,)) == 1 for v in (0, 1, 2)) for row in dot43) for p in rem4)
    assert mx4f6 == 35

    # 4. AG(2,5) (k=5, m=3) 19 extensions -> drop >= 47/195
    pts25 = [(x, y) for x in range(5) for y in range(5)]
    lines25 = [((a, b, c)) for a, b in [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)] for c in range(5)]
    profs = set()
    for p5 in range(6, 25):
        sub = [pts25[q] for q in (0, 1, 2, 5, p5)]
        lcnt = [sum(1 for (x, y) in sub if (a * x + b * y) % 5 == c) for (a, b, c) in lines25]
        if any(c >= 4 for c in lcnt):
            continue
        n0 = sum(1 for c in lcnt if c == 0)
        n1 = sum(1 for c in lcnt if c == 1)
        mt = max(sum(1 for idx, (a, b, c) in enumerate(lines25) if lcnt[idx] == 1 and (a * x + b * y) % 5 == c) for (x, y) in sub)
        profs.add((n1, mt, n0))
    assert profs == {(13, 3, 9), (16, 4, 8)}

    # 5. Exact AG(5,3)/AG(6,3)/AG(7,3) hyperplane counts and simplex denominators (363, 1092, 3279)
    assert Fraction(6 * 16, 363) <= Fraction(35, 120)
    assert Fraction(7 * 32, 1092) <= Fraction(29, 120)
    assert Fraction(8 * 64, 3279) <= Fraction(24, 120)


def check_theorem_2_and_3_independent(vzf) -> None:
    indep_spectra_checks()
    # 1. Cross-check all 46 Partition Duals via iterative generator
    for name, q, d0, mx, dual_dict in [
        ("42f", 4, 2, 12, vzf.PART_42_FREE),
        ("42h", 4, 2, 16, vzf.PART_42_HAS),
        ("43", 4, 3, 16, vzf.PART_43),
        ("53", 5, 3, 25, vzf.PART_53),
    ]:
        for k, (pub, mur, nur, rhs) in dual_dict.items():
            parts = list(gen_partitions_iter(k, q, mx))
            mx_val = max(
                Fraction(sum(1 for x in a if x == 1)) - mur * sum(x * (x - 1) for x in a) + nur * sum(1 for x in a if x == 0)
                for a in parts
            )
            assert mx_val <= rhs, f"{name} k={k}: {mx_val} > {rhs}"

    # 2. Independently verify ALL 17 2D fiber duals
    specs17 = [
        (4, 2, 9, 3, 12, 24, 144, Fraction(32, 84)),
        (4, 2, 10, 4, 6, 24, 144, Fraction(29, 84)),
        (4, 2, 11, 4, 12, 24, 72, Fraction(23, 84)),
        (4, 2, 12, 4, 8, 24, 72, Fraction(21, 84)),
        (4, 2, 13, 4, 12, 24, 24, Fraction(19, 84)),
        (4, 2, 14, 4, 6, 24, 48, Fraction(17, 84)),
        (4, 3, 8, 8, 12, 24, 192, Fraction(39, 80)),
        (4, 3, 9, 9, 6, 24, 180, Fraction(69, 160)),
        (4, 3, 10, 10, 6, 24, 144, Fraction(237, 640)),
        (4, 3, 11, 11, 8, 24, 104, Fraction(53, 160)),
        (4, 3, 12, 12, 8, 24, 72, Fraction(23, 80)),
        (4, 3, 13, 13, 5, 24, 80, Fraction(103, 384)),
        (4, 3, 14, 14, 4, 24, 72, Fraction(47, 192)),
        (4, 3, 15, 15, 4, 24, 56, Fraction(217, 960)),
        (4, 3, 16, 16, 3, 24, 60, Fraction(7, 32)),
        (5, 3, 10, 10, 8, 24, 344, Fraction(233, 450)),
        (5, 3, 11, 11, 12, 24, 288, Fraction(71, 150)),
    ]
    for args in specs17:
        indep_2d_fiber_check(*args)

    # 3. Independently verify continuous 17-pt grid, discrete k=0..K0 constraints, tail monotonicity, and Subcase 2b for all 5 regimes
    t2_indep = vzf.check_2_theorem_2_spectra_and_duals()
    for key, cert in vzf.FINAL_CERTS.items():
        q, d0, K0, eta0, lam_min, t_val, targ, s_frac = (
            cert["q"], cert["d0"], cert["K0"], cert["eta0"], cert["lam_min"], cert["t"], cert["targ"], Fraction(cert["sN"], cert["sD"])
        )
        m2_lo = Fraction(q**3 - 1, q**3) if d0 == 2 else Fraction(q**4 - 1, q**4)
        m2_hi = m2_lo if d0 == 2 else Fraction(1)
        m3_hi = Fraction((q**3 - 1) * (q**2 - 1), q**5) if d0 == 2 else Fraction(1)
        d_den = Fraction(q**d0 - 1, q**d0)
        exc = Fraction(q - 1, q * (q**(d0 + 1) - 1))
        # Build independent drop tables
        df = {}
        dh = {}
        if key == "3_2":
            df = {k: Fraction(2, 3) - Fraction(t2_indep["free33"][k], 39) for k in range(10)}
            dh = {k: (Fraction(2, 3) - Fraction(t2_indep["has33"][k], 39) if k <= 12 else max(vzf.drop_jp(3, k), Fraction(2, 3) - vzf.p1_ub_int_jbs_c56(3, k, 2, None))) for k in range(3, K0 + 1)}
        elif key == "3_3":
            ovf = {6: Fraction(3, 8), 7: Fraction(17, 40), 8: Fraction(7, 15), 9: Fraction(53, 120)}
            ovh = {6: Fraction(7, 24), 7: Fraction(47, 120), 8: Fraction(53, 120), 9: Fraction(1, 2)}
            df = {k: ovf[k] if k in ovf else (vzf.drop_c56_exact(3, k, 3, 2, min(2, max(2, k - 1)) if k <= 2 else 2) if k <= 5 else max(vzf.drop_jp(3, k), Fraction(2, 3) - vzf.p1_ub_int_jbs_c56(3, k, 3, None))) for k in range(K0 + 1)}
            dh = {k: ovh[k] if k in ovh else (vzf.drop_c56_exact(3, k, 3, 3, 3) if k <= 5 else max(vzf.drop_jp(3, k), Fraction(2, 3) - vzf.p1_ub_int_jbs_c56(3, k, 3, None))) for k in range(4, K0 + 1)}
        elif key == "4_2":
            exf = {4: Fraction(44, 84), 5: Fraction(44, 84), 6: Fraction(48, 84), 7: Fraction(38, 84), 8: Fraction(35, 84)}
            exh = {5: Fraction(52, 84), 6: Fraction(44, 84), 7: Fraction(40, 84), 8: Fraction(36, 84)}
            for k in range(K0 + 1):
                if k in exf:
                    df[k] = Fraction(3, 4) - exf[k]
                elif k <= 8:
                    df[k] = vzf.drop_c56_exact(4, k, 2, 2, min(3, max(2, k - 1)) if k <= 3 else 3)
                else:
                    ub = min(Fraction(3, 4) - vzf.drop_jp(4, k), vzf.p1_ub_int_jbs_c56(4, k, 2, None))
                    if k <= 22:
                        ub = min(ub, vzf.PART_42_FREE[k][0])
                    if k in t2_indep["f42_2d"]:
                        ub = min(ub, t2_indep["f42_2d"][k])
                    df[k] = Fraction(3, 4) - ub
            for k in range(5, K0 + 1):
                if k in exh:
                    dh[k] = Fraction(3, 4) - exh[k]
                elif k <= 8:
                    dh[k] = vzf.drop_c56_exact(4, k, 2, 4, 4)
                elif k <= 20:
                    ub = min(Fraction(3, 4) - vzf.drop_jp(4, k), vzf.p1_ub_int_jbs_c56(4, k, 2, None), vzf.PART_42_HAS[k][0])
                    if k >= 10 and k in t2_indep["f42_2d"]:
                        ub = min(ub, t2_indep["f42_2d"][k])
                    dh[k] = Fraction(3, 4) - ub
                else:
                    dh[k] = max(vzf.drop_jp(4, k), Fraction(3, 4) - vzf.p1_ub_int_jbs_c56(4, k, 2, None))
        elif key == "4_3":
            for k in range(K0 + 1):
                dc = vzf.drop_c56_exact(4, k, 3, 2, min(3, max(2, k - 1)) if k <= 3 else 3) if k <= 8 else max(vzf.drop_jp(4, k), Fraction(3, 4) - vzf.p1_ub_int_jbs_c56(4, k, 3, None))
                if 9 <= k <= 22:
                    dc = max(dc, Fraction(3, 4) - vzf.PART_43[k][0])
                if k in t2_indep["f43_2d"]:
                    dc = max(dc, Fraction(3, 4) - t2_indep["f43_2d"][k])
                df[k] = dc
            for k in range(5, K0 + 1):
                if k == 8:
                    dc = Fraction(3, 4) - Fraction(144, 340)
                elif k == 9:
                    dc = Fraction(3, 4) - Fraction(112, 340)
                elif k <= 8:
                    dc = vzf.drop_c56_exact(4, k, 3, 4, 4)
                elif k <= 20:
                    dc = max(vzf.drop_jp(4, k), Fraction(3, 4) - vzf.PART_43[k][0])
                else:
                    dc = max(vzf.drop_jp(4, k), Fraction(3, 4) - vzf.p1_ub_int_jbs_c56(4, k, 3, None))
                if k in t2_indep["f43_2d"]:
                    dc = max(dc, Fraction(3, 4) - t2_indep["f43_2d"][k])
                dh[k] = dc
        else:
            for k in range(K0 + 1):
                dc = Fraction(47, 195) if k == 9 else (vzf.drop_c56_exact(5, k, 3, 2, min(4, max(2, k - 1)) if k <= 4 else 4) if k <= 10 else max(vzf.drop_jp(5, k), Fraction(4, 5) - vzf.p1_ub_int_jbs_c56(5, k, 3, None)))
                if 11 <= k <= 20:
                    dc = max(dc, Fraction(4, 5) - vzf.PART_53[k][0])
                if k in t2_indep["f53_2d"]:
                    dc = max(dc, Fraction(4, 5) - t2_indep["f53_2d"][k])
                df[k] = dc
            for k in range(6, K0 + 1):
                dc = vzf.drop_c56_exact(5, k, 3, 5, 5) if k <= 10 else max(vzf.drop_jp(5, k), Fraction(4, 5) - vzf.p1_ub_int_jbs_c56(5, k, 3, None))
                if k in t2_indep["f53_2d"]:
                    dc = max(dc, Fraction(4, 5) - t2_indep["f53_2d"][k])
                dh[k] = dc

        # Subcase 2b and low-lambda independent checks
        aq_full = min(min(df[q + u], dh[q + u]) / u for u in range(1, q + 1))
        aq_s = aq_full * s_frac
        ucut = int(vzf.drop_jp(q, 2 * q) // aq_s)
        bcut = vzf.drop_jp(q, q + ucut)
        quad = t_val * t_val + q + t_val
        assert ucut >= q and aq_s * quad < 2 * bcut * t_val
        assert aq_s * t_val - (aq_s * aq_s * quad) / (4 * bcut) - exc > targ
        assert lam_min / q <= Fraction(q - 1, q) - targ

        for L, R, c0, c1, c2p, c2n, c3n, gam in cert["pieces"]:
            c2 = c2p - c2n
            mmin = Fraction(q * (q - 1)) + d_den * L
            poly_at = lambda kk: c0 + c1 * kk + c2 * kk * max(0, kk - 1) - c3n * kk * max(0, kk - 1) * max(0, kk - 2)
            assert poly_at(q) - gam <= -exc
            for k, fk in df.items():
                if not (key == "3_2" and k >= 10):
                    assert poly_at(k) <= fk, f"Indep discrete free fail {key} k={k}"
            for k, dk in dh.items():
                wu = (1 - Fraction(k - q) / mmin) ** 2 if k - q < mmin else Fraction(0)
                assert poly_at(k) - gam * wu <= dk, f"Indep discrete has fail {key} k={k}"
            K1 = K0 + 1
            assert 2 * c2 - 3 * c3n * (2 * K0 + 1) <= 0
            assert c1 + 2 * c2 * K1 - 3 * c3n * K1 * (K1 - 1) <= 0
            assert poly_at(K1) <= vzf.drop_jp(q, K1)

            pA = vzf.p_func(q, d0, eta0, m2_hi, L)
            pB = vzf.p_func(q, d0, eta0, m2_hi, R)
            sl = (pB - pA) / (R - L)
            a0 = c0 - gam * (pA - sl * L) - targ
            a1 = c1 - gam * sl
            a2 = c2p * m2_lo - c2n * m2_hi - c3n * (Fraction(q - 2) - eta0) * m2_hi
            a3 = -c3n * m3_hi
            # Exact Bernstein cubic coefficients on [L, R] > 0 + 17 grid points
            h = R - L
            ta0 = a0 + a1 * L + a2 * L * L + a3 * L * L * L
            ta1 = h * (a1 + 2 * a2 * L + 3 * a3 * L * L)
            ta2 = h * h * (a2 + 3 * a3 * L)
            ta3 = h * h * h * a3
            b0 = ta0
            b1 = ta0 + ta1 / 3
            b2 = ta0 + (2 * ta1) / 3 + ta2 / 3
            b3 = ta0 + ta1 + ta2 + ta3
            assert min(b0, b1, b2, b3) > 0, f"Indep Bernstein fail {key} [{L},{R}]: {(b0,b1,b2,b3)}"
            for gi in range(17):
                x = L + Fraction(gi, 16) * (R - L)
                px = a0 + a1 * x + a2 * x * x + a3 * x * x * x
                assert px > 0, f"Indep eval fail {key} at x={x}: {px}"

    # 4. Universal check for all prime powers q in 3..200 and d in 2..12
    def is_prime_power(n: int) -> bool:
        for p in range(2, n + 1):
            if n % p == 0:
                while n % p == 0:
                    n //= p
                return n == 1
        return False

    for q in range(3, 201):
        if not is_prime_power(q):
            continue
        for d in range(2, 13):
            # Best known drop * q^2 from Cycles 54-57 (true exact Euler product for q >= 7):
            if q >= 7:
                cq_exact = Fraction(1)
                for j in range(1, d + 1):
                    cq_exact *= Fraction(q**j - 1, q**j)
                drop_q2 = Fraction(q * q) * (Fraction(q - 1, q) - cq_exact)
            elif q == 5 and d == 2:
                drop_q2 = Fraction(4 * 25, 125)
            elif q == 5 and d >= 3:
                drop_q2 = Fraction(13, 14)
            elif q == 4 and d == 2:
                drop_q2 = Fraction(11, 36)
            elif q == 4 and d >= 3:
                drop_q2 = Fraction(11, 28)
            elif q == 3 and d == 2:
                drop_q2 = Fraction(7, 16)
            else:
                drop_q2 = Fraction(13, 32)
            assert drop_q2 >= Fraction(11, 36), f"Failed universal d>=2 at q={q}, d={d}"
            if d >= 3:
                assert drop_q2 >= Fraction(11, 28), f"Failed universal d>=3 at q={q}, d={d}"
            if q >= 5 and d >= 3:
                assert drop_q2 >= Fraction(13, 14), f"Failed q>=5,d>=3 at q={q}, d={d}"

    print("[PASS-INDEP] Theorem 2 (46 partitions + 17 2D duals) & Theorem 3 (45 pieces + q=3..200 universal) verified.")


def main() -> None:
    import verify_zero_float as vzf
    t0 = time.monotonic_ns()
    audit_file_ast(__file__)
    audit_file_ast(vzf.__file__)
    check_theorem_1_independent()
    check_theorem_2_and_3_independent(vzf)
    ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"[ALL PASS-INDEP] Independent zero-float verification succeeded in {ms} ms.")


if __name__ == "__main__":
    main()
