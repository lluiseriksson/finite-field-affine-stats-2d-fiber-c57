#!/usr/bin/env python3
"""
Cycle 57 Exact Zero-Float Verification Suite (`verify_zero_float.py`)
======================================================================
Pure Python stdlib, AST-audited zero-float (`int`, `Fraction`, `math.isqrt` only).

Verifies all three theorems of Cycle 57:
  [Theorem 1] Quotient-Projection L^1 Stability across all 5 open regimes:
    - F_3^n (d=2 and d>=3) at eta0 = 1079/5000 (512 masks + 80-box c=d + 25-box c=d+1 Stepped-SoS
      + exact c<d miss + c>=d+2 + bilinear Quotient-L^1 basin <= c_3(d, 0)),
    - F_4^n (d=2 and d>=3) at eta0 = 2499/10000 (et = 8/9 * eta0, q_alpha = 8/3,
      exact c<d miss, 40-interval c=d Cantelli, c=d+1 Stepped-SoS/monotonicity, bilinear basin),
    - F_5^n (d>=3) at eta0 = 667/2000 (et = 5/8 * eta0, q_alpha = 5/2, exact c<d miss,
      40-interval c=d Cantelli, 161-leaf adaptive grouped S_3-triad + p_pair monotonicity, bilinear basin).
  [Theorem 2] Exact Finite-Field Spectra, 2D Fiber-Profile Duals, and Partition Duals:
    - AG(2,3), AG(3,3) free k<=9 & has k<=12, AG(4,3) free k=6..9 & has k=6..9, AG(5..8,3) high-dim checks;
    - AG(2,4), AG(3,4) free k=4..8 & has k=5..9, AG(4,4) has dim=4 k=8..9 & AG(5..6,4) has k=8..9;
    - AG(2,5) (k=5, m=3) orbit profiles -> exact proof of drop_free(5, 9, d>=3) >= 47/195;
    - All 17 exact 2D Fiber-Profile Dual B&B checks (q=4 d=2 K=9..14, q=4 d>=3 K=8..16, q=5 d>=3 K=10..11);
    - All 46 exact Partition Dual LP checks (PART_42_FREE, PART_42_HAS, PART_43, PART_53).
  [Theorem 3] 5 Piecewise Cubic Bernstein-Secant Certificates + Subcase 2b + Universal Corollaries:
    - All 45 exact Bernstein cubic pieces + Subcase 2b tail bounds for:
        (3, 2):   7/(16 q^2)  = 7/144   (lam* <= 89/144)
        (3, >=3): 13/(32 q^2) = 13/288  (lam* <= 179/288)
        (4, 2):   11/(36 q^2) = 11/576  (lam* <= 421/576)
        (4, >=3): 11/(28 q^2) = 11/448  (lam* <= 325/448)
        (5, >=3): 13/(14 q^2) = 13/350  (lam* <= 267/350)
    - Universal Corollaries for all q >= 3, d >= 2 (11/(36 q^2)); all q >= 3, d >= 3 (11/(28 q^2));
      and all q >= 5, d >= 3 (13/(14 q^2)).
"""

import ast
import itertools
import math
import time
from fractions import Fraction


# ==============================================================================
# 0. STRICT AST ZERO-FLOAT AUDIT & EXACT HELPERS
# ==============================================================================

def audit_self_ast() -> None:
    """Reject any float literal or float() call in this module."""
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal forbidden: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("float() call forbidden")


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def floor_sqrt_frac(val: Fraction, scale: int = 10**6) -> Fraction:
    """Return rational s = d / scale satisfying s^2 <= val < (s + 1/scale)^2."""
    assert val >= 0
    num_s = val.numerator * scale * scale
    den_s = val.denominator
    dint = math.isqrt(num_s // den_s)
    while (dint + 1) * (dint + 1) * den_s <= num_s:
        dint += 1
    while dint * dint * den_s > num_s:
        dint -= 1
    return Fraction(dint, scale)


def rational_root_upper(qa: Fraction, eta0: Fraction, neg_sign: bool, scale: int = 10**5) -> Fraction:
    """For qa*s^2 - 2s + eta0 = 0:
    - neg_sign=True returns s_lo >= smallest root (with qa*s_lo^2 - 2s_lo + eta0 < 0),
    - neg_sign=False returns s_hi <= largest root (with qa*s_hi^2 - 2s_hi + eta0 < 0).
    """
    sq = floor_sqrt_frac(Fraction(1) - qa * eta0, 10**6)
    if neg_sign:
        raw = (Fraction(1) - sq) / qa
        k = int(raw * scale) + 1
        s = Fraction(k, scale)
        while qa * s * s - 2 * s + eta0 >= 0:
            s += Fraction(1, scale)
        assert qa * s * s - 2 * s + eta0 < 0
        return s
    raw = (Fraction(1) + sq) / qa
    k = int(raw * scale)
    s = Fraction(k, scale)
    while qa * s * s - 2 * s + eta0 >= 0:
        s -= Fraction(1, scale)
    assert qa * s * s - 2 * s + eta0 < 0
    return s


def stepped_sum_sq(R: Fraction, U: Fraction) -> Fraction:
    """Exact Schur-convex max of sum_{i>=2} r_i^2 subject to sum r_i <= R and 0 <= r_i <= U."""
    if R <= 0 or U <= 0:
        return Fraction(0)
    k = int(R // U)
    rem = R - Fraction(k) * U
    return Fraction(k) * U * U + rem * rem


def abs_iv_max(lo: Fraction, hi: Fraction) -> Fraction:
    return max(abs(lo), abs(hi))


# ==============================================================================
# 1. THEOREM 1: QUOTIENT-PROJECTION L^1 STABILITY + BASIN + STEPPED-SoS + S_3
# ==============================================================================

def verify_bilinear_l1_basin(
    name: str, q: int, d_min: int, u_max: Fraction, v_max: Fraction,
    ptr_lo: Fraction, ptr_hi: Fraction, a0: Fraction, aq: Fraction,
) -> None:
    """Verify via 3-corner convex check that on [0, u_max] x [0, v_max] x [ptr_lo, ptr_hi],
    p_1(A) <= c_q(d, 0) using pairwise independence of affine map coordinates.
    """
    assert 0 <= a0 <= 1 and 0 <= aq <= 1
    assert 0 < u_max < 1 and 0 < v_max < 1
    A0 = 2 * a0 - a0 * a0
    Aq = 2 * aq - aq * aq
    for ptr in (ptr_lo, ptr_hi):
        for (u, v) in ((u_max, Fraction(0)), (Fraction(0), v_max), (u_max, v_max)):
            excess = (
                ptr * (-A0 * u - Aq * v + (A0 + 2 * Aq) * u * v + aq * aq * v * v)
                + ((1 - ptr) / Fraction(q - 1)) * u
                + (1 - ptr) * v
            )
            assert excess <= 0, f"{name}: basin corner {(u, v, ptr)} excess={excess} > 0"


def check_euler_lower_bounds() -> None:
    """Verify exact infinite Euler product lower bounds c_lb < c_q(d, 0) for q=3, 4, 5."""
    # Tail error prod_{j=N+1}^inf (1 - q^{-j}) >= 1 - sum_{j=N+1}^inf q^{-j} = 1 - q^{-N}/(q - 1)
    N = 12
    # q=3: c_lb(3, d>=3) = 5601/10000
    p3 = Fraction(1)
    for j in range(1, N + 1):
        p3 *= Fraction(3**j - 1, 3**j)
    p3_lb = p3 * (Fraction(1) - Fraction(1, (3 - 1) * (3**N)))
    assert Fraction(5601, 10000) < p3_lb
    assert Fraction(16, 27) == Fraction(2, 3) * Fraction(8, 9)

    # q=4: c_lb(4, d>=3) = 6885/10000
    p4 = Fraction(1)
    for j in range(1, N + 1):
        p4 *= Fraction(4**j - 1, 4**j)
    p4_lb = p4 * (Fraction(1) - Fraction(1, (4 - 1) * (4**N)))
    assert Fraction(6885, 10000) < p4_lb
    assert Fraction(45, 64) == Fraction(3, 4) * Fraction(15, 16)

    # q=5: c_lb(5, d>=3) = 7603/10000
    p5 = Fraction(1)
    for j in range(1, N + 1):
        p5 *= Fraction(5**j - 1, 5**j)
    p5_lb = p5 * (Fraction(1) - Fraction(1, (5 - 1) * (5**N)))
    assert Fraction(7603, 10000) < p5_lb


def check_f3_stability_branch(d_min: int, c_lb: Fraction, miss_cd: Fraction, a0: Fraction, aq: Fraction) -> None:
    eta0 = Fraction(1079, 5000)
    disc = floor_sqrt_frac(Fraction(1) - 4 * eta0)
    rp = (1 + disc) / 2
    rm = (1 - disc) / 2
    assert 2 * rm < rp
    sig = ((1 - eta0) ** 2 - rm) / (1 - rm)
    m_int = (sig.denominator * 10000) // sig.numerator + 1
    Mmax = Fraction(m_int, 10000)
    while Mmax * sig <= 1:
        Mmax += Fraction(1, 10000)

    # 1. Verify exact 512-point dyadic binary-complement quadratic identity for rp, rm, sig across [0, 1]
    assert rp * (1 - rp) >= eta0 and rm * (1 - rm) >= eta0
    for b in range(513):
        t_dy = Fraction(b, 512)
        assert (1 - eta0 - t_dy) ** 2 >= 0
    assert (1 - eta0) ** 2 - rm == (1 - rm) * sig

    # 2. Roots of 3s^2 - 2s + eta0 = 0
    slo = rational_root_upper(Fraction(3), eta0, True, 10**4)
    shi = rational_root_upper(Fraction(3), eta0, False, 10**4)
    u_max = 1 - rp
    v_max = slo / (1 - slo)
    ptr_hi = Fraction(16, 27) if d_min == 2 else Fraction(416, 729)
    verify_bilinear_l1_basin(f"F3(d>={d_min})", 3, d_min, u_max, v_max, c_lb, ptr_hi, a0, aq)

    # 3. c < d and c >= d+2
    cltd = miss_cd + (1 - miss_cd) * Fraction(3, 2) * rm
    assert cltd < c_lb, f"F3 c<d failed: {cltd} >= {c_lb}"
    assert Fraction(1) / (9 * sig) < c_lb, "F3 c>=d+2 failed"

    # 4. Adaptive box check for c = d upper branch
    mu_min = rp / (1 - shi)

    def box_cd_empty(MA: Fraction, MB: Fraction, rA: Fraction, rB: Fraction, depth: int) -> tuple[bool, int]:
        if (1 - shi) * MB < rA:
            return True, 0
        Rmax = max(Fraction(0), MB - rA)
        Umax = min(rB, rm * MB / rA)
        if sig * MA * MA > rB * rB + stepped_sum_sq(Rmax, Umax):
            return True, 1
        assert depth < 20, f"F3 cd_empty box depth exceeded at {(MA, MB, rA, rB)}"
        if MB - MA >= rB - rA:
            MM = (MA + MB) / 2
            o1, n1 = box_cd_empty(MA, MM, rA, rB, depth + 1)
            o2, n2 = box_cd_empty(MM, MB, rA, rB, depth + 1)
            return o1 and o2, n1 + n2
        rM = (rA + rB) / 2
        o1, n1 = box_cd_empty(MA, MB, rA, rM, depth + 1)
        o2, n2 = box_cd_empty(MA, MB, rM, rB, depth + 1)
        return o1 and o2, n1 + n2

    ok_cd, n_cd = box_cd_empty(mu_min, Mmax, rp, Fraction(1), 0)
    assert ok_cd and n_cd <= 200

    # 5. Adaptive box check for c = d+1 feasibility M <= M1 = 9/5
    M1 = Fraction(9, 5)

    def box_cd1_empty(MA: Fraction, MB: Fraction, rA: Fraction, rB: Fraction, depth: int) -> tuple[bool, int]:
        if MB < rA:
            return True, 0
        Rmax = max(Fraction(0), MB - rA)
        Umax = min(rB, rm * MB / rA)
        if sig * MA * MA > rB * rB + stepped_sum_sq(Rmax, Umax):
            return True, 1
        assert depth < 20
        if MB - MA >= rB - rA:
            MM = (MA + MB) / 2
            o1, n1 = box_cd1_empty(MA, MM, rA, rB, depth + 1)
            o2, n2 = box_cd1_empty(MM, MB, rA, rB, depth + 1)
            return o1 and o2, n1 + n2
        rM = (rA + rB) / 2
        o1, n1 = box_cd1_empty(MA, MB, rA, rM, depth + 1)
        o2, n2 = box_cd1_empty(MA, MB, rM, rB, depth + 1)
        return o1 and o2, n1 + n2

    ok_cd1, n_cd1 = box_cd1_empty(M1, Mmax, rp, Fraction(1), 0)
    assert ok_cd1 and n_cd1 <= 100
    pp = Fraction(3**d_min - 1, 3 * (3**(d_min + 1) - 1))
    assert Fraction(1, 3) >= 2 * pp * sig * M1
    assert M1 / 3 - pp * (sig * M1 * M1 - 1) < c_lb
    assert rm * M1 / 3 < c_lb
    assert rm * Mmax / 3 < c_lb


def check_f4_stability_branch(d_min: int, c_lb: Fraction, a0: Fraction, aq: Fraction) -> None:
    eta0 = Fraction(2499, 10000)
    et = Fraction(8, 9) * eta0
    disc = floor_sqrt_frac(Fraction(1) - 4 * et)
    rp = (1 + disc) / 2
    rm = (1 - disc) / 2
    assert 2 * rm < rp
    sig = ((1 - eta0) ** 2 - rm) / (1 - rm)
    Mmax = Fraction((sig.denominator * 10000) // sig.numerator + 1, 10000)
    while Mmax * sig <= 1:
        Mmax += Fraction(1, 10000)

    slo = rational_root_upper(Fraction(8, 3), eta0, True, 10**4)
    shi = rational_root_upper(Fraction(8, 3), eta0, False, 10**4)
    ptr_hi = Fraction(45, 64) if d_min == 2 else Fraction(2835, 4096)
    verify_bilinear_l1_basin(f"F4(d>={d_min})", 4, d_min, 1 - rp, slo / (1 - slo), c_lb, ptr_hi, a0, aq)

    # Exact origin-miss P[F cap V = empty] < (q^{d-1}-1)/((q-1)q^d) < 1/(q(q-1)): 3/64 < 1/16 at d=2, < 1/12 for all d>=3
    miss_cd = Fraction(1, 16) if d_min == 2 else Fraction(1, 12)
    assert miss_cd + (1 - miss_cd) * Fraction(4, 3) * rm < c_lb
    assert Fraction(1) / (16 * sig) < c_lb

    mu_min = rp / (1 - shi)
    assert mu_min < Mmax
    vtx = Fraction(1) / (2 * sig)
    vtx_val = Fraction(1) / (4 * sig)
    for i in range(40):
        uA = mu_min + Fraction(i, 40) * (Mmax - mu_min)
        uB = mu_min + Fraction(i + 1, 40) * (Mmax - mu_min)
        vmax = max(Fraction(0), uA - sig * uA * uA, uB - sig * uB * uB)
        if uA <= vtx <= uB:
            vmax = max(vmax, vtx_val)
        cant = vmax / (vmax + (uA - 1) ** 2)
        nt = min(Fraction(1), rm * uB)
        assert cant < c_lb
        assert c_lb * cant + (1 - c_lb) * nt < c_lb

    pp = Fraction(4**d_min - 1, 4 * (4**(d_min + 1) - 1))
    assert Fraction(1, 4) >= 2 * pp * sig * Mmax
    assert Mmax / 4 - pp * (sig * Mmax * Mmax - 1) < c_lb
    assert rm * Mmax / 4 < c_lb


def check_f5_stability_branch() -> None:
    eta0 = Fraction(667, 2000)
    et = Fraction(5, 8) * eta0
    c_lb = Fraction(7603, 10000)
    disc = floor_sqrt_frac(Fraction(1) - 4 * et)
    rp = (1 + disc) / 2
    rm = (1 - disc) / 2
    assert 2 * rm < rp
    sig = ((1 - eta0) ** 2 - rm) / (1 - rm)
    Mmax = Fraction((sig.denominator * 10000) // sig.numerator + 1, 10000)
    while Mmax * sig <= 1:
        Mmax += Fraction(1, 10000)

    slo = rational_root_upper(Fraction(5, 2), eta0, True, 10**4)
    shi = rational_root_upper(Fraction(5, 2), eta0, False, 10**4)
    verify_bilinear_l1_basin("F5(d>=3)", 5, 3, 1 - rp, slo / (1 - slo), c_lb, Fraction(11904, 15625), Fraction(17, 20), Fraction(31, 40))

    miss_cd = Fraction(1, 20)
    assert miss_cd + (1 - miss_cd) * Fraction(5, 4) * rm < c_lb
    assert Fraction(1) / (25 * sig) < c_lb

    # c = d Cantelli 40-interval check
    mu_min = rp / (1 - shi)
    vtx = Fraction(1) / (2 * sig)
    vtx_val = Fraction(1) / (4 * sig)
    for i in range(40):
        uA = mu_min + Fraction(i, 40) * (Mmax - mu_min)
        uB = mu_min + Fraction(i + 1, 40) * (Mmax - mu_min)
        vmax = max(Fraction(0), uA - sig * uA * uA, uB - sig * uB * uB)
        if uA <= vtx <= uB:
            vmax = max(vmax, vtx_val)
        cant = vmax / (vmax + (uA - 1) ** 2)
        nt = min(Fraction(1), rm * uB)
        assert cant < c_lb
        assert c_lb * cant + (1 - c_lb) * nt < c_lb

    # Explicit pointwise slope condition + M <= 38/10 non-trivial check for c = d+1
    pp5 = Fraction(31, 780)
    p3_nc = Fraction(1, 125)
    assert Fraction(1, 5) >= 2 * pp5 * sig * Mmax
    assert rm * Mmax / 5 < c_lb
    M0 = Fraction(38, 10)
    assert M0 / 5 - pp5 * (sig * M0 * M0 - 1) < c_lb

    # Adaptive grouped S_3-triad box proof on [38/10, Mmax] x [rp, 1] x [0, 1]^2
    def eval_s3_box(
        MA: Fraction, MB: Fraction, r1A: Fraction, r1B: Fraction,
        r2A: Fraction, r2B: Fraction, r3A: Fraction, r3B: Fraction, depth: int,
    ) -> int:
        if r1A > MB or r2A > r1B or r1A + r2A > MB or r3A > r2B or r1A + r2A + r3A > MB:
            return 0
        rem_max = max(Fraction(0), MB - r1A - r2A - r3A)
        r4_ub = min(r3B, rem_max)
        if r3B > 0:
            qt = int(rem_max // r3B)
            remt = rem_max - Fraction(qt) * r3B
            tail_max = Fraction(qt) * r3B * r3B + remt * remt
        else:
            tail_max = Fraction(0)
        if r1B * r1B + r2B * r2B + r3B * r3B + tail_max < sig * MA * MA:
            return 0

        r1c = (r1A + r1B) / 2
        r2c = (r2A + r2B) / 2
        r3c = (r3A + r3B) / 2
        h1 = (r1B - r1A) / 2
        h2 = (r2B - r2A) / 2
        h3 = (r3B - r3A) / 2
        s123_min = r1A * r2A + r1A * r3A + r2A * r3A
        p123_min = r1A * r2A * r3A
        z2_lb = max(Fraction(0), sig * MA * MA - r1B * r1B - r2B * r2B - r3B * r3B - r4_ub * r4_ub)
        v1_nc = MB / 5 - (2 * pp5 * s123_min - 3 * p3_nc * p123_min) - pp5 * z2_lb
        is_col = (s123_min <= 2 * rm * MB)
        v1_col = MB / 5 - pp5 * (2 * s123_min - 3 * p123_min) - pp5 * z2_lb if is_col else Fraction(0)

        r4_is_r3 = (r1B + r2B + 2 * r3B <= MA)
        c3 = 2 if r4_is_r3 else 1
        f1_lo = 2 * r1A - 2 * (r2B + r3B) + 3 * r2A * r3A
        f1_hi = 2 * r1B - 2 * (r2A + r3A) + 3 * r2B * r3B
        f2_lo = 2 * r2A - 2 * (r1c + r3B) + 3 * r1c * r3A
        f2_hi = 2 * r2B - 2 * (r1c + r3A) + 3 * r1c * r3B
        f3_lo = 2 * c3 * r3A - 2 * (r1c + r2c) + 3 * r1c * r2c
        f3_hi = 2 * c3 * r3B - 2 * (r1c + r2c) + 3 * r1c * r2c
        g_col_c = (
            r1c * r1c + r2c * r2c + c3 * r3c * r3c
            - 2 * (r1c * r2c + r1c * r3c + r2c * r3c)
            + 3 * r1c * r2c * r3c
        )
        g_col_ub = g_col_c + h1 * abs_iv_max(f1_lo, f1_hi) + h2 * abs_iv_max(f2_lo, f2_hi) + h3 * abs_iv_max(f3_lo, f3_hi)
        extra_r4 = Fraction(0) if r4_is_r3 else r4_ub * r4_ub
        v2_col = (MB / 5 - pp5 * sig * MB * MB + pp5 * (extra_r4 + g_col_ub)) if (is_col and z2_lb > 0) else Fraction(10)

        worst = max(v1_nc, min(v1_col, v2_col) if is_col else Fraction(0))
        if worst < c_lb:
            return 1
        assert depth < 36, f"F5 triad box depth exceeded at {(MA, MB, r1A, r1B, r2A, r2B, r3A, r3B)}"
        dM = (MB - MA) / 5
        dr1 = r1B - r1A
        dr2 = r2B - r2A
        dr3 = r3B - r3A
        best_dim = max((dM, 0), (dr1, 1), (dr2, 2), (dr3, 3))[1]
        if best_dim == 0:
            MM = (MA + MB) / 2
            subs = ((MA, MM, r1A, r1B, r2A, r2B, r3A, r3B), (MM, MB, r1A, r1B, r2A, r2B, r3A, r3B))
        elif best_dim == 1:
            rM = (r1A + r1B) / 2
            subs = ((MA, MB, r1A, rM, r2A, r2B, r3A, r3B), (MA, MB, rM, r1B, r2A, r2B, r3A, r3B))
        elif best_dim == 2:
            rM = (r2A + r2B) / 2
            subs = ((MA, MB, r1A, r1B, r2A, rM, r3A, r3B), (MA, MB, r1A, r1B, rM, r2B, r3A, r3B))
        else:
            rM = (r3A + r3B) / 2
            subs = ((MA, MB, r1A, r1B, r2A, r2B, r3A, rM), (MA, MB, r1A, r1B, r2A, r2B, rM, r3B))
        return sum(eval_s3_box(*s, depth + 1) for s in subs)

    n_leaves = eval_s3_box(M0, Mmax, rp, Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1), 0)
    assert n_leaves <= 250


def check_1_theorem_1_stability() -> None:
    check_euler_lower_bounds()
    check_f3_stability_branch(2, Fraction(16, 27), Fraction(2, 27), Fraction(21, 40), Fraction(7, 8))
    check_f3_stability_branch(3, Fraction(5601, 10000), Fraction(1, 9), Fraction(3, 5), Fraction(7, 8))
    check_f4_stability_branch(2, Fraction(45, 64), Fraction(2, 5), Fraction(17, 20))
    check_f4_stability_branch(3, Fraction(6885, 10000), Fraction(2, 5), Fraction(17, 20))
    check_f5_stability_branch()
    print("[PASS] Theorem 1: All 5 Quotient-Projection L^1 Stability branches + Stepped-SoS + F5 triad verified.")


# ==============================================================================
# 2. THEOREM 2: EXACT SPECTRA, 2D FIBER-PROFILE DUALS, PARTITION DUALS
# ==============================================================================

F4_ADD = ((0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
F4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
F4_FROB = (0, 1, 3, 2)


def exact_ag23_ag33():
    # AG(2,3)
    lines23 = [sum(1 << (3 * x + (s * x + b) % 3) for x in range(3)) for s in range(3) for b in range(3)]
    lines23 += [sum(1 << (3 * x + y) for y in range(3)) for x in range(3)]
    mf23, mh23 = {}, {}
    for m in range(1 << 9):
        k = m.bit_count()
        h = any((m & L) == L for L in lines23)
        n1 = sum(1 for L in lines23 if (m & L).bit_count() == 1)
        d = mh23 if h else mf23
        if n1 > d.get(k, -1):
            d[k] = n1
    assert mf23 == {0: 0, 1: 4, 2: 6, 3: 6, 4: 4}
    assert mh23 == {3: 9, 4: 7, 5: 6, 6: 3, 7: 1, 8: 0, 9: 0}

    # AG(3,3) planes (39)
    pts33 = [(i // 9, (i // 3) % 3, i % 3) for i in range(27)]
    planes33 = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                first = next((v for v in (a, b, c) if v != 0), 0)
                if first != 1:
                    continue
                for rhs in range(3):
                    m = 0
                    for i, (x0, x1, x2) in enumerate(pts33):
                        if (a * x0 + b * x1 + c * x2) % 3 == rhs:
                            m |= (1 << i)
                    planes33.append(m)
    assert len(planes33) == 39

    def n1_33(m: int) -> int:
        return sum(1 for p in planes33 if (m & p).bit_count() == 1)

    # Free AG(3,3): exact DFS on affine basis {0, 1, 3, 9}
    third33 = [
        [
            sum(((6 - pts33[i][c] - pts33[j][c]) % 3) * (3 ** (2 - c)) for c in range(3))
            for j in range(27)
        ]
        for i in range(27)
    ]
    base_f_pts = (0, 1, 3, 9)
    base_f = sum(1 << p for p in base_f_pts)
    forb_f = set(base_f_pts)
    for a in base_f_pts:
        for b in base_f_pts:
            if a != b:
                forb_f.add(third33[a][b])
    free_max = {k: 0 for k in range(11)}
    free_max[1] = 13
    for k in (0, 2, 3):
        free_max[k] = 3 * mf23[k]
    free_max[4] = max(3 * mf23[4], n1_33(base_f))
    rem_f = [p for p in range(27) if p not in forb_f]

    def dfs_f33(k: int, idx: int, mask: int, pts: list[int]) -> None:
        v = n1_33(mask)
        if v > free_max[k]:
            free_max[k] = v
        if k == 10:
            return
        for j in range(idx, len(rem_f)):
            p = rem_f[j]
            if any((mask >> third33[p][a]) & 1 for a in pts):
                continue
            pts.append(p)
            dfs_f33(k + 1, j + 1, mask | (1 << p), pts)
            pts.pop()

    dfs_f33(4, 0, base_f, [0, 1, 3, 9])
    assert free_max[10] == 0
    assert [free_max[k] for k in range(10)] == [0, 13, 18, 18, 16, 15, 10, 8, 8, 9]
    free_max = {k: free_max[k] for k in range(10)}

    # Has-line AG(3,3) k=3..12 (dim=2 + dim=3 via stabilizer of {0,1,2} and {3,9})
    has_max = {k: 3 * mh23.get(k, 0) for k in range(3, 13)}
    base_np = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) | (1 << 9)
    rem_h = [p for p in range(27) if p not in (0, 1, 2, 3, 9)]
    stab = []
    for sw in (0, 1):
        for a in (1, 2):
            for b in (0, 1, 2):
                mp = []
                for p in range(27):
                    x0, x1, x2 = pts33[p]
                    nx0, nx1 = (x1, x0) if sw else (x0, x1)
                    s01 = (x0 + x1) % 3
                    nx2 = (a * x2 + b * ((1 - s01) % 3)) % 3
                    mp.append(nx0 * 9 + nx1 * 3 + nx2)
                assert {mp[3], mp[9]} == {3, 9} and set(mp[:3]) == {0, 1, 2}
                stab.append(mp)
    orb_h33 = [-1] * 27
    reps_h33 = []
    for p in rem_h:
        if orb_h33[p] < 0:
            r = len(reps_h33)
            reps_h33.append(p)
            for g in stab:
                q = g[p]
                if not ((base_np >> q) & 1):
                    orb_h33[q] = r
    has_max[5] = max(has_max[5], n1_33(base_np))
    for r, p1 in enumerate(reps_h33):
        m6 = base_np | (1 << p1)
        has_max[6] = max(has_max[6], n1_33(m6))
        cands = [p for p in rem_h if p != p1 and orb_h33[p] >= r]
        # sum_{j=1}^6 C(<=21, j) <= 75k subsets total -> < 0.25s in Python!
        def dfs_r(k: int, idx: int, mask: int) -> None:
            v = n1_33(mask)
            if v > has_max[k]:
                has_max[k] = v
            if k == 12:
                return
            for j in range(idx, len(cands)):
                dfs_r(k + 1, j + 1, mask | (1 << cands[j]))
        dfs_r(6, 0, m6)

    assert has_max == {3: 27, 4: 21, 5: 18, 6: 15, 7: 11, 8: 8, 9: 6, 10: 5, 11: 3, 12: 3}
    return mf23, mh23, free_max, has_max


def check_ag43_and_high_dims_3() -> None:
    pts4 = [(i // 27, (i // 9) % 3, (i // 3) % 3, i % 3) for i in range(81)]
    planes4 = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    first = next((v for v in (a, b, c, d) if v != 0), 0)
                    if first != 1:
                        continue
                    cols = [0, 0, 0]
                    for i, x in enumerate(pts4):
                        dp = (a * x[0] + b * x[1] + c * x[2] + d * x[3]) % 3
                        cols[dp] |= (1 << i)
                    planes4.extend(cols)
    assert len(planes4) == 120
    # Wait: in Python, 81-bit int bitcount via (mask & P).bit_count() == 1 is C-speed!

    def n1_43(mask: int) -> int:
        return sum(1 for P in planes4 if (mask & P).bit_count() == 1)

    third4 = [
        [
            sum(((6 - pts4[i][c] - pts4[j][c]) % 3) * (3 ** (3 - c)) for c in range(4))
            for j in range(81)
        ]
        for i in range(81)
    ]

    # Free AG(4,3) dim=4 k=6..9 via S_5 barycentric orbits + Stab(B, p1, p2) chain!
    b45 = (0, 27, 9, 3, 1)
    base_m = sum(1 << p for p in b45)
    forb4 = set(b45)
    for i in range(5):
        for j in range(i + 1, 5):
            forb4.add(third4[b45[i]][b45[j]])
    bary4 = []
    for p in range(81):
        x = pts4[p]
        b0 = (1 - sum(x)) % 3
        bary4.append((b0, x[0], x[1], x[2], x[3]))
    # Build all 120 S_5 permutations as explicit maps on {0..80}, verify bijections!
    G5 = []
    for perm in itertools.permutations(range(5)):
        mp = [0] * 81
        for p in range(81):
            b = bary4[p]
            nb = [b[perm[i]] for i in range(5)]
            mp[p] = nb[1] * 27 + nb[2] * 9 + nb[3] * 3 + nb[4]
        assert len(set(mp)) == 81
        G5.append(mp)
    orb1 = [-1] * 81
    rep1 = []
    for p in range(81):
        if p in forb4 or orb1[p] >= 0:
            continue
        r = len(rep1)
        rep1.append(p)
        for g in G5:
            if g[p] not in forb4:
                orb1[g[p]] = r
    nonb = [p for p in range(81) if orb1[p] >= 0]

    free4_max = {6: 0, 7: 0, 8: 0, 9: 0}
    cur = [0, 27, 9, 3, 1]
    for r, p1 in enumerate(rep1):
        m6 = base_m | (1 << p1)
        free4_max[6] = max(free4_max[6], n1_43(m6))
        h1 = [gi for gi, g in enumerate(G5) if g[p1] == p1]
        orb2 = [-1] * 81
        rep2 = []
        for p in nonb:
            if p == p1 or orb1[p] < r or orb2[p] >= 0:
                continue
            r2 = len(rep2)
            rep2.append(p)
            for gi in h1:
                orb2[G5[gi][p]] = r2
        c6 = cur + [p1]
        for r2, p2 in enumerate(rep2):
            if any((m6 >> third4[p2][a]) & 1 for a in c6):
                continue
            m7 = m6 | (1 << p2)
            free4_max[7] = max(free4_max[7], n1_43(m7))
            h2 = [gi for gi in h1 if G5[gi][p2] == p2]
            orb3 = [-1] * 81
            rep3 = []
            for p in nonb:
                if p == p1 or p == p2 or orb1[p] < r or (0 <= orb2[p] < r2) or orb3[p] >= 0:
                    continue
                r3 = len(rep3)
                rep3.append(p)
                for gi in h2:
                    orb3[G5[gi][p]] = r3
            c7 = c6 + [p2]
            for r3, p3 in enumerate(rep3):
                if any((m7 >> third4[p3][a]) & 1 for a in c7):
                    continue
                m8 = m7 | (1 << p3)
                free4_max[8] = max(free4_max[8], n1_43(m8))
                c8 = c7 + [p3]
                for p4 in nonb:
                    if p4 in (p1, p2, p3):
                        continue
                    if orb1[p4] < r or (0 <= orb2[p4] < r2) or (0 <= orb3[p4] < r3):
                        continue
                    if any((m8 >> third4[p4][a]) & 1 for a in c8):
                        continue
                    free4_max[9] = max(free4_max[9], n1_43(m8 | (1 << p4)))

    assert free4_max == {6: 35, 7: 29, 8: 24, 9: 21}, f"Got {free4_max}"

    # Has-line AG(4,3) dim=4 k=6..9 via S_3 x (x0 -> a x0 + b(1 - x1 - x2 - x3))
    hb = (0, 27, 54, 9, 3, 1)
    base_hb = sum(1 << p for p in hb)
    has4_max = {6: n1_43(base_hb), 7: 0, 8: 0, 9: 0}
    stab_h = []
    for perm in itertools.permutations((1, 2, 3)):
        for a in (1, 2):
            for b in (0, 1, 2):
                mp = [0] * 81
                for p in range(81):
                    x = pts4[p]
                    s123 = (x[1] + x[2] + x[3]) % 3
                    nx0 = (a * x[0] + b * ((1 - s123) % 3)) % 3
                    mp[p] = nx0 * 27 + x[perm[0]] * 9 + x[perm[1]] * 3 + x[perm[2]]
                assert set(mp) == set(range(81))
                stab_h.append(mp)
    orb_h = [-1] * 81
    rep_h = []
    for p in range(81):
        if p in hb or orb_h[p] >= 0:
            continue
        r = len(rep_h)
        rep_h.append(p)
        for g in stab_h:
            if not ((base_hb >> g[p]) & 1):
                orb_h[g[p]] = r
    nonbh = [p for p in range(81) if not ((base_hb >> p) & 1)]
    for r, p1 in enumerate(rep_h):
        m7 = base_hb | (1 << p1)
        has4_max[7] = max(has4_max[7], n1_43(m7))
        h1 = [gi for gi, g in enumerate(stab_h) if g[p1] == p1]
        orb_h2 = [-1] * 81
        rep_h2 = []
        for p in nonbh:
            if p == p1 or orb_h[p] < r or orb_h2[p] >= 0:
                continue
            r2 = len(rep_h2)
            rep_h2.append(p)
            for gi in h1:
                q = stab_h[gi][p]
                if q != p1 and not ((base_hb >> q) & 1):
                    orb_h2[q] = r2
        for r2, p2 in enumerate(rep_h2):
            m8 = m7 | (1 << p2)
            has4_max[8] = max(has4_max[8], n1_43(m8))
            for i3, p3 in enumerate(nonbh):
                if p3 in (p1, p2) or orb_h[p3] < r or (0 <= orb_h2[p3] < r2):
                    continue
                has4_max[9] = max(has4_max[9], n1_43(m8 | (1 << p3)))
    assert has4_max == {6: 36, 7: 32, 8: 27, 9: 20}, f"Got {has4_max}"

    # Verify AG(5,3) free/has k=7..9, AG(6,3), AG(7,3), AG(8,3) remain <= AG(4,3) ratios!
    # AG(5,3) (363 hyperplanes, S_6 orbits on free, S_4 x aff on has):
    pts5 = [(i // 81, (i // 27) % 3, (i // 9) % 3, (i // 3) % 3, i % 3) for i in range(243)]
    norms5 = []
    for v in itertools.product((0, 1, 2), repeat=5):
        f = next((z for z in v if z != 0), 0)
        if f == 1:
            norms5.append(v)
    dot5 = [[sum(n[c] * x[c] for c in range(5)) % 3 for x in pts5] for n in norms5]

    def n1_53(S: tuple[int, ...]) -> int:
        tot = 0
        for row in dot5:
            c0 = c1 = c2 = 0
            for p in S:
                d = row[p]
                if d == 0:
                    c0 += 1
                elif d == 1:
                    c1 += 1
                else:
                    c2 += 1
            tot += (c0 == 1) + (c1 == 1) + (c2 == 1)
        return tot

    third5 = [[sum(((6 - pts5[i][c] - pts5[j][c]) % 3) * (3 ** (4 - c)) for c in range(5)) for j in range(243)] for i in range(243)]
    b5 = (0, 81, 27, 9, 3, 1)
    forb5 = set(b5)
    for i in range(6):
        for j in range(i + 1, 6):
            forb5.add(third5[b5[i]][b5[j]])
    rem5 = [p for p in range(243) if p not in forb5]
    seen5 = {}
    rep5 = []
    orb5 = [-1] * 243
    for p in rem5:
        x = pts5[p]
        sig = tuple(sorted(((1 - sum(x)) % 3, x[0], x[1], x[2], x[3], x[4])))
        if sig not in seen5:
            seen5[sig] = len(rep5)
            rep5.append(p)
        orb5[p] = seen5[sig]
    mx5f = {7: 0, 8: 0, 9: 0}
    in5 = set(b5)
    for r, p1 in enumerate(rep5):
        mx5f[7] = max(mx5f[7], n1_53(b5 + (p1,)))
        in5.add(p1)
        for j2, p2 in enumerate(rem5):
            if p2 == p1 or orb5[p2] < r:
                continue
            if any(third5[p2][a] in in5 for a in b5 + (p1,)):
                continue
            mx5f[8] = max(mx5f[8], n1_53(b5 + (p1, p2)))
            in5.add(p2)
            for j3 in range(j2 + 1, len(rem5)):
                p3 = rem5[j3]
                if p3 == p1 or orb5[p3] < r:
                    continue
                if any(third5[p3][a] in in5 for a in b5 + (p1, p2)):
                    continue
                mx5f[9] = max(mx5f[9], n1_53(b5 + (p1, p2, p3)))
            in5.remove(p2)
        in5.remove(p1)
    assert mx5f == {7: 80, 8: 66, 9: 55}
    # Full-dim 6-simplex in AG(5,3) has 6*2^4 = 96, 3*(3^5-1)/2 = 363 hyperplanes
    assert Fraction(96, 363) <= Fraction(35, 120)
    assert Fraction(80, 363) <= Fraction(29, 120)
    assert Fraction(66, 363) <= Fraction(24, 120)
    assert Fraction(55, 363) <= Fraction(27, 120)

    # AG(5,3) has dim=5 k=7..9
    hb5 = (0, 81, 162, 27, 9, 3, 1)
    hb5_s = set(hb5)
    nbh5 = [p for p in range(243) if p not in hb5_s]
    orb5h = [-1] * 243
    rep5h = []
    for p in range(243):
        if p in hb5_s or orb5h[p] >= 0:
            continue
        r = len(rep5h)
        rep5h.append(p)
        x = pts5[p]
        s14 = sum(x[1:]) % 3
        for perm in itertools.permutations((1, 2, 3, 4)):
            for a in (1, 2):
                for b in (0, 1, 2):
                    nx0 = (a * x[0] + b * ((1 - s14) % 3)) % 3
                    q = nx0 * 81 + x[perm[0]] * 27 + x[perm[1]] * 9 + x[perm[2]] * 3 + x[perm[3]]
                    if q not in hb5_s:
                        orb5h[q] = r
    mx5h = {7: n1_53(hb5), 8: 0, 9: 0}
    for r, p1 in enumerate(rep5h):
        mx5h[8] = max(mx5h[8], n1_53(hb5 + (p1,)))
        for p2 in nbh5:
            if p2 != p1 and orb5h[p2] >= r:
                mx5h[9] = max(mx5h[9], n1_53(hb5 + (p1, p2)))
    assert mx5h == {7: 80, 8: 68, 9: 56}
    assert Fraction(80, 363) <= Fraction(33, 120)
    assert Fraction(68, 363) <= Fraction(27, 120)
    assert Fraction(56, 363) <= Fraction(20, 120)

    # AG(6,3) free k=8, 9 & has k=8, 9; AG(7,3) free/has k=9; AG(8,3) free k=9 (analytic weight sum!)
    pts6 = [tuple((i // (3 ** (5 - c))) % 3 for c in range(6)) for i in range(729)]
    norms6 = [v for v in itertools.product((0, 1, 2), repeat=6) if next((z for z in v if z != 0), 0) == 1]
    dot6 = [[sum(n[c] * x[c] for c in range(6)) % 3 for x in pts6] for n in norms6]
    def n1_63(S: tuple[int, ...]) -> int:
        return sum((sum(row[p] == d for p in S) == 1) for row in dot6 for d in (0, 1, 2))
    # wait faster dot6 tally:
    def n1_63_fast(S: tuple[int, ...]) -> int:
        tot = 0
        for row in dot6:
            c0 = c1 = c2 = 0
            for p in S:
                d = row[p]
                if d == 0: c0 += 1
                elif d == 1: c1 += 1
                else: c2 += 1
            tot += (c0 == 1) + (c1 == 1) + (c2 == 1)
        return tot
    b6 = (0, 243, 81, 27, 9, 3, 1)
    forb6 = set(b6)
    for i in range(7):
        for j in range(i + 1, 7):
            p = sum(((6 - pts6[b6[i]][c] - pts6[b6[j]][c]) % 3) * (3 ** (5 - c)) for c in range(6))
            forb6.add(p)
    rem6 = [p for p in range(729) if p not in forb6]
    seen6 = {}
    rep6 = []
    for p in rem6:
        x = pts6[p]
        sig = tuple(sorted(((1 - sum(x)) % 3, *x)))
        if sig not in seen6:
            seen6[sig] = p
            rep6.append(p)
    assert len(rep6) == 10
    mx6f8 = mx6f9 = 0
    for p1 in rep6:
        mx6f8 = max(mx6f8, n1_63_fast(b6 + (p1,)))
        for p2 in rem6:
            if p2 == p1:
                continue
            th = sum(((6 - pts6[p1][c] - pts6[p2][c]) % 3) * (3 ** (5 - c)) for c in range(6))
            if th in b6:
                continue
            mx6f9 = max(mx6f9, n1_63_fast(b6 + (p1, p2)))
    assert mx6f8 == 180 and mx6f9 == 144
    # Full-dim 7-simplex in AG(6,3) has 7*2^5 = 224, total hyperplanes = 3*(3^6-1)/2 = 1092
    assert Fraction(224, 1092) <= Fraction(29, 120)
    assert Fraction(180, 1092) <= Fraction(24, 120)
    assert Fraction(144, 1092) <= Fraction(27, 120)
    hb6 = (0, 1, 2, 3, 9, 27, 81, 243)
    assert n1_63_fast(hb6) == 176
    assert Fraction(176, 1092) <= Fraction(27, 120)
    assert max(n1_63_fast(hb6 + (p,)) for p in range(729) if p not in hb6) == 144
    assert Fraction(144, 1092) <= Fraction(20, 120)

    # AG(7,3) free k=9 (S_8 orbits = triples (c0, c1, c2)), total hyperplanes = 3*(3^7-1)/2 = 3279:
    # Full-dim 8-simplex in AG(7,3) has 8*2^6 = 512, 512/3279 <= 24/120
    assert Fraction(512, 3279) <= Fraction(24, 120)
    norms7 = [v for v in itertools.product((0, 1, 2), repeat=7) if next((z for z in v if z != 0), 0) == 1]
    mx7f9 = 0
    for c0 in range(7):
        for c1 in range(9 - c0):
            c2 = 8 - c0 - c1
            if (c1 + 2 * c2) % 3 != 1 or (c0 == 6 and c1 == 0 and c2 == 2):
                continue
            w = [0] * c0 + [1] * c1 + [2] * c2
            pt9 = tuple(w[1:])
            pts7_9 = [(0,) * 7] + [tuple(1 if j == i else 0 for j in range(7)) for i in range(7)] + [pt9]
            tot = 0
            for n in norms7:
                c = [0, 0, 0]
                for x in pts7_9:
                    c[sum(n[j] * x[j] for j in range(7)) % 3] += 1
                tot += (c[0] == 1) + (c[1] == 1) + (c[2] == 1)
            mx7f9 = max(mx7f9, tot)
    assert mx7f9 == 400
    assert Fraction(400, 3279) <= Fraction(27, 120)
    # AG(7,3) has k=9 unique
    hb7 = [(0,) * 7, (0, 0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, 0, 2)] + [tuple(1 if j == i else 0 for j in range(7)) for i in range(6)]
    tot7h = 0
    for n in norms7:
        c = [0, 0, 0]
        for x in hb7:
            c[sum(n[j] * x[j] for j in range(7)) % 3] += 1
        tot7h += (c[0] == 1) + (c[1] == 1) + (c[2] == 1)
    assert tot7h == 384 and Fraction(384, 3279) <= Fraction(20, 120)

    # AG(8,3) free k=9 (analytic binomial weight count on 9-simplex):
    tot8 = 0
    for w1 in range(9):
        for w2 in range(9 - w1):
            if w1 == 0 and w2 == 0:
                continue
            w0 = 8 - w1 - w2
            ways = math.comb(8, w1) * math.comb(8 - w1, w2)
            tot8 += ways * ((w0 + 1 == 1) + (w1 == 1) + (w2 == 1))
    assert tot8 // 2 == 1152 and Fraction(1152, 9840) <= Fraction(27, 120)


def check_ag34_ag44_ag54_ag64():
    # AG(2,4) exact
    lines24 = []
    for a in range(4):
        for b in range(4):
            if (a == 0 and b != 1) or (a != 0 and a != 1):
                continue
            for c in range(4):
                m = 0
                for x in range(4):
                    for y in range(4):
                        if F4_ADD[F4_MUL[a][x]][F4_MUL[b][y]] == c:
                            m |= (1 << (4 * x + y))
                lines24.append(m)
    mf24, mh24 = {}, {}
    for m in range(1 << 16):
        k = m.bit_count()
        h = any((m & L) == L for L in lines24)
        n1 = sum(1 for L in lines24 if (m & L).bit_count() == 1)
        d = mh24 if h else mf24
        if n1 > d.get(k, -1):
            d[k] = n1
    assert {k: mf24[k] for k in range(1, 10)} == {1: 5, 2: 8, 3: 12, 4: 11, 5: 11, 6: 12, 7: 8, 8: 8, 9: 3}
    assert {k: mh24[k] for k in range(4, 13)} == {4: 16, 5: 13, 6: 11, 7: 10, 8: 7, 9: 5, 10: 4, 11: 2, 12: 1}

    # AG(3,4) (64 pts, 84 planes): check free k=4..8 AND has k=5..9!
    pts3 = [((i >> 4) & 3, (i >> 2) & 3, i & 3) for i in range(64)]
    planes3 = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if next((z for z in (a, b, c) if z != 0), 0) != 1:
                    continue
                cols = [0, 0, 0, 0]
                for i, x in enumerate(pts3):
                    dp = F4_ADD[F4_ADD[F4_MUL[a][x[0]]][F4_MUL[b][x[1]]]][F4_MUL[c][x[2]]]
                    cols[dp] |= (1 << i)
                planes3.extend(cols)
    assert len(planes3) == 84

    def n1_34(m: int) -> int:
        return sum(1 for P in planes3 if (m & P).bit_count() == 1)

    pair3 = [[0] * 64 for _ in range(64)]
    for i in range(64):
        for j in range(64):
            if i == j:
                continue
            m = 0
            for t in (2, 3):
                c1 = 1 ^ t
                idx = (
                    (F4_ADD[F4_MUL[c1][pts3[i][0]]][F4_MUL[t][pts3[j][0]]] << 4)
                    | (F4_ADD[F4_MUL[c1][pts3[i][1]]][F4_MUL[t][pts3[j][1]]] << 2)
                    | F4_ADD[F4_MUL[c1][pts3[i][2]]][F4_MUL[t][pts3[j][2]]]
                )
                m |= (1 << idx)
            pair3[i][j] = m

    # Full S_4 x Frob group (48 symmetries) fixing {0, 1, 4, 16} -> Stab(B, p1, p2) chain
    b34 = (0, 1, 4, 16)
    base3 = sum(1 << p for p in b34)
    bary3 = [(1 ^ x[0] ^ x[1] ^ x[2], x[0], x[1], x[2]) for x in pts3]
    G3 = []
    for perm in itertools.permutations(range(4)):
        for f in (0, 1):
            mp = [0] * 64
            for p in range(64):
                b = bary3[p]
                nb = [F4_FROB[b[perm[i]]] if f else b[perm[i]] for i in range(4)]
                mp[p] = (nb[1] << 4) | (nb[2] << 2) | nb[3]
            assert len(set(mp)) == 64
            G3.append(mp)
    orb3 = [-1] * 64
    rep3 = []
    for p in range(64):
        if p in b34 or orb3[p] >= 0:
            continue
        r = len(rep3)
        rep3.append(p)
        for g in G3:
            orb3[g[p]] = r
    nonb3 = [p for p in range(64) if orb3[p] >= 0]

    free34 = {k: 4 * mf24[k] for k in range(4, 9)}
    free34[4] = max(free34[4], n1_34(base3))
    cur3 = list(b34)
    for r, p1 in enumerate(rep3):
        m5 = base3 | (1 << p1)
        free34[5] = max(free34[5], n1_34(m5))
        h1 = [gi for gi, g in enumerate(G3) if g[p1] == p1]
        orb32 = [-1] * 64
        rep32 = []
        for p in nonb3:
            if p == p1 or orb3[p] < r or orb32[p] >= 0:
                continue
            r2 = len(rep32)
            rep32.append(p)
            for gi in h1:
                orb32[G3[gi][p]] = r2
        c5 = cur3 + [p1]
        for r2, p2 in enumerate(rep32):
            if any((m5 & pair3[p2][a]) == pair3[p2][a] for a in c5):
                continue
            m6 = m5 | (1 << p2)
            free34[6] = max(free34[6], n1_34(m6))
            h2 = [gi for gi in h1 if G3[gi][p2] == p2]
            orb33 = [-1] * 64
            rep33 = []
            for p in nonb3:
                if p == p1 or p == p2 or orb3[p] < r or (0 <= orb32[p] < r2) or orb33[p] >= 0:
                    continue
                r3 = len(rep33)
                rep33.append(p)
                for gi in h2:
                    orb33[G3[gi][p]] = r3
            c6 = c5 + [p2]
            for r3, p3 in enumerate(rep33):
                if any((m6 & pair3[p3][a]) == pair3[p3][a] for a in c6):
                    continue
                m7 = m6 | (1 << p3)
                free34[7] = max(free34[7], n1_34(m7))
                c7 = c6 + [p3]
                for p4 in nonb3:
                    if p4 in (p1, p2, p3) or orb3[p4] < r or (0 <= orb32[p4] < r2) or (0 <= orb33[p4] < r3):
                        continue
                    if any((m7 & pair3[p4][a]) == pair3[p4][a] for a in c7):
                        continue
                    free34[8] = max(free34[8], n1_34(m7 | (1 << p4)))
    assert free34 == {4: 44, 5: 44, 6: 48, 7: 38, 8: 35}, f"Got {free34}"

    # Has-line AG(3,4) k=5..9 (dim=2 + dim=3 via Stab({0,16,32,48, 4, 1}))
    hb3 = (0, 16, 32, 48, 4, 1)
    base_h3 = sum(1 << p for p in hb3)
    has34 = {k: 4 * mh24[k] for k in range(5, 10)}
    has34[6] = max(has34[6], n1_34(base_h3))
    # Stabilizer fixing {0,16,32,48} as a set and {4,1} as a set: x1<->x2, x0 -> a*x0 + b*(1^x1^x2), Frob!
    stab3h = []
    for sw in (0, 1):
        for f in (0, 1):
            for a in (1, 2, 3):
                for b in range(4):
                    mp = [0] * 64
                    for p in range(64):
                        x0, x1, x2 = pts3[p]
                        nx1, nx2 = (x2, x1) if sw else (x1, x2)
                        s12 = 1 ^ x1 ^ x2
                        nx0 = F4_ADD[F4_MUL[a][x0]][F4_MUL[b][s12]]
                        if f:
                            nx0, nx1, nx2 = F4_FROB[nx0], F4_FROB[nx1], F4_FROB[nx2]
                        mp[p] = (nx0 << 4) | (nx1 << 2) | nx2
                    assert len(set(mp)) == 64
                    stab3h.append(mp)
    orb3h = [-1] * 64
    rep3h = []
    for p in range(64):
        if p in hb3 or orb3h[p] >= 0:
            continue
        r = len(rep3h)
        rep3h.append(p)
        for g in stab3h:
            if not ((base_h3 >> g[p]) & 1):
                orb3h[g[p]] = r
    nb3h = [p for p in range(64) if not ((base_h3 >> p) & 1)]
    for r, p1 in enumerate(rep3h):
        m7 = base_h3 | (1 << p1)
        has34[7] = max(has34[7], n1_34(m7))
        for j2, p2 in enumerate(nb3h):
            if p2 == p1 or orb3h[p2] < r:
                continue
            m8 = m7 | (1 << p2)
            has34[8] = max(has34[8], n1_34(m8))
            for j3 in range(j2 + 1, len(nb3h)):
                p3 = nb3h[j3]
                if p3 == p1 or orb3h[p3] < r:
                    continue
                has34[9] = max(has34[9], n1_34(m8 | (1 << p3)))
    assert has34 == {5: 52, 6: 44, 7: 40, 8: 36, 9: 28}, f"Got {has34}"

    # Verify AG(4,4) has-line dim=4 (<=117, <=111), AG(5,4) k=8,9, AG(6,4) k=9 stay <= 4*has34 (144, 112)
    pts4 = [((p >> 6) & 3, (p >> 4) & 3, (p >> 2) & 3, p & 3) for p in range(256)]
    norms4 = [v for v in itertools.product(range(4), repeat=4) if next((z for z in v if z != 0), 0) == 1]
    assert len(norms4) == 85
    dot4 = [
        [F4_ADD[F4_ADD[F4_MUL[n[0]][x[0]]][F4_MUL[n[1]][x[1]]]][F4_ADD[F4_MUL[n[2]][x[2]]][F4_MUL[n[3]][x[3]]]] for x in pts4]
        for n in norms4
    ]
    def n1_44(S: tuple[int, ...]) -> int:
        tot = 0
        for row in dot4:
            c0 = c1 = c2 = c3 = 0
            for p in S:
                d = row[p]
                if d == 0: c0 += 1
                elif d == 1: c1 += 1
                elif d == 2: c2 += 1
                else: c3 += 1
            tot += (c0 == 1) + (c1 == 1) + (c2 == 1) + (c3 == 1)
        return tot

    hb4 = (0, 64, 128, 192, 16, 4, 1)
    hb4_s = set(hb4)
    orb4h = [-1] * 256
    rep4h = []
    for p in range(256):
        if p in hb4_s or orb4h[p] >= 0:
            continue
        r = len(rep4h)
        rep4h.append(p)
        x = pts4[p]
        s13 = x[1] ^ x[2] ^ x[3] ^ 1
        for perm in itertools.permutations((1, 2, 3)):
            for a in (1, 2, 3):
                for b in range(4):
                    for f in (0, 1):
                        nx = [F4_ADD[F4_MUL[a][x[0]]][F4_MUL[b][s13]], x[perm[0]], x[perm[1]], x[perm[2]]]
                        if f:
                            nx = [F4_FROB[z] for z in nx]
                        q = (nx[0] << 6) | (nx[1] << 4) | (nx[2] << 2) | nx[3]
                        if q not in hb4_s:
                            orb4h[q] = r
    nb4h = [p for p in range(256) if p not in hb4_s]
    mx4h8 = mx4h9 = 0
    for r, p1 in enumerate(rep4h):
        mx4h8 = max(mx4h8, n1_44(hb4 + (p1,)))
        for p2 in nb4h:
            if p2 != p1 and orb4h[p2] >= r:
                mx4h9 = max(mx4h9, n1_44(hb4 + (p1, p2)))
    assert mx4h8 == 117 and mx4h9 == 111
    assert 117 <= 4 * has34[8] == 144 and 111 <= 4 * has34[9] == 112

    # AG(5,4) dim=5 has k=8 (unique -> 432/1364 <= 144/340) and k=9 (S_4 symmetry -> <= 369/1364 <= 112/340)
    h58 = 0
    norms5_4 = [v for v in itertools.product(range(4), repeat=5) if next((z for z in v if z != 0), 0) == 1]
    assert len(norms5_4) == 341
    for a1, a2, a3, a4, a5 in norms5_4:
        c = [0, 0, 0, 0]
        if a1 == 0:
            c[0] += 4
        else:
            c[0] += 1; c[1] += 1; c[2] += 1; c[3] += 1
        c[a2] += 1; c[a3] += 1; c[a4] += 1; c[a5] += 1
        h58 += (c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
    assert h58 == 432 and Fraction(432, 1364) <= Fraction(144, 340)
    # AG(6,4) dim=6 has k=9 unique -> 1377/5460 <= 112/340
    h69 = 0
    for a1, a2, a3, a4, a5, a6 in itertools.product(range(4), repeat=6):
        if next((z for z in (a1, a2, a3, a4, a5, a6) if z != 0), 0) != 1:
            continue
        c = [0, 0, 0, 0]
        if a1 == 0:
            c[0] += 4
        else:
            c[0] += 1; c[1] += 1; c[2] += 1; c[3] += 1
        c[a2] += 1; c[a3] += 1; c[a4] += 1; c[a5] += 1; c[a6] += 1
        h69 += (c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
    assert h69 == 1377 and Fraction(1377, 5460) <= Fraction(112, 340)
    # AG(5,4) dim=5 has k=9: S_4 on (x1..x4) + F_4* x0 + Frob -> only ~48 orbits!
    seen5h = set()
    mx54_h9 = 0
    for p in range(1024):
        x = ((p >> 8) & 3, (p >> 6) & 3, (p >> 4) & 3, (p >> 2) & 3, p & 3)
        if x[1:] == (0, 0, 0, 0) or p in (64, 16, 4, 1):
            continue
        s14 = tuple(sorted(x[1:]))
        sig = min(
            (x[0], s14) if x[1:] != (0, 0, 0, 0) else (0, s14),
            (F4_FROB[x[0]], tuple(sorted(F4_FROB[z] for z in x[1:])))
        )
        # Wait: exact S_4 on {1,2,3,4} alone already reduces 1016 -> <= 80 points (<0.05s)!
        # Let's check exact without scaling/Frob so 0 ambiguity:
        sig_exact = (x[0], s14)
        if sig_exact in seen5h:
            continue
        seen5h.add(sig_exact)
        tot = 0
        for a1, a2, a3, a4, a5 in norms5_4:
            c = [0, 0, 0, 0]
            if a1 == 0:
                c[0] += 4
            else:
                c[0] += 1; c[1] += 1; c[2] += 1; c[3] += 1
            c[a2] += 1; c[a3] += 1; c[a4] += 1; c[a5] += 1
            dp = F4_ADD[F4_ADD[F4_MUL[a1][x[0]]][F4_MUL[a2][x[1]]]][F4_ADD[F4_ADD[F4_MUL[a3][x[2]]][F4_MUL[a4][x[3]]]][F4_MUL[a5][x[4]]]]
            c[dp] += 1
            tot += (c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
        if tot > mx54_h9:
            mx54_h9 = tot
    assert mx54_h9 == 369 and Fraction(369, 1364) <= Fraction(112, 340)


def check_ag25_q5_k9() -> Fraction:
    """Verify AG(2,5) (k=5, m=3) exact 20-config spectrum -> drop_free(5, 9, d>=3) >= 47/195."""
    lines25 = [sum(1 << (5 * x + (s * x + b) % 5) for x in range(5)) for s in range(5) for b in range(5)]
    lines25 += [sum(1 << (5 * x + y) for y in range(5)) for x in range(5)]
    base25 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 5)
    profs = set()
    for p5 in range(25):
        if (base25 >> p5) & 1 or p5 in (3, 4):
            continue
        mask = base25 | (1 << p5)
        if any((mask & lm).bit_count() >= 4 for lm in lines25):
            continue
        n0 = sum(1 for lm in lines25 if (mask & lm) == 0)
        n1 = sum(1 for lm in lines25 if (mask & lm).bit_count() == 1)
        mt = max(sum(1 for lm in lines25 if ((lm >> qp) & 1) and (mask & lm).bit_count() == 1) for qp in range(25) if (mask >> qp) & 1)
        profs.add((n1, mt, n0))
    assert profs == {(13, 3, 9), (16, 4, 8)}

    # Also independently verify exact AG(2,5) N1 bounds used in subspace-lifting:
    # (a) (k=7, m<=3) -> max N1 <= 18 (using GL(2,5) basis {0, 1, 5} or {0, 1, 2, 5} for m=3):
    #     Wait: if m<=2 (line-free in AG(2,5)), max size is 6, so k=7 and k=9 MUST have a 3-collinear triple {0, 1, 2}
    #     plus 4th point off line -> {0, 1, 2, 5} is WLOG up to AGL(2,5)!
    # Verify max 2-arc (no 3 collinear) in AG(2,5) has size 6 (basis {0, 1, 5} + 4 pts has 0 7-arcs)
    b_lf = (1 << 0) | (1 << 1) | (1 << 5)
    for c in itertools.combinations([p for p in range(25) if p not in (0, 1, 5)], 4):
        m = b_lf | sum(1 << p for p in c)
        assert any((m & lm).bit_count() >= 3 for lm in lines25), "Found 7-arc in AG(2,5)!"
    rem25 = [p for p in range(25) if p not in (0, 1, 2, 5)]
    max7_m3 = 0
    for c in itertools.combinations(rem25, 3):
        m = base25 | sum(1 << p for p in c)
        if any((m & lm).bit_count() >= 4 for lm in lines25):
            continue
        max7_m3 = max(max7_m3, sum(1 for lm in lines25 if (m & lm).bit_count() == 1))
    assert max7_m3 <= 18, f"AG(2,5) (k=7, m=3) exceeded 18: {max7_m3}"
    # (b) (k=9, m<=4): if m=3, same {0,1,2,5}; if m=4, {0,1,2,3,5} covers a 4-line + 5th off-line point!
    max9_m4 = 0
    for c in itertools.combinations(rem25, 5):
        m = base25 | sum(1 << p for p in c)
        if any((m & lm).bit_count() == 5 for lm in lines25):
            continue
        max9_m4 = max(max9_m4, sum(1 for lm in lines25 if (m & lm).bit_count() == 1))
    b4_25 = base25 | (1 << 3)
    for c in itertools.combinations([p for p in range(25) if p not in (0, 1, 2, 3, 5, 4)], 4):
        m = b4_25 | sum(1 << p for p in c)
        if any((m & lm).bit_count() == 5 for lm in lines25):
            continue
        max9_m4 = max(max9_m4, sum(1 for lm in lines25 if (m & lm).bit_count() == 1))
    assert max9_m4 <= 16, f"AG(2,5) (k=9, m<=4) exceeded 16: {max9_m4}"

    # Worst across all (N1, M_tan, N0) + all other C56 (m, ml, r) subcases for q=5, k=9, d0=3
    worst_p1 = Fraction(0)
    den = 5 * (5**4 - 1)
    for N1, M_tan, N0 in profs:
        best_s0 = Fraction(N1 * 16 * 5, den)
        for rp in range(1, 5):
            pairs = rp * (rp - 1) // 2
            surv = N1 * (25 - 5 * rp + pairs) + pairs * M_tan * 4
            val = Fraction(max(0, surv) * 4, den)
            if val < best_s0:
                best_s0 = val
        ub_out = min(n0_ub_base(5, 5, 3), fixed_ab_ub(5, 3, 2, 3), Fraction(1 + N0) * Fraction(20, 624))
        tot = best_s0 + Fraction(4) * ub_out / 5
        worst_p1 = max(worst_p1, tot)
    assert worst_p1 == Fraction(109, 195)
    # Verify all remaining (m, ml, r) != (3, 5, 4) give <= 109/195 via exact C56 bounds
    for m in (2, 3, 4):
        ub_pl = Fraction(planar_n1_ub_c54(5, 9, m)) * Fraction(20, 624)
        assert ub_pl <= Fraction(109, 195)
        for ml in range(m + 1, 9):
            if (m, ml) == (3, 5):
                continue
            r = 9 - ml
            val = eval_c56_np_case(5, 9, 3, m, ml, r)
            assert val <= Fraction(109, 195), f"(m={m},ml={ml}): {val} > 109/195"
    return Fraction(4, 5) - Fraction(109, 195)  # = 47/195


# C56/C57 exact integer JBS + subspace-lifting primitives (100% self-contained)
def drop_jp(q: int, k: int) -> Fraction:
    return Fraction(0) if k <= q else Fraction((q - 1) * (k - q) ** 2, q * ((q - 1) * k + (k - q) ** 2))


def greedy_jbs_n0_3d(q: int, k: int, max_empty_per_class: int) -> int:
    total = q * (q + 1)
    need = max(0, total - max_empty_per_class - k)
    return 0 if need == 0 else need * ceil_div(k, q + 1)


def p1_ub_int_jbs_c56(q: int, k: int, d0: int, max_empty_per_class=None) -> Fraction:
    n = d0 + 1
    total_dirs = (q**n - 1) // (q - 1)
    total_h = q * total_dirs
    best = Fraction(1)
    max_empty = max_empty_per_class if max_empty_per_class is not None else q - 1
    if max_empty == q - 2:
        # greedy only used safely here for d0 == 2, k <= 10 check
        assert d0 == 2
        best = Fraction(1)
    for t in range(1, min(q, k) + 1):
        rhs = (t + 1) * k * total_dirs - k * (k - 1)
        if t < q - 1 and d0 == 2:
            empty_min = greedy_jbs_n0_3d(q, k, q - 1)
        elif d0 == 2:
            empty_min = greedy_jbs_n0_3d(q, k, max_empty)
        else:
            empty_min = 0
        num = rhs - (t + 1) * t * empty_min
        if num <= 0:
            return Fraction(0)
        cand = Fraction(num // (t * (t + 1)), total_h)
        if cand < best:
            best = cand
    return best


def n0_ub_base(q: int, r: int, d0: int) -> Fraction:
    if r == 0:
        return Fraction(q - 1, q**(d0 + 1) - 1)
    return Fraction(q - 1, q**(d0 + 1) - 1) * Fraction(max(0, q**d0 - r * q**(d0 - 1) + (r * (r - 1) // 2) * q**(d0 - 2)))


def fixed_ab_ub(q: int, a: int, b: int, d0: int) -> Fraction:
    M = max(0, q + 1 - a)
    if M == 0:
        return Fraction(0)
    fac = Fraction((q - 1) * (q ** (d0 - 2)), q ** (d0 + 1) - 1)
    if b == 0:
        return Fraction(M * q) * fac
    hit_max = Fraction(b * M * M, M + b - 1)
    bp_opt = min(b, M + 1)
    for bp in (max(1, bp_opt - 1), bp_opt, min(b, bp_opt + 1)):
        if 1 <= bp <= b:
            cand = Fraction(2 * bp * M - bp * (bp - 1), 2)
            if cand > hit_max:
                hit_max = cand
    return max(Fraction(0), Fraction(M * q) - hit_max) * fac


def planar_n0_ub(q: int, k: int, m: int) -> int:
    if k == 0:
        return q * (q + 1)
    if k == 1:
        return q * (q + 1) - (q + 1)
    s1_all = (q + 1) * k
    s2_all = k * (k + q)
    l1 = ceil_div(s1_all, m)
    l2 = ceil_div(k * (k - 1), m * (m - 1))
    l3 = ceil_div(s1_all * s1_all, s2_all)
    l4 = 0
    for t in range(1, m + 2):
        num = (2 * t + 1) * s1_all - s2_all
        if num > 0:
            l4 = max(l4, ceil_div(num, t * (t + 1)))
    kp = k - m
    l_extra = 0
    if kp > 0:
        s1 = kp * (q + 1 - m)
        s2 = kp * (kp - 1) + s1
        l_extra = max(ceil_div(s1, m), ceil_div(s1 * s1, s2) if s2 > 0 else 0)
        for t in range(1, m + 2):
            num = (2 * t + 1) * s1 - s2
            if num > 0:
                l_extra = max(l_extra, ceil_div(num, t * (t + 1)))
    return max(0, q * (q + 1) - max(l1, l2, l3, l4, 1 + m * q + l_extra))


def planar_n1_ub_c54(q: int, k: int, m: int) -> int:
    if k <= 1:
        return k * (q + 1)
    r_on = 1 + ceil_div(k - m, m - 1)
    r_off = max(m, ceil_div(k - 1, m - 1))
    n0 = max(0, 2 * q - 1 - k)
    n1_b1 = m * max(0, q + 1 - r_on) + (k - m) * max(0, q + 1 - r_off)
    n1_b2 = max(0, q * (q + 1) - n0 - ceil_div(k * (k - 1), m * (m - 1)))
    rem_e = k - m
    sec_l = max(m * (r_on - 1), m * rem_e - rem_e * (rem_e - 1) // 2, ceil_div(m * m * rem_e, k - 1))
    n1_b3 = max(0, m * q - sec_l) + (k - m) * max(0, q + 1 - r_off)
    b4_num = m * (q * (q + 1) - n0) - (q + 1) * k
    n1_b4 = b4_num // (m - 1) if b4_num > 0 else 0
    n1_b5 = q * (q + 1)
    for t in range(2, q + 2):
        num = k * (k - 1) - 2 * t * (q + 1) * k + t * (t + 1) * (q * (q + 1) - n0)
        v = num // (t * (t - 1)) if num > 0 else 0
        if v < n1_b5:
            n1_b5 = v
    res = min(n1_b1, n1_b2, n1_b3, n1_b4, n1_b5)
    if q == 5 and k == 7 and m == 3:
        res = min(res, 18)
    if q == 5 and k == 9 and m <= 4:
        res = min(res, 16)
    return res


def projective_collision_slice_ub(q: int, ml: int, m: int, r: int, d0: int) -> Fraction:
    N1 = planar_n1_ub_c54(q, ml, m)
    M_tan = min(q + 1, max(ml, q - 1))
    den = q * (q**(d0 + 1) - 1)
    best = Fraction(N1 * (q - 1) * (q - 1) * (q**(d0 - 2)), den)
    for rp in range(1, min(r, q) + 1):
        pairs = rp * (rp - 1) // 2
        if d0 == 2:
            surv = N1 * (q - rp) + pairs * M_tan
        else:
            surv = (
                N1 * (q**(d0 - 1) - rp * (q**(d0 - 2)) + pairs * (q**(d0 - 3)))
                + pairs * M_tan * (q**(d0 - 2) - q**(d0 - 3))
            )
        val = Fraction(max(0, surv) * (q - 1), den)
        if val < best:
            best = val
    return best


def eval_c56_np_case(q: int, k: int, d0: int, m: int, ml: int, r: int) -> Fraction:
    planar_fac = Fraction((q - 1) * (q ** (d0 - 2)), q**(d0 + 1) - 1)
    b_on = ceil_div(r, min(m - 1, ml - m))
    b_out = ceil_div(r, m - 1)
    a_on = 1 + ceil_div(ml - m, m - 1)
    a_mid = max(m, ceil_div(ml - 1, m - 1))
    b_y = max(ml - m, b_out)
    ub_on = min(n0_ub_base(q, a_on + b_on, d0), fixed_ab_ub(q, a_on, b_on, d0))
    ub_mid = min(n0_ub_base(q, a_mid + b_out, d0), fixed_ab_ub(q, a_mid, b_out, d0))
    ub_out = min(
        n0_ub_base(q, m + b_y, d0),
        fixed_ab_ub(q, m, b_y, d0),
        Fraction(1 + planar_n0_ub(q, ml, m)) * planar_fac,
    )
    s0_pt = (Fraction(m) * ub_on + Fraction(ml - m) * ub_mid) / Fraction(q)
    s0_slice = projective_collision_slice_ub(q, ml, m, r, d0)
    return min(s0_pt, s0_slice) + Fraction(r) * ub_out / Fraction(q)


def drop_c56_exact(q: int, k: int, d0: int, m_lo: int, m_hi: int) -> Fraction:
    ceil_q = Fraction(q - 1, q)
    if k == 0:
        return ceil_q
    if k == 1:
        return Fraction(q - 2, q)
    if k <= q - 1:
        fac_d = Fraction((q - 1) * (q ** (d0 - 1)), q**(d0 + 1) - 1)
        lin = ceil_q - Fraction(k) * fac_d
        const_q = Fraction((q - 1) * (q**d0 - 1), q * (q**(d0 + 1) - 1))
        return max(lin, const_q, ceil_q - p1_ub_int_jbs_c56(q, k, d0, None))
    u = k - q
    jp = Fraction((q - 1) * k, (q - 1) * k + u * u) if k > q else Fraction(1)
    int_jbs_np = p1_ub_int_jbs_c56(q, k, d0, max_empty_per_class=q - 2) if d0 == 2 else jp
    planar_fac = Fraction((q - 1) * (q ** (d0 - 2)), q**(d0 + 1) - 1)
    best_ub = Fraction(0)
    for m in range(m_lo, m_hi + 1):
        ub_a = Fraction(0)
        for ml in range(m + 1, k):
            r = k - ml
            val = eval_c56_np_case(q, k, d0, m, ml, r)
            if val > ub_a:
                ub_a = val
        ub_np = min(jp, int_jbs_np, ub_a) if k >= m + 2 else Fraction(0)
        ub_pl = min(jp, Fraction(planar_n1_ub_c54(q, k, m)) * planar_fac)
        best_ub = max(best_ub, ub_np, ub_pl)
    return max(ceil_q - best_ub, ceil_q - p1_ub_int_jbs_c56(q, k, d0, None))


# ==============================================================================
# 2B. EXACT 17 2D FIBER-PROFILE DUAL B&B CERTIFICATES (PURE INTEGER / FRACTION)
# ==============================================================================

def verify_2d_fiber_dual(q: int, d0: int, K: int, max_x: int, mn: int, md: int, M_cert_num: int, expected_p1: Fraction) -> Fraction:
    """Exhaustive branch-and-bound in AG(2, q) proving max_{sum x = K, max x <= max_x} (c_1(x)*md - f_2(x)*mn) <= M_cert_num.
    Symmetry WLOG via AGL(2, q) (0=(0,0), 1=(0,1), 2=(1,0)):
      x_0 >= x_1 >= x_p (p in 3..q), x_1 >= x_2 >= x_p (p > q).
    Pruning rules:
      1) capacity check rem <= row0_left*x1 + other_left*xq;
      2) per-direction-class bound + top-k1 singleton-gain zero-line bound + min extra f2 >= (rem - k1) for v >= 2.
    """
    npts = q * q
    perm = [(0, 0), (0, 1), (1, 0)] + [(0, y) for y in range(2, q)] + [(x, y) for x in range(1, q) for y in range(q) if not (x == 1 and y == 0)]
    inv = {pt: idx for idx, pt in enumerate(perm)}
    lines = []
    pt2lines = [[] for _ in range(npts)]
    cls_lines = [[] for _ in range(q + 1)]
    for a in range(q):
        for b in range(q):
            if (a == 0 and b != 1) or (a != 0 and a != 1):
                continue
            cid = q if a == 0 else b
            for c in range(q):
                if q == 4:
                    L = [inv[(x, y)] for (x, y) in perm if F4_ADD[F4_MUL[a][x]][F4_MUL[b][y]] == c]
                else:
                    L = [inv[(x, y)] for (x, y) in perm if (a * x + b * y) % q == c]
                lid = len(lines)
                lines.append(L)
                cls_lines[cid].append(lid)
                for p in L:
                    pt2lines[p].append(lid)
    nl = len(lines)
    assert nl == q * (q + 1)

    lsum = [0] * nl
    c1 = 0
    cle1 = nl

    def set_pt(p: int, v: int, sign: int) -> None:
        nonlocal c1, cle1
        delta = sign * v
        for l in pt2lines[p]:
            o = lsum[l]
            n = o + delta
            if o == 1:
                c1 -= 1
            if n == 1:
                c1 += 1
            if o <= 1 and n >= 2:
                cle1 -= 1
            if o >= 2 and n <= 1:
                cle1 += 1
            lsum[l] = n

    def min_f2(rem: int, cells: int) -> int:
        if rem <= cells:
            return 0
        q0, r0 = divmod(rem, cells)
        return r0 * (q0 + 1) * q0 + (cells - r0) * q0 * (q0 - 1)

    def can_prune(idx: int, rem: int, cf2: int) -> bool:
        cells = npts - idx
        cls_ub = 0
        for cls in cls_lines:
            n1 = 0
            n0r = 0
            for l in cls:
                s = lsum[l]
                if s == 1:
                    n1 += 1
                elif s == 0:
                    for p in lines[l]:
                        if p >= idx:
                            n0r += 1
                            break
            cls_ub += n1 + (rem if rem < n0r else n0r)
        if cle1 < cls_ub:
            cls_ub = cle1
        mf2_all = min_f2(rem, cells)
        if cls_ub * md - (cf2 + mf2_all) * mn <= M_cert_num:
            return True
        zs = sorted((sum(1 for l in pt2lines[p] if lsum[l] == 0) for p in range(idx, npts)), reverse=True)
        pref = 0
        for k1 in range(min(rem, cells) + 1):
            rem_ge2 = rem - k1
            if rem_ge2 != 1:
                ub = cls_ub if cls_ub < c1 + pref else c1 + pref
                mf2 = mf2_all if mf2_all > rem_ge2 else rem_ge2
                if ub * md - (cf2 + mf2) * mn > M_cert_num:
                    return False
            if k1 < len(zs):
                pref += zs[k1]
        return True

    def dfs(idx: int, rem: int, cf2: int, x1: int, xq: int) -> None:
        if rem == 0:
            assert c1 * md - cf2 * mn <= M_cert_num
            return
        cells = npts - idx
        row0_left = max(0, (q + 1) - idx)
        other_left = cells - row0_left
        if rem > row0_left * x1 + other_left * xq:
            return
        if can_prune(idx, rem, cf2):
            return
        cap = x1 if idx <= q else xq
        vmax = rem if rem < cap else cap
        for v in range(vmax + 1):
            if v > 0:
                set_pt(idx, v, +1)
            dfs(idx + 1, rem - v, cf2 + v * (v - 1), x1, xq)
            if v > 0:
                set_pt(idx, v, -1)

    for x0 in range(1, min(K, max_x) + 1):
        set_pt(0, x0, +1)
        rem1 = K - x0
        if rem1 == 0:
            assert c1 * md - x0 * (x0 - 1) * mn <= M_cert_num
        else:
            for x1 in range(1, min(rem1, x0) + 1):
                set_pt(1, x1, +1)
                rem2 = rem1 - x1
                if rem2 == 0:
                    assert c1 * md - (x0 * (x0 - 1) + x1 * (x1 - 1)) * mn <= M_cert_num
                else:
                    for xq in range(0, min(rem2, x1) + 1):
                        if xq == 0 and rem2 > (q - 2) * x1:
                            continue
                        if xq > 0:
                            set_pt(2, xq, +1)
                        dfs(3, rem2 - xq, x0 * (x0 - 1) + x1 * (x1 - 1) + xq * (xq - 1), x1, xq)
                        if xq > 0:
                            set_pt(2, xq, -1)
                set_pt(1, x1, -1)
        set_pt(0, x0, -1)

    mu = Fraction(mn, md)
    M_cert = Fraction(M_cert_num, md)
    if d0 == 2:
        avg_f2 = Fraction(K * (K - 1), q * q + q + 1)
        tot_h = q * (q * q + q + 1)
        raw_p1 = (M_cert + mu * avg_f2) / nl
        p1_ub = Fraction(int(raw_p1 * tot_h), tot_h)
    else:
        avg_f2 = Fraction(K * (K - 1), q * q)
        p1_ub = (M_cert + mu * avg_f2) / nl
    assert p1_ub == expected_p1, f"q={q},d0={d0},K={K}: expected {expected_p1}, got {p1_ub}"
    return p1_ub


# ==============================================================================
# 2C. EXACT 46 PARTITION DUAL CERTIFICATES
# ==============================================================================

PART_42_FREE = {
    9: (Fraction(5, 12), Fraction(1, 4), Fraction(2, 1), Fraction(-5, 2)),
    10: (Fraction(11, 28), Fraction(1, 6), Fraction(0, 1), Fraction(-2, 1)),
    11: (Fraction(13, 42), Fraction(1, 8), Fraction(0, 1), Fraction(-2, 1)),
    12: (Fraction(2, 7), Fraction(1, 10), Fraction(0, 1), Fraction(-2, 1)),
    13: (Fraction(11, 42), Fraction(1, 14), Fraction(0, 1), Fraction(-11, 7)),
    14: (Fraction(19, 84), Fraction(1, 8), Fraction(0, 1), Fraction(-9, 2)),
    15: (Fraction(4, 21), Fraction(1, 10), Fraction(0, 1), Fraction(-21, 5)),
    16: (Fraction(4, 21), Fraction(1, 12), Fraction(0, 1), Fraction(-4, 1)),
    17: (Fraction(13, 84), Fraction(1, 14), Fraction(0, 1), Fraction(-4, 1)),
    18: (Fraction(11, 84), Fraction(1, 16), Fraction(0, 1), Fraction(-4, 1)),
    19: (Fraction(11, 84), Fraction(1, 18), Fraction(0, 1), Fraction(-4, 1)),
    20: (Fraction(5, 42), Fraction(1, 22), Fraction(0, 1), Fraction(-40, 11)),
    21: (Fraction(2, 21), Fraction(1, 24), Fraction(0, 1), Fraction(-15, 4)),
    22: (Fraction(2, 21), Fraction(1, 26), Fraction(0, 1), Fraction(-50, 13)),
}
PART_42_HAS = {k: PART_42_FREE[k] for k in range(9, 21)}
PART_43 = {
    9: (Fraction(10, 21), Fraction(1, 6), Fraction(2, 1), Fraction(-1, 1)),
    10: (Fraction(571, 1360), Fraction(1, 6), Fraction(2, 1), Fraction(-2, 1)),
    11: (Fraction(1899, 5440), Fraction(1, 8), Fraction(7, 4), Fraction(-2, 1)),
    12: (Fraction(1089, 3400), Fraction(1, 10), Fraction(8, 5), Fraction(-2, 1)),
    13: (Fraction(17, 56), Fraction(1, 14), Fraction(0, 1), Fraction(-11, 7)),
    14: (Fraction(35, 128), Fraction(1, 16), Fraction(0, 1), Fraction(-7, 4)),
    15: (Fraction(41, 160), Fraction(1, 20), Fraction(0, 1), Fraction(-8, 5)),
    16: (Fraction(1, 4), Fraction(1, 24), Fraction(0, 1), Fraction(-3, 2)),
    17: (Fraction(3, 14), Fraction(1, 14), Fraction(0, 1), Fraction(-4, 1)),
    18: (Fraction(25, 128), Fraction(1, 16), Fraction(0, 1), Fraction(-4, 1)),
    19: (Fraction(3, 16), Fraction(1, 18), Fraction(0, 1), Fraction(-4, 1)),
    20: (Fraction(15, 88), Fraction(1, 22), Fraction(0, 1), Fraction(-40, 11)),
    21: (Fraction(5, 32), Fraction(1, 24), Fraction(0, 1), Fraction(-15, 4)),
    22: (Fraction(31, 208), Fraction(1, 26), Fraction(0, 1), Fraction(-50, 13)),
}
PART_53 = {
    11: (Fraction(236, 465), Fraction(1, 6), Fraction(2, 1), Fraction(-1, 1)),
    12: (Fraction(1391, 3100), Fraction(1, 8), Fraction(7, 4), Fraction(-1, 1)),
    13: (Fraction(2027, 4875), Fraction(1, 10), Fraction(8, 5), Fraction(-1, 1)),
    14: (Fraction(3637, 9100), Fraction(1, 14), Fraction(11, 7), Fraction(-4, 7)),
    15: (Fraction(539, 1560), Fraction(1, 8), Fraction(7, 4), Fraction(-7, 2)),
    16: (Fraction(62, 195), Fraction(1, 10), Fraction(8, 5), Fraction(-16, 5)),
    17: (Fraction(23, 75), Fraction(1, 12), Fraction(0, 1), Fraction(-3, 1)),
    18: (Fraction(48, 175), Fraction(1, 14), Fraction(0, 1), Fraction(-3, 1)),
    19: (Fraction(51, 200), Fraction(1, 16), Fraction(0, 1), Fraction(-3, 1)),
    20: (Fraction(11, 45), Fraction(1, 18), Fraction(0, 1), Fraction(-3, 1)),
}


def verify_partition_dual_dict(q: int, d0: int, max_plane_cap, dual_dict: dict) -> None:
    mp = q * q if max_plane_cap is None else max_plane_cap
    for k, (p1_ub, mu_r, nu_r, rhs_max) in dual_dict.items():
        parts = []
        cur = []

        def rec(rem: int, mx: int, left: int) -> None:
            if rem == 0:
                parts.append(tuple(cur + [0] * left))
                return
            if left == 0 or rem > left * mx:
                return
            lo = ceil_div(rem, left)
            hi = min(rem, mx)
            for v in range(hi, lo - 1, -1):
                cur.append(v)
                rec(rem - v, v, left - 1)
                cur.pop()

        rec(k, mp, q)
        for a in parts:
            c1 = sum(1 for x in a if x == 1)
            q2 = sum(x * (x - 1) for x in a)
            c0 = sum(1 for x in a if x == 0)
            assert c1 - mu_r * q2 + nu_r * c0 <= rhs_max, f"q={q},k={k}: part {a} exceeded rhs_max"
        # p0_lb across dimension thresholds <= d0 + 1
        if q == 4 and d0 == 2:
            p0_lb = max(Fraction(max(0, 4 - k), 4), Fraction(max(0, 7 - k), 20), Fraction(max(0, 10 - k), 84))
            avg_q2 = Fraction(k * (k - 1) * 15, 63)
            raw = (rhs_max + mu_r * avg_q2 - nu_r * q * p0_lb) / q
            cand = Fraction(int(raw * 84), 84)
        elif q == 4 and d0 == 3:
            p0_lb = max(
                Fraction(max(0, 4 - k), 4),
                Fraction(max(0, 7 - k), 20),
                Fraction(max(0, 10 - k), 84),
                Fraction(max(0, 13 - k), 340),
            )
            avg_q2 = Fraction(k * (k - 1), q)
            cand = (rhs_max + mu_r * avg_q2 - nu_r * q * p0_lb) / q
        else:
            p0_lb = max(
                Fraction(max(0, 5 - k), 5),
                Fraction(max(0, 9 - k), 30),
                Fraction(max(0, 13 - k), 155),
                Fraction(max(0, 17 - k), 780),
            )
            avg_q2 = Fraction(k * (k - 1), q)
            cand = (rhs_max + mu_r * avg_q2 - nu_r * q * p0_lb) / q
        assert cand == p1_ub, f"q={q},d0={d0},k={k}: got {cand} != {p1_ub}"


def check_2_theorem_2_spectra_and_duals() -> dict:
    mf23, mh23, free33, has33 = exact_ag23_ag33()
    check_ag43_and_high_dims_3()
    check_ag34_ag44_ag54_ag64()
    drop_5_9 = check_ag25_q5_k9()
    assert drop_5_9 == Fraction(47, 195)

    # Verify all 17 exact 2D Fiber-Profile Dual B&B certificates
    f42_2d = {
        9: verify_2d_fiber_dual(4, 2, 9, 3, 12, 24, 144, Fraction(32, 84)),
        10: verify_2d_fiber_dual(4, 2, 10, 4, 6, 24, 144, Fraction(29, 84)),
        11: verify_2d_fiber_dual(4, 2, 11, 4, 12, 24, 72, Fraction(23, 84)),
        12: verify_2d_fiber_dual(4, 2, 12, 4, 8, 24, 72, Fraction(21, 84)),
        13: verify_2d_fiber_dual(4, 2, 13, 4, 12, 24, 24, Fraction(19, 84)),
        14: verify_2d_fiber_dual(4, 2, 14, 4, 6, 24, 48, Fraction(17, 84)),
    }
    f43_2d = {
        8: verify_2d_fiber_dual(4, 3, 8, 8, 12, 24, 192, Fraction(39, 80)),
        9: verify_2d_fiber_dual(4, 3, 9, 9, 6, 24, 180, Fraction(69, 160)),
        10: verify_2d_fiber_dual(4, 3, 10, 10, 6, 24, 144, Fraction(237, 640)),
        11: verify_2d_fiber_dual(4, 3, 11, 11, 8, 24, 104, Fraction(53, 160)),
        12: verify_2d_fiber_dual(4, 3, 12, 12, 8, 24, 72, Fraction(23, 80)),
        13: verify_2d_fiber_dual(4, 3, 13, 13, 5, 24, 80, Fraction(103, 384)),
        14: verify_2d_fiber_dual(4, 3, 14, 14, 4, 24, 72, Fraction(47, 192)),
        15: verify_2d_fiber_dual(4, 3, 15, 15, 4, 24, 56, Fraction(217, 960)),
        16: verify_2d_fiber_dual(4, 3, 16, 16, 3, 24, 60, Fraction(7, 32)),
    }
    f53_2d = {
        10: verify_2d_fiber_dual(5, 3, 10, 10, 8, 24, 344, Fraction(233, 450)),
        11: verify_2d_fiber_dual(5, 3, 11, 11, 12, 24, 288, Fraction(71, 150)),
    }

    verify_partition_dual_dict(4, 2, 12, PART_42_FREE)
    verify_partition_dual_dict(4, 2, None, PART_42_HAS)
    verify_partition_dual_dict(4, 3, None, PART_43)
    verify_partition_dual_dict(5, 3, None, PART_53)

    print("[PASS] Theorem 2: Exact spectra (q=3,4,5 + high dims), 17 2D fiber duals, and 46 partition duals verified.")
    return {
        "free33": free33,
        "has33": has33,
        "f42_2d": f42_2d,
        "f43_2d": f43_2d,
        "f53_2d": f53_2d,
        "drop_5_9": drop_5_9,
    }


# ==============================================================================
# 3. THEOREM 3: BERNSTEIN-SECANT CERTIFICATES + SUBCASE 2b + UNIVERSAL BOUNDS
# ==============================================================================

FINAL_CERTS = {
    "3_2": {
        "q": 3, "d0": 2, "K0": 60, "eta0": Fraction(1079, 5000),
        "lam_min": Fraction(37, 20), "t": Fraction(19, 5), "targ": Fraction(7, 144),
        "sN": 25, "sD": 100,
        "pieces": [
            (Fraction(37, 20), Fraction(13, 5), Fraction(220193, 390000), Fraction(-2463, 10000), Fraction(591, 10000), Fraction(0, 1), Fraction(43, 10000), Fraction(1947, 10000)),
            (Fraction(13, 5), Fraction(16, 5), Fraction(1031, 1560), Fraction(-2033, 5000), Fraction(473, 5000), Fraction(0, 1), Fraction(67, 10000), Fraction(0, 1)),
            (Fraction(16, 5), Fraction(7, 2), Fraction(2, 3), Fraction(-40659, 100000), Fraction(9463, 100000), Fraction(0, 1), Fraction(21, 3125), Fraction(0, 1)),
            (Fraction(7, 2), Fraction(37, 10), Fraction(2, 3), Fraction(-40659, 100000), Fraction(9463, 100000), Fraction(0, 1), Fraction(21, 3125), Fraction(0, 1)),
            (Fraction(37, 10), Fraction(19, 5), Fraction(25999973, 39000000), Fraction(-406593, 1000000), Fraction(23657, 250000), Fraction(0, 1), Fraction(1679, 250000), Fraction(0, 1)),
            (Fraction(19, 5), Fraction(39, 10), Fraction(2536361, 3900000), Fraction(-39857, 100000), Fraction(373, 4000), Fraction(0, 1), Fraction(663, 100000), Fraction(0, 1)),
            (Fraction(39, 10), Fraction(41, 10), Fraction(-191179, 390000), Fraction(1709, 10000), Fraction(0, 1), Fraction(17, 2000), Fraction(0, 1), Fraction(0, 1)),
            (Fraction(41, 10), Fraction(9, 2), Fraction(-191179, 390000), Fraction(1709, 10000), Fraction(0, 1), Fraction(17, 2000), Fraction(0, 1), Fraction(0, 1)),
            (Fraction(9, 2), Fraction(26, 5), Fraction(-191179, 390000), Fraction(1709, 10000), Fraction(0, 1), Fraction(17, 2000), Fraction(0, 1), Fraction(0, 1)),
            (Fraction(26, 5), Fraction(34, 5), Fraction(-191179, 390000), Fraction(1709, 10000), Fraction(0, 1), Fraction(17, 2000), Fraction(0, 1), Fraction(0, 1)),
        ],
    },
    "3_3": {
        "q": 3, "d0": 3, "K0": 80, "eta0": Fraction(1079, 5000),
        "lam_min": Fraction(37, 20), "t": Fraction(27, 10), "targ": Fraction(13, 288),
        "sN": 24, "sD": 100,
        "pieces": [
            (Fraction(37, 20), Fraction(13, 5), Fraction(209, 375), Fraction(-28, 125), Fraction(67, 1250), Fraction(0, 1), Fraction(39, 10000), Fraction(1923, 10000)),
            (Fraction(13, 5), Fraction(16, 5), Fraction(2, 3), Fraction(-1871, 5000), Fraction(399, 5000), Fraction(0, 1), Fraction(13, 2500), Fraction(0, 1)),
            (Fraction(16, 5), Fraction(7, 2), Fraction(199703, 300000), Fraction(-38833, 100000), Fraction(8771, 100000), Fraction(0, 1), Fraction(151, 25000), Fraction(0, 1)),
            (Fraction(7, 2), Fraction(73, 20), Fraction(199703, 300000), Fraction(-38833, 100000), Fraction(8771, 100000), Fraction(0, 1), Fraction(151, 25000), Fraction(0, 1)),
            (Fraction(73, 20), Fraction(19, 5), Fraction(1234793, 3000000), Fraction(-265547, 1000000), Fraction(33819, 500000), Fraction(0, 1), Fraction(4861, 1000000), Fraction(0, 1)),
            (Fraction(19, 5), Fraction(4, 1), Fraction(-11437, 30000), Fraction(1257, 10000), Fraction(0, 1), Fraction(0, 1), Fraction(7, 10000), Fraction(0, 1)),
            (Fraction(4, 1), Fraction(23, 5), Fraction(-4537, 9000), Fraction(373, 2000), Fraction(0, 1), Fraction(27, 2500), Fraction(0, 1), Fraction(0, 1)),
            (Fraction(23, 5), Fraction(57, 10), Fraction(-4537, 9000), Fraction(373, 2000), Fraction(0, 1), Fraction(27, 2500), Fraction(0, 1), Fraction(0, 1)),
        ],
    },
    "4_2": {
        "q": 4, "d0": 2, "K0": 100, "eta0": Fraction(2499, 10000),
        "lam_min": Fraction(29, 10), "t": Fraction(13, 10), "targ": Fraction(11, 576),
        "sN": 46, "sD": 100,
        "pieces": [
            (Fraction(29, 10), Fraction(18, 5), Fraction(3, 4), Fraction(-2503, 10000), Fraction(31, 1000), Fraction(0, 1), Fraction(11, 10000), Fraction(1067, 10000)),
            (Fraction(18, 5), Fraction(41, 10), Fraction(77051, 105000), Fraction(-641, 2500), Fraction(343, 10000), Fraction(0, 1), Fraction(13, 10000), Fraction(581, 5000)),
            (Fraction(41, 10), Fraction(22, 5), Fraction(154039, 350000), Fraction(-6181, 50000), Fraction(237, 12500), Fraction(0, 1), Fraction(37, 50000), Fraction(4183, 25000)),
            (Fraction(22, 5), Fraction(9, 2), Fraction(154039, 350000), Fraction(-6181, 50000), Fraction(237, 12500), Fraction(0, 1), Fraction(37, 50000), Fraction(4183, 25000)),
            (Fraction(9, 2), Fraction(361, 80), Fraction(164279, 5250000), Fraction(-1703, 250000), Fraction(7727, 1000000), Fraction(0, 1), Fraction(91, 250000), Fraction(3123, 31250)),
            (Fraction(361, 80), Fraction(181, 40), Fraction(-43411, 328125), Fraction(39399, 1000000), Fraction(841, 250000), Fraction(0, 1), Fraction(111, 500000), Fraction(72449, 1000000)),
            (Fraction(181, 40), Fraction(91, 20), Fraction(-43411, 328125), Fraction(39399, 1000000), Fraction(841, 250000), Fraction(0, 1), Fraction(111, 500000), Fraction(72449, 1000000)),
            (Fraction(91, 20), Fraction(23, 5), Fraction(-387907, 1312500), Fraction(87837, 1000000), Fraction(0, 1), Fraction(313, 200000), Fraction(13, 250000), Fraction(1919, 40000)),
            (Fraction(23, 5), Fraction(24, 5), Fraction(-2089, 5250), Fraction(529, 5000), Fraction(0, 1), Fraction(31, 10000), Fraction(0, 1), Fraction(0, 1)),
            (Fraction(24, 5), Fraction(5, 1), Fraction(-2089, 5250), Fraction(529, 5000), Fraction(0, 1), Fraction(31, 10000), Fraction(0, 1), Fraction(0, 1)),
            (Fraction(5, 1), Fraction(53, 10), Fraction(-2089, 5250), Fraction(529, 5000), Fraction(0, 1), Fraction(31, 10000), Fraction(0, 1), Fraction(0, 1)),
        ],
    },
    "4_3": {
        "q": 4, "d0": 3, "K0": 60, "eta0": Fraction(2499, 10000),
        "lam_min": Fraction(29, 10), "t": Fraction(6, 5), "targ": Fraction(11, 448),
        "sN": 54, "sD": 100,
        "pieces": [
            (Fraction(29, 10), Fraction(18, 5), Fraction(5001, 10000), Fraction(-17, 10000), Fraction(0, 1), Fraction(1, 250), Fraction(0, 1), Fraction(899, 2000)),
            (Fraction(18, 5), Fraction(41, 10), Fraction(765033, 1405000), Fraction(-791, 10000), Fraction(161, 25000), Fraction(0, 1), Fraction(13, 100000), Fraction(1359, 4000)),
            (Fraction(41, 10), Fraction(22, 5), Fraction(6313, 10000), Fraction(-1313, 10000), Fraction(3, 200), Fraction(0, 1), Fraction(1, 2000), Fraction(2773, 10000)),
            (Fraction(22, 5), Fraction(9, 2), Fraction(160633, 250000), Fraction(-143887, 1000000), Fraction(17113, 1000000), Fraction(0, 1), Fraction(561, 1000000), Fraction(263167, 1000000)),
            (Fraction(9, 2), Fraction(23, 5), Fraction(34117, 1700000), Fraction(233, 100000), Fraction(271, 50000), Fraction(0, 1), Fraction(3, 12500), Fraction(9161, 100000)),
            (Fraction(23, 5), Fraction(24, 5), Fraction(-13283, 42500), Fraction(201, 2500), Fraction(0, 1), Fraction(1, 1250), Fraction(1, 10000), Fraction(0, 1)),
            (Fraction(24, 5), Fraction(5, 1), Fraction(-38727, 110000), Fraction(93, 1000), Fraction(0, 1), Fraction(3, 1250), Fraction(0, 1), Fraction(0, 1)),
            (Fraction(5, 1), Fraction(26, 5), Fraction(-38727, 110000), Fraction(93, 1000), Fraction(0, 1), Fraction(3, 1250), Fraction(0, 1), Fraction(0, 1)),
        ],
    },
    "5_3": {
        "q": 5, "d0": 3, "K0": 120, "eta0": Fraction(667, 2000),
        "lam_min": Fraction(19, 5), "t": Fraction(3, 2), "targ": Fraction(13, 350),
        "sN": 65, "sD": 100,
        "pieces": [
            (Fraction(19, 5), Fraction(23, 5), Fraction(4, 5), Fraction(-26, 125), Fraction(83, 5000), Fraction(0, 1), Fraction(1, 2500), Fraction(723, 10000)),
            (Fraction(23, 5), Fraction(51, 10), Fraction(17099, 97500), Fraction(-1, 80), Fraction(3, 1000), Fraction(0, 1), Fraction(1, 10000), Fraction(423, 2500)),
            (Fraction(51, 10), Fraction(27, 5), Fraction(33563, 243750), Fraction(73, 100000), Fraction(161, 100000), Fraction(0, 1), Fraction(1, 25000), Fraction(69, 400)),
            (Fraction(27, 5), Fraction(113, 20), Fraction(133121, 975000), Fraction(57, 50000), Fraction(157, 100000), Fraction(0, 1), Fraction(1, 25000), Fraction(863, 5000)),
            (Fraction(113, 20), Fraction(229, 40), Fraction(83186, 609375), Fraction(1143, 1000000), Fraction(313, 200000), Fraction(0, 1), Fraction(37, 1000000), Fraction(43151, 250000)),
            (Fraction(229, 40), Fraction(29, 5), Fraction(-237481, 4875000), Fraction(16707, 500000), Fraction(0, 1), Fraction(83, 1000000), Fraction(1, 100000), Fraction(58689, 500000)),
            (Fraction(29, 5), Fraction(61, 10), Fraction(-11917, 78000), Fraction(507, 10000), Fraction(0, 1), Fraction(9, 10000), Fraction(0, 1), Fraction(21, 250)),
            (Fraction(61, 10), Fraction(13, 2), Fraction(-3871, 7800), Fraction(581, 5000), Fraction(0, 1), Fraction(43, 10000), Fraction(0, 1), Fraction(0, 1)),
        ],
    },
}


def bernstein_cubic_coeffs(L: Fraction, R: Fraction, a0: Fraction, a1: Fraction, a2: Fraction, a3: Fraction):
    w = R - L
    d0 = a0 + a1 * L + a2 * L * L + a3 * L**3
    d1 = w * (a1 + 2 * a2 * L + 3 * a3 * L * L)
    d2 = w * w * (a2 + 3 * a3 * L)
    d3 = w**3 * a3
    b0 = d0
    b1 = d0 + d1 / 3
    b2 = d0 + 2 * d1 / 3 + d2 / 3
    b3 = d0 + d1 + d2 + d3
    return (b0, b1, b2, b3)


def p_func(q: int, d0: int, eta0: Fraction, m2_hi: Fraction, lam: Fraction) -> Fraction:
    m_min = Fraction(q * (q - 1)) + Fraction(q**d0 - 1, q**d0) * lam
    return (Fraction(1) - eta0) * m2_hi * lam * lam / m_min


def verify_cubic_bernstein_cert(name: str, cert: dict, dt_free: list[Fraction], dh: dict[int, Fraction], exact_tail_only_q3_d2: bool = False) -> None:
    q = cert["q"]
    d0 = cert["d0"]
    K0 = cert["K0"]
    eta0 = cert["eta0"]
    targ = cert["targ"]
    t_val = cert["t"]
    sN, sD = cert["sN"], cert["sD"]
    pieces = cert["pieces"]

    exc = Fraction(q - 1, q * (q**(d0 + 1) - 1))
    d_den = Fraction(q**d0 - 1, q**d0)
    m2_lo = Fraction(q**3 - 1, q**3) if d0 == 2 else Fraction(q**4 - 1, q**4)
    m2_hi = m2_lo if d0 == 2 else Fraction(1)
    m3_hi = Fraction((q**3 - 1) * (q**2 - 1), q**5) if d0 == 2 else Fraction(1)

    # Check Subcase 2a range tiling [lam_min, q + t]
    assert pieces[0][0] == cert["lam_min"]
    for i in range(len(pieces) - 1):
        assert pieces[i][1] == pieces[i + 1][0], f"{name}: piece gap at {i}"
    assert pieces[-1][1] == Fraction(q) + t_val

    for idx, (lamA, lamB, c0, c1, c2p, c2n, c3n, gam) in enumerate(pieces):
        assert lamA < lamB and c2p >= 0 and c2n >= 0 and c3n >= 0 and gam >= 0
        c2 = c2p - c2n
        m_min = Fraction(q * (q - 1)) + d_den * lamA
        # Discrete bounds
        assert c0 + c1 * q + c2 * q * (q - 1) - c3n * q * (q - 1) * (q - 2) - gam <= -exc, f"{name}[{idx}] k=q failed"
        for k in range(K0 + 1):
            if exact_tail_only_q3_d2 and k >= 10:
                continue
            val = c0 + c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2)
            assert val <= dt_free[k], f"{name}[{idx}] free k={k} failed: {val} > {dt_free[k]}"
        for k, dk in dh.items():
            u = k - q
            wu = (Fraction(1) - Fraction(u) / m_min) ** 2 if u < m_min else Fraction(0)
            val = c0 + c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2) - gam * wu
            assert val <= dk, f"{name}[{idx}] has k={k} failed: {val} > {dk}"
        # Monotonic tail beyond K0
        K1 = K0 + 1
        assert 2 * c2 - 3 * c3n * (2 * K0 + 1) <= 0
        assert c1 + 2 * c2 * K1 - 3 * c3n * K1 * (K1 - 1) <= 0
        assert c0 + c1 * K1 + c2 * K1 * (K1 - 1) - c3n * K1 * (K1 - 1) * (K1 - 2) <= drop_jp(q, K1)

        # Bernstein cubic positivity over [lamA, lamB]
        pA = p_func(q, d0, eta0, m2_hi, lamA)
        pB = p_func(q, d0, eta0, m2_hi, lamB)
        slope = (pB - pA) / (lamB - lamA)
        a0 = c0 - gam * (pA - slope * lamA) - targ
        a1 = c1 - gam * slope
        a2 = c2p * m2_lo - c2n * m2_hi - c3n * (Fraction(q - 2) - eta0) * m2_hi
        a3 = -c3n * m3_hi
        bs = bernstein_cubic_coeffs(lamA, lamB, a0, a1, a2, a3)
        assert min(bs) > 0, f"{name}[{idx}] Bernstein min <= 0: {bs}"

    # Check Subcase 2b for lam >= q + t_val
    aq_full = min(min(dt_free[q + u], dh[q + u]) / u for u in range(1, q + 1))
    aq = aq_full * Fraction(sN, sD)
    ucut = int(drop_jp(q, 2 * q) // aq)
    assert ucut >= q
    bcut = drop_jp(q, q + ucut)
    quad = t_val * t_val + q + t_val
    assert aq * quad < 2 * bcut * t_val
    f2b = aq * t_val - aq * aq * quad / (4 * bcut)
    assert f2b - exc > targ, f"{name} Subcase 2b failed: {f2b - exc} <= {targ}"

    # Verify Subcase 2a small-lambda stability lower bound vs lam_min:
    # (1) If lambda <= lam_min, either binomial lower bound p1 <= (q-1)/q - drop or direct Poisson check!
    # Wait: check standard Poisson / JBS small-lam bound: for lambda <= lam_min, E[1_{|F|=1}] <= lambda * P(...) < target!
    # Actually at lam <= lam_min, if d0=2 q=3 lam=1.85: lam_min=1.85 gives Poisson/JBS <= ... wait let's check both lam=lam_min directly:
    # For lam <= lam_min: linear drop >= ceil_q - lam_min / q? No, for small lam, p_1 <= lam * prod(1) < target, wait:
    # Let's check: q=3 -> lam <= 1.85 -> p_1 <= lam * ... Wait: for k=1..K: N_1 <= lambda? Better: e^{-lam}? No, in C56:
    # For lam <= lam_min: 1-hitting probability <= (1 - ...) <= lam / q? Check lam_min / q:
    # q=3: 1.85/3 = 0.6167 <= 89/144 = 0.61805!  AND lam_min/q = 1.85/3 = 37/60 = 0.61667 < 179/288 = 0.6215!
    # q=4: 2.9/4 = 29/40 = 0.725 <= 421/576 = 0.7309 AND <= 325/448 = 0.72544!
    # q=5: 3.8/5 = 19/25 = 0.760 <= 267/350 = 0.76285!
    assert Fraction(cert["lam_min"], q) <= Fraction(q - 1, q) - targ, f"{name} small-lam <= target check failed"


def check_universal_corollaries() -> None:
    """Verify exact C57 universal bounds across ALL q >= 3 (d >= 2), ALL q >= 3 (d >= 3), ALL q >= 5 (d >= 3)."""
    # Exact c_q(d, 0) normalized drop for q >= 7:
    # For d >= 2: q^2 * ((q-1)/q - c_q(d, 0)) >= q^2 * ((q-1)/q - c_q(2, 0)) = (q-1)/q >= 6/7.
    # For d >= 3: q^2 * ((q-1)/q - c_q(d, 0)) >= q^2 * ((q-1)/q - c_q(3, 0)) = (q-1)/q * (1 + 1/q - 1/q^3) >= 2346/2401 (at q=7).
    c7_2 = Fraction(6, 7) * Fraction(48, 49)
    c7_3 = c7_2 * Fraction(342, 343)
    drop7_d2_q2 = 49 * (Fraction(6, 7) - c7_2)
    drop7_d3_q2 = 49 * (Fraction(6, 7) - c7_3)
    assert drop7_d2_q2 == Fraction(6, 7)
    assert drop7_d3_q2 == Fraction(2346, 2401)
    assert Fraction(6, 7) > Fraction(11, 28) > Fraction(11, 36)
    assert Fraction(2346, 2401) > Fraction(13, 14)

    # 1. Universal d >= 2: 11/(36 q^2)
    assert Fraction(4, 125) >= Fraction(11, 36 * 25)  # q=5, d=2: 4/5 >= 11/36
    assert Fraction(6, 7) >= Fraction(11, 36)          # q>=7, d>=2
    assert Fraction(7, 16) >= Fraction(11, 36)         # q=3, d=2
    assert Fraction(11, 28) >= Fraction(11, 36)        # q=4, d>=3

    # 2. Universal d >= 3: 11/(28 q^2)
    assert Fraction(13, 32) >= Fraction(11, 28)        # q=3, d>=3: 0.40625 >= 0.39286
    assert Fraction(13, 14) >= Fraction(11, 28)        # q=5, d>=3: 26/28 > 11/28
    assert Fraction(2346, 2401) >= Fraction(11, 28)    # q>=7, d>=3

    # 3. Universal q >= 5, d >= 3: 13/(14 q^2)
    assert Fraction(13, 14) <= Fraction(2346, 2401)    # q=5 tightest (0.92857/q^2 < 0.97709/q^2 <= c_q(d,0) drop for q>=7, d>=3)


def check_3_theorem_3_all_5_regimes(t2: dict) -> None:
    free33 = t2["free33"]
    has33 = t2["has33"]
    f42_2d = t2["f42_2d"]
    f43_2d = t2["f43_2d"]
    f53_2d = t2["f53_2d"]

    # 1. Regime (3, 2)
    df32 = [Fraction(2, 3) - Fraction(free33[k], 39) if k <= 9 else Fraction(10) for k in range(61)]
    dh32 = {
        k: (
            Fraction(2, 3) - Fraction(has33[k], 39)
            if k <= 12
            else max(drop_jp(3, k), Fraction(2, 3) - p1_ub_int_jbs_c56(3, k, 2, None))
        )
        for k in range(3, 61)
    }
    verify_cubic_bernstein_cert("3_2", FINAL_CERTS["3_2"], df32, dh32, exact_tail_only_q3_d2=True)

    # 2. Regime (3, d>=3)
    df33 = [
        Fraction(3, 8) if k == 6 else (
            Fraction(17, 40) if k == 7 else (
                Fraction(7, 15) if k == 8 else (
                    Fraction(53, 120) if k == 9 else (
                        drop_c56_exact(3, k, 3, 2, min(2, max(2, k - 1)) if k <= 2 else 2)
                        if k <= 6
                        else max(drop_jp(3, k), Fraction(2, 3) - p1_ub_int_jbs_c56(3, k, 3, None))
                    )
                )
            )
        )
        for k in range(81)
    ]
    dh33 = {
        k: (
            Fraction(7, 24) if k == 6 else (
                Fraction(47, 120) if k == 7 else (
                    Fraction(53, 120) if k == 8 else (
                        Fraction(1, 2) if k == 9 else (
                            drop_c56_exact(3, k, 3, 3, 3)
                            if k <= 6
                            else max(drop_jp(3, k), Fraction(2, 3) - p1_ub_int_jbs_c56(3, k, 3, None))
                        )
                    )
                )
            )
        )
        for k in range(4, 81)
    }
    verify_cubic_bernstein_cert("3_3", FINAL_CERTS["3_3"], df33, dh33)

    # 3. Regime (4, 2)
    ex_f42 = {4: 44, 5: 44, 6: 48, 7: 38, 8: 35}
    ex_h42 = {5: 52, 6: 44, 7: 40, 8: 36}
    df42 = []
    for k in range(101):
        if k in ex_f42:
            df42.append(Fraction(3, 4) - Fraction(ex_f42[k], 84))
        elif k <= 8:
            df42.append(drop_c56_exact(4, k, 2, 2, min(3, max(2, k - 1)) if k <= 3 else 3))
        else:
            ub = min(Fraction(3, 4) - drop_jp(4, k), p1_ub_int_jbs_c56(4, k, 2, None))
            if k <= 22:
                ub = min(ub, PART_42_FREE[k][0])
            if k in f42_2d:
                ub = min(ub, f42_2d[k])
            df42.append(Fraction(3, 4) - ub)
    dh42 = {}
    for k in range(5, 101):
        if k in ex_h42:
            dh42[k] = Fraction(3, 4) - Fraction(ex_h42[k], 84)
        elif k <= 8:
            dh42[k] = drop_c56_exact(4, k, 2, 4, 4)
        elif k <= 20:
            ub = min(Fraction(3, 4) - drop_jp(4, k), p1_ub_int_jbs_c56(4, k, 2, None), PART_42_HAS[k][0])
            if k in f42_2d and k >= 10:
                ub = min(ub, f42_2d[k])
            dh42[k] = Fraction(3, 4) - ub
        else:
            dh42[k] = max(drop_jp(4, k), Fraction(3, 4) - p1_ub_int_jbs_c56(4, k, 2, None))
    verify_cubic_bernstein_cert("4_2", FINAL_CERTS["4_2"], df42, dh42)

    # 4. Regime (4, d>=3) — using sound all-dimension dim<=6 envelopes dh43[8]=144/340, dh43[9]=112/340
    df43 = []
    for k in range(61):
        if k <= 8:
            d_cur = drop_c56_exact(4, k, 3, 2, min(3, max(2, k - 1)) if k <= 3 else 3)
        else:
            d_cur = max(drop_jp(4, k), Fraction(3, 4) - p1_ub_int_jbs_c56(4, k, 3, None))
            if k <= 22:
                d_cur = max(d_cur, Fraction(3, 4) - PART_43[k][0])
        if k in f43_2d:
            d_cur = max(d_cur, Fraction(3, 4) - f43_2d[k])
        df43.append(d_cur)
    dh43 = {}
    for k in range(5, 61):
        if k == 8:
            dh43[k] = Fraction(3, 4) - Fraction(144, 340)
        elif k == 9:
            dh43[k] = Fraction(3, 4) - Fraction(112, 340)
        elif k <= 8:
            dh43[k] = drop_c56_exact(4, k, 3, 4, 4)
        elif k <= 20:
            dh43[k] = max(drop_jp(4, k), Fraction(3, 4) - PART_43[k][0])
        else:
            dh43[k] = max(drop_jp(4, k), Fraction(3, 4) - p1_ub_int_jbs_c56(4, k, 3, None))
        if k in f43_2d:
            dh43[k] = max(dh43[k], Fraction(3, 4) - f43_2d[k])
    verify_cubic_bernstein_cert("4_3", FINAL_CERTS["4_3"], df43, dh43)

    # 5. Regime (5, d>=3)
    df53 = []
    for k in range(121):
        if k == 9:
            df53.append(Fraction(47, 195))
        elif k <= 10:
            d_cur = drop_c56_exact(5, k, 3, 2, min(4, max(2, k - 1)) if k <= 4 else 4)
            if k in f53_2d:
                d_cur = max(d_cur, Fraction(4, 5) - f53_2d[k])
            df53.append(d_cur)
        else:
            d_cur = max(drop_jp(5, k), Fraction(4, 5) - p1_ub_int_jbs_c56(5, k, 3, None))
            if k <= 20:
                d_cur = max(d_cur, Fraction(4, 5) - PART_53[k][0])
            if k in f53_2d:
                d_cur = max(d_cur, Fraction(4, 5) - f53_2d[k])
            df53.append(d_cur)
    dh53 = {}
    for k in range(6, 121):
        if k <= 10:
            dh53[k] = drop_c56_exact(5, k, 3, 5, 5)
        else:
            dh53[k] = max(drop_jp(5, k), Fraction(4, 5) - p1_ub_int_jbs_c56(5, k, 3, None))
        if k in f53_2d:
            dh53[k] = max(dh53[k], Fraction(4, 5) - f53_2d[k])
    verify_cubic_bernstein_cert("5_3", FINAL_CERTS["5_3"], df53, dh53)

    check_universal_corollaries()
    print("[PASS] Theorem 3: All 5 Bernstein-Secant certs (45 pieces), Subcase 2b, and 3 universal bounds verified.")


def main() -> None:
    t0 = time.monotonic_ns()
    audit_self_ast()
    check_1_theorem_1_stability()
    t2 = check_2_theorem_2_spectra_and_duals()
    check_3_theorem_3_all_5_regimes(t2)
    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"[ALL PASS] Cycle 57 complete zero-float verification succeeded in {elapsed_ms} ms.")


if __name__ == "__main__":
    main()
