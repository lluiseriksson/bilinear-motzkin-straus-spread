"""Generate exact rational certificates for Cycle #89 (Bilinear Motzkin-Straus & K_{r+1}-Free Weighted Spectral Spread)."""
import json
import math
from fractions import Fraction
from pathlib import Path

def fstr(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"

def isqrt_floor_frac(x: Fraction, prec: int = 10**9) -> Fraction:
    assert x >= 0
    return Fraction(math.isqrt((x.numerator * prec * prec) // x.denominator), prec)

def isqrt_ceil_frac(x: Fraction, prec: int = 10**9) -> Fraction:
    assert x >= 0
    num = x.numerator * prec * prec
    den = x.denominator
    q = (num + den - 1) // den
    r = math.isqrt(q)
    if r * r < q:
        r += 1
    return Fraction(r, prec)

def best_rational_part_lb(r: int, s: Fraction):
    best = Fraction(0)
    best_wit = None
    for num_b in range(max(1, int(4000 / r)), 2001, 2):
        b = Fraction(num_b, 4000)
        a = 1 - 2 * b
        if a <= 0:
            continue
        d2 = Fraction(r - 3, r - 2) * a
        disc = (b - d2) ** 2 + 8 * b * a
        mu_approx = (b + d2 + isqrt_floor_frac(disc, 10**6)) / 2
        c_approx = 2 * b / (mu_approx - d2) if mu_approx > d2 else Fraction(1)
        c = Fraction(round(c_approx.numerator * 100000 / c_approx.denominator), 100000)
        mu_lb = (2 * b * b + 4 * b * a * c + d2 * a * c * c) / (2 * b + a * c * c)
        val = s * mu_lb + (1 - s) * b
        if val > best:
            best = val
            best_wit = {"family": "Fam2", "param": fstr(b), "c": fstr(c), "d": "0/1",
                        "mu_lb": fstr(mu_lb), "tau_lb": fstr(b)}
    d_coef = Fraction(r - 2, r - 1)
    for num_a in range(2000, 3992, 2):
        a = Fraction(num_a, 4000)
        b = 1 - a
        d1 = d_coef * a
        disc = d1 * d1 + 4 * a * b
        sq = isqrt_floor_frac(disc, 10**6)
        mu_approx = (d1 + sq) / 2
        tau_approx = (sq - d1) / 2
        c_app = a / mu_approx
        c = Fraction(round(c_app.numerator * 100000 / c_app.denominator), 100000)
        mu_lb = (d1 * a + 2 * a * b * c) / (a + b * c * c)
        if tau_approx > a / (r - 1):
            d_app = a / tau_approx
            d_rat = Fraction(round(d_app.numerator * 100000 / d_app.denominator), 100000)
            tau_lb = (2 * a * b * d_rat - d1 * a) / (a + b * d_rat * d_rat)
            fam = "Fam1_quot"
        else:
            d_rat = Fraction(0)
            tau_lb = a / (r - 1)
            fam = "Fam1_int"
        val = s * mu_lb + (1 - s) * tau_lb
        if val > best:
            best = val
            best_wit = {"family": fam, "param": fstr(a), "c": fstr(c), "d": fstr(d_rat),
                        "mu_lb": fstr(mu_lb), "tau_lb": fstr(tau_lb)}
    return best, best_wit

def check_m_part_ub_quadratic(r: int, s: Fraction, M: Fraction) -> bool:
    a2 = M * (r - 2) - s * (r - 3)
    b2 = M * (r - 4) - s * (r - 1) - (1 - s) * (r - 3)
    c2 = M * 2 * (r - 1) - (1 - s) * (r - 1)
    ok2 = False
    if a2 > 0 and b2 * b2 - 4 * a2 * c2 <= 0:
        ok2 = True
    elif a2 > 0:
        if -b2 <= 2 * a2 and (a2 + b2 + c2) >= 0:
            ok2 = True
        if -b2 >= 2 * a2 * (r - 1) and (a2 * (r - 1) ** 2 + b2 * (r - 1) + c2) >= 0:
            ok2 = True
    a1 = M * (r - 1) ** 2 - s * (r - 1) * (r - 2)
    b1 = M * (r - 2) ** 2 - (r - 1) * (r - 2)
    c1 = M * (r - 2) ** 2
    ok1 = False
    if a1 > 0 and b1 * b1 - 4 * a1 * c1 <= 0:
        ok1 = True
    elif a1 > 0:
        if -b1 <= 0 and c1 >= 0:
            ok1 = True
        if -b1 >= 2 * a1 * (r - 2) and (a1 * (r - 2) ** 2 + b1 * (r - 2) + c1) >= 0:
            ok1 = True
    return ok1 and ok2

def make_tau_grid(tau_lb: Fraction, n_fine: int = 300, n_coarse: int = 200):
    mid = tau_lb + (Fraction(1, 2) - tau_lb) * Fraction(3, 20)
    pts = []
    step1 = (mid - tau_lb) / n_fine
    for j in range(n_fine):
        pts.append(tau_lb + j * step1)
    step2 = (Fraction(1, 2) - mid) / n_coarse
    for j in range(n_coarse + 1):
        pts.append(mid + j * step2)
    return pts

def certify_s_glob_grid(r: int, s: Fraction, m_lb: Fraction, n_fine: int = 300, n_coarse: int = 200):
    tau_lb = max(Fraction(1, r), (m_lb - s * Fraction(r - 1, r)) / (1 - s))
    pts = make_tau_grid(tau_lb, n_fine, n_coarse)
    min_slack = Fraction(10**9)
    for j in range(len(pts) - 1):
        t0, t1 = pts[j], pts[j + 1]
        mu0 = max(t0, (m_lb - (1 - s) * t1) / s)
        mu1 = Fraction(r - 1, r)
        if mu0 > mu1:
            continue
        rad_b = Fraction(1) - Fraction(r, r - 1) * mu0
        ab_b = (Fraction(1) + (isqrt_ceil_frac(rad_b, 10**9) if rad_b > 0 else Fraction(0))) / 2
        rad_t = Fraction(1) - 2 * t0
        ab_t = (Fraction(1) + (isqrt_ceil_frac(rad_t, 10**9) if rad_t > 0 else Fraction(0))) / 2
        ab_base = min(ab_b, ab_t)
        M = ab_base / t0
        eta_ub = (1 - s) * t1 / (s * mu0)
        fmax_ub = isqrt_ceil_frac(1 + eta_ub, 10**9)
        for _ in range(18):
            if M <= 1:
                break
            fmin_sq_lb = 1 - eta_ub * (M * M - 1)
            if fmin_sq_lb <= 0:
                break
            fmin_lb = isqrt_floor_frac(fmin_sq_lb, 10**9)
            ab_f = fmax_ub / (fmin_lb + fmax_ub)
            M_new = min(ab_base, ab_f) / t0
            if M_new < M:
                M = M_new
            else:
                break
        rhs_lb = (s * mu0 + (1 - s) * t1) / ((1 - s) * (mu0 + t1))
        slack = rhs_lb - M * M
        if slack <= 0:
            return False, slack, tau_lb
        if slack < min_slack:
            min_slack = slack
    return True, min_slack, tau_lb

# 2D Bernstein helpers for Hou-Lu path arc
def bpoly_mul(A, B):
    da1, da2 = len(A), len(A[0])
    db1, db2 = len(B), len(B[0])
    C = [[Fraction(0)] * (da2 + db2 - 1) for _ in range(da1 + db1 - 1)]
    for i in range(da1):
        for j in range(da2):
            a = A[i][j]
            if a == 0:
                continue
            for p in range(db1):
                for q in range(db2):
                    C[i + p][j + q] += a * B[p][q]
    return C

def bpoly_add(A, B):
    d1 = max(len(A), len(B))
    d2 = max(len(A[0]), len(B[0]))
    C = [[Fraction(0)] * d2 for _ in range(d1)]
    for i in range(len(A)):
        for j in range(len(A[0])):
            C[i][j] += A[i][j]
    for i in range(len(B)):
        for j in range(len(B[0])):
            C[i][j] += B[i][j]
    return C

def bpoly_scale(A, s):
    return [[c * s for c in row] for row in A]

def make_path_bpoly(U: Fraction):
    P_k = [[Fraction(0)], [Fraction(1)]]
    P_km1 = [[Fraction(-1)], [Fraction(1)]]
    P_kp1 = [[Fraction(1)], [Fraction(1)]]
    P_1mx = [[Fraction(1), Fraction(-1)]]
    P_kmx = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]
    P_k2mx = [[Fraction(0), Fraction(-1)], [Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]]
    P_x = [[Fraction(0), Fraction(1)]]
    P_k2_km12 = bpoly_mul(bpoly_mul(P_k, P_k), bpoly_mul(P_km1, P_km1))
    t1 = bpoly_mul(bpoly_mul(P_k2_km12, P_k2mx), P_1mx)
    t2 = bpoly_mul(bpoly_mul(bpoly_mul(P_k2mx, P_k2mx), bpoly_mul(P_1mx, P_1mx)), P_kmx)
    t3 = bpoly_mul(bpoly_mul(P_k2_km12, P_x), P_kmx)
    t4 = bpoly_scale(bpoly_mul(bpoly_mul(bpoly_mul(P_k, P_km1), P_kp1), bpoly_mul(bpoly_mul(P_kmx, P_k2mx), P_1mx)), -Fraction(1) / U)
    return bpoly_add(bpoly_add(t1, t2), bpoly_add(t3, t4))

def shift_1d(vec, a: Fraction, b: Fraction):
    d = b - a
    n = len(vec)
    res = [Fraction(0)] * n
    for i, c in enumerate(vec):
        if c == 0:
            continue
        a_pows = [Fraction(1)] * (i + 1)
        d_pows = [Fraction(1)] * (i + 1)
        for m in range(1, i + 1):
            a_pows[m] = a_pows[m - 1] * a
            d_pows[m] = d_pows[m - 1] * d
        for j in range(i + 1):
            res[j] += c * math.comb(i, j) * a_pows[i - j] * d_pows[j]
    return res

def to_bern_1d(vec):
    n = len(vec) - 1
    return [sum(vec[j] * Fraction(math.comb(k, j), math.comb(n, j)) for j in range(k + 1)) for k in range(n + 1)]

def bern2d_min(P, ka: Fraction, kb: Fraction, x0: Fraction, x1: Fraction) -> Fraction:
    Q1 = [to_bern_1d(shift_1d(row, x0, x1)) for row in P]
    d1, d2 = len(Q1), len(Q1[0])
    mn = Fraction(10**30)
    for j in range(d2):
        col = [Q1[i][j] for i in range(d1)]
        bc = to_bern_1d(shift_1d(col, ka, kb))
        for v in bc:
            if v < mn:
                mn = v
    return mn

def certify_2d_bern(P, ka: Fraction, kb: Fraction, x0: Fraction, x1: Fraction, depth: int = 0, max_depth: int = 12):
    if bern2d_min(P, ka, kb, x0, x1) >= 0:
        return 1
    if depth >= max_depth:
        return -1
    km = (ka + kb) / 2
    xm = (x0 + x1) / 2
    if (x1 - x0) >= (kb - ka):
        b1 = certify_2d_bern(P, ka, kb, x0, xm, depth + 1, max_depth)
        if b1 < 0:
            return -1
        b2 = certify_2d_bern(P, ka, kb, xm, x1, depth + 1, max_depth)
        return -1 if b2 < 0 else b1 + b2
    else:
        b1 = certify_2d_bern(P, ka, km, x0, x1, depth + 1, max_depth)
        if b1 < 0:
            return -1
        b2 = certify_2d_bern(P, km, kb, x0, x1, depth + 1, max_depth)
        return -1 if b2 < 0 else b1 + b2

certs_r = {}
start_nums = {3: 739, 4: 817, 5: 866, 6: 899, 7: 922, 8: 938, 9: 950, 10: 959, 11: 966, 12: 971}
u_hl_starts = {7: 114675, 8: 115065, 9: 115290, 10: 115410, 11: 115460}

for r in range(3, 13):
    s_cert = None
    for num in range(start_nums[r], 999):
        s = Fraction(num, 1000)
        m_lb, wit = best_rational_part_lb(r, s)
        ok, slack, tau_lb = certify_s_glob_grid(r, s, m_lb, n_fine=300, n_coarse=200)
        if ok:
            s_cert = s
            break
    assert s_cert is not None
    lo, hi = m_lb, Fraction(1)
    for _ in range(32):
        mid = (lo + hi) / 2
        if check_m_part_ub_quadratic(r, s_cert, mid):
            hi = mid
        else:
            lo = mid
    m_ub = Fraction(math.ceil(hi * 10**6), 10**6)
    assert check_m_part_ub_quadratic(r, s_cert, m_ub)
    U_elem = (2 * m_ub + 2 * (2 * s_cert - 1)) / (4 * s_cert - 1)
    n_boxes = 0
    if r <= 6:
        u_lo, u_hi = Fraction(1), Fraction(116, 100)
        for _ in range(32):
            u_mid = (u_lo + u_hi) / 2
            if s_cert * u_mid <= m_ub:
                u_lo = u_mid
                continue
            k0 = (m_ub - (1 - s_cert) * u_mid) / (s_cert * u_mid - m_ub)
            if k0 <= 1:
                u_hi = u_mid
                continue
            if (k0 + 1) ** 2 / (k0 ** 2 + k0 + 2) <= u_mid:
                u_hi = u_mid
            else:
                u_lo = u_mid
        U_hl = Fraction(math.ceil(u_hi * 10**5), 10**5)
        k0 = (m_ub - (1 - s_cert) * U_hl) / (s_cert * U_hl - m_ub)
        assert k0 < Fraction(51, 20)
        assert (k0 + 1) ** 2 / (k0 ** 2 + k0 + 2) <= U_hl
        hl_mode = "join_closed_form"
    elif r <= 11:
        U_hl = None
        for u_num in range(u_hl_starts[r], 115475, 2):
            u_try = Fraction(u_num, 100000)
            k0 = (m_ub - (1 - s_cert) * u_try) / (s_cert * u_try - m_ub)
            if Fraction(5041, 4421) > u_try:
                continue
            P = make_path_bpoly(u_try)
            boxes = certify_2d_bern(P, Fraction(51, 20), k0, Fraction(0), Fraction(1), 0, 12)
            if boxes > 0:
                U_hl = u_try
                n_boxes = boxes
                break
        assert U_hl is not None
        hl_mode = "join_plus_2d_bernstein_path"
    else:
        U_hl = None
        k0 = None
        hl_mode = "s_glob_only"
    certs_r[str(r)] = {
        "r": r,
        "s_glob": fstr(s_cert),
        "m_lb": fstr(m_lb),
        "m_ub": fstr(m_ub),
        "tau_lb": fstr(tau_lb),
        "bootstrap_min_slack": fstr(slack),
        "n_fine": 300,
        "n_coarse": 200,
        "part_witness": wit,
        "U_elem": fstr(U_elem),
        "U_hl": fstr(U_hl) if U_hl is not None else None,
        "k0": fstr(k0) if k0 is not None else None,
        "hl_mode": hl_mode,
        "bernstein_boxes": n_boxes,
    }
    u_hl_s = f"{float(U_hl):.5f}" if U_hl else "N/A"
    print(f"r={r:2d}: s_glob={str(s_cert):>8s} | m in [{float(m_lb):.6f}, {float(m_ub):.6f}] | U_elem={float(U_elem):.5f} | U_HL={u_hl_s} ({hl_mode}, boxes={n_boxes})")

# Also build exact C5 / W5 / K2_vee_C5 rho_c = 1 witnesses!
c5_witnesses = []
for N in (10, 100, 1000, 10000):
    rho = Fraction(N + 1, N)
    h3 = (1 + rho) / 2
    h = [-Fraction(1) / rho, rho, -rho, h3, Fraction(1) / rho]
    lo_r = (1 + h3 / rho) / (1 + Fraction(1) / (rho * rho))
    hi_r = (1 + rho * h3) / 2
    f3 = Fraction(1)
    f4 = (lo_r + hi_r) / 2
    alpha_big = (1 - h3 / rho) * f3 * f4
    delta = alpha_big / 100
    f = [delta, alpha_big / delta, delta, f3, f4]
    g = [h[i] * f[i] for i in range(5)]
    c5_witnesses.append({
        "N": N,
        "rho": fstr(rho),
        "f": [fstr(x) for x in f],
        "g": [fstr(x) for x in g],
    })

out = {
    "schema": "c89-bilinear-motzkin-straus-v1",
    "r_certificates": certs_r,
    "c5_phase_transition_witnesses": c5_witnesses,
}
p_out = Path("/srv/work/pc-main/c89-bilinear-motzkin-straus/data/c89_certificates.json")
p_out.write_text(json.dumps(out, indent=2))
print("Wrote", p_out)
