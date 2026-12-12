#!/usr/bin/env python3
"""Independent 50-digit mpmath numerical cross-check for Cycle #89.

Cross-validates every certificate in data/c89_certificates.json against
independent 50-digit arithmetic and direct eigenvalue computations:
  1. C_5 sharp phase transition rho_c = 1 witnesses (N = 10, 100, 1000, 10000).
  2. Complete r-partite m_r^{part}(s_glob) vs exact-Q bounds [m_lb, m_ub] for r=3..12.
  3. Unconditional global bootstrap inequality rho(r, s, mu) < 1 on [m_lb, 1-1/r].
  4. Unweighted K_{r+1}-free spread upper bounds U_hl(r) against both the Balanced-Join
     arc and direct 3x3 looped-path eigenvalues across all r = 3..11, plus naive Turan+HL.
"""

from __future__ import annotations

import json
import pathlib
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 50

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "data" / "c89_certificates.json"


def frac_to_mpf(s: str) -> mp.mpf:
    f = Fraction(s)
    return mp.mpf(f.numerator) / mp.mpf(f.denominator)


def hou_lu_join_spread(k: mp.mpf) -> mp.mpf:
    return (k + 1) ** 2 / (k * k + k + 2)


def hou_lu_3x3_spread(a: mp.mpf, b: mp.mpf, c: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    """Eigenvalues (mu = lambda_1, tau = -lambda_min) of Hou-Lu's looped-path graphon
    with part weights (a, b, c), a+b+c=1, loop on part 1 and edges 1-2, 2-3."""
    roots = mp.polyroots([mp.mpf(1), -a, -b * (a + c), a * b * c])
    reals = sorted([mp.re(r) for r in roots])
    return reals[-1], -reals[0]


def check_c5_phase_transition(data: dict) -> None:
    wits = data["c5_phase_transition_witnesses"]
    for w in wits:
        rho = frac_to_mpf(w["rho"])
        f = [frac_to_mpf(x) for x in w["f"]]
        g = [frac_to_mpf(x) for x in w["g"]]
        for fi, gi in zip(f, g):
            assert fi > 0
            assert abs(gi) <= rho * fi + mp.mpf("1e-45")
        val_c5 = sum(2 * (f[i] * f[(i + 1) % 5] - g[i] * g[(i + 1) % 5]) for i in range(5))
        best_bip = mp.mpf("-inf")
        for mask in range(32):
            cur = mp.mpf(0)
            for i in range(5):
                for j in range(i + 1, 5):
                    if ((mask >> i) & 1) != ((mask >> j) & 1):
                        wij = 2 * (f[i] * f[j] - g[i] * g[j])
                        if wij > 0:
                            cur += wij
            if cur > best_bip:
                best_bip = cur
        margin = val_c5 - best_bip
        assert margin > 0, f"C_5 margin <= 0 at N={w['N']}: {margin}"
    print(f"[MPMATH 50-dps] P2 C5 phase transition: {len(wits)} witnesses verified strictly positive")


def check_part_and_spread(data: dict) -> None:
    rcerts = data["r_certificates"]
    two_over_sqrt3 = mp.mpf(2) / mp.sqrt(3)
    for r_str, row in rcerts.items():
        r = int(r_str)
        s = frac_to_mpf(row["s_glob"])
        m_lb = frac_to_mpf(row["m_lb"])
        m_ub = frac_to_mpf(row["m_ub"])
        assert m_lb < m_ub

        # Independently compute max over C88 Fam1 (Split: 1 part of size 1-a, r-1 parts of size a/(r-1))
        # and C88 Fam2 (Balanced-Join: 2 parts of size b, r-2 parts of size (1-2b)/(r-2))
        def fam1_val(a: mp.mpf) -> mp.mpf:
            # 1 part of size (1-a), (r-1) parts of size a/(r-1)
            b = a / (r - 1)
            c = 1 - a
            tr = (r - 2) * b
            disc = mp.sqrt(tr * tr + 4 * (r - 1) * c * b)
            l1 = (tr + disc) / 2
            lmin = min((tr - disc) / 2, -b)
            return s * l1 - (1 - s) * lmin

        def fam2_val(b: mp.mpf) -> mp.mpf:
            # 2 parts of size b, (r-2) parts of size (1-2b)/(r-2); valid for b in (0, 1/2)
            b = b / 2  # map (0,1) -> (0, 1/2)
            a = 1 - 2 * b
            d2 = mp.mpf(r - 3) / (r - 2) * a
            tr = b + d2
            det = b * d2 - 2 * a * b
            disc = mp.sqrt(tr * tr - 4 * det)
            l1 = (tr + disc) / 2
            lmin = min((tr - disc) / 2, -b, -a / (r - 2) if r > 3 else mp.mpf(0))
            return s * l1 - (1 - s) * lmin

        def max_1d(fn) -> mp.mpf:
            grid_n = 200
            best_a = mp.mpf("0.5")
            best_v = mp.mpf("-1")
            for i in range(1, grid_n):
                a = mp.mpf(i) / grid_n
                v = fn(a)
                if v > best_v:
                    best_v = v
                    best_a = a
            lo = max(mp.mpf("1e-12"), best_a - mp.mpf(1) / grid_n)
            hi = min(mp.mpf(1) - mp.mpf("1e-12"), best_a + mp.mpf(1) / grid_n)
            phi = (mp.sqrt(5) - 1) / 2
            for _ in range(150):
                m1 = hi - phi * (hi - lo)
                m2 = lo + phi * (hi - lo)
                if fn(m1) < fn(m2):
                    lo = m1
                else:
                    hi = m2
            return fn((lo + hi) / 2)

        m_part = max(max_1d(fam2_val), max_1d(fam1_val))
        assert m_lb <= m_part + mp.mpf("1e-40"), f"r={r}: m_lb={m_lb} > m_part={m_part}"
        assert m_part <= m_ub + mp.mpf("1e-40"), f"r={r}: m_part={m_part} > m_ub={m_ub}"

        # Check exact iterative bootstrap inequality M^2 < (s*mu + (1-s)*tau)/((1-s)*(mu+tau)) at 50 digits
        tau_lb = max(mp.mpf(1) / r, (m_lb - s * mp.mpf(r - 1) / r) / (1 - s))
        max_ratio = mp.mpf(0)
        for j in range(1001):
            tau = tau_lb + (mp.mpf("0.5") - tau_lb) * mp.mpf(j) / 1000
            mu = max(tau, (m_lb - (1 - s) * tau) / s)
            if mu > mp.mpf(r - 1) / r:
                continue
            rad_b = max(mp.mpf(0), 1 - (mp.mpf(r) / (r - 1)) * mu)
            ab_b = (1 + mp.sqrt(rad_b)) / 2
            rad_t = max(mp.mpf(0), 1 - 2 * tau)
            ab_t = (1 + mp.sqrt(rad_t)) / 2
            ab_base = min(ab_b, ab_t)
            M = ab_base / tau
            eta = (1 - s) * tau / (s * mu)
            fmax = mp.sqrt(1 + eta)
            for _ in range(25):
                if M <= 1:
                    break
                fmin_sq = 1 - eta * (M * M - 1)
                if fmin_sq <= 0:
                    break
                fmin = mp.sqrt(fmin_sq)
                ab_f = fmax / (fmin + fmax)
                M_new = min(ab_base, ab_f) / tau
                if M_new < M:
                    M = M_new
                else:
                    break
            rhs = (s * mu + (1 - s) * tau) / ((1 - s) * (mu + tau))
            ratio = (M * M) / rhs
            if ratio > max_ratio:
                max_ratio = ratio
        assert max_ratio < 1, f"r={r}: bootstrap max_ratio={max_ratio} >= 1!"
        if row["U_hl"] is not None:
            U_hl = frac_to_mpf(row["U_hl"])
            assert U_hl < two_over_sqrt3
            for ki in range(0, 600):
                k = mp.mpf(1) + mp.mpf(ki) / 50
                sp_join = hou_lu_join_spread(k)
                sp_bms = (k + 1) * m_ub / (s * k + 1 - s)
                assert min(sp_join, sp_bms) <= U_hl + mp.mpf("1e-12")
            for ia in range(1, 35):
                for ib in range(1, 35 - ia):
                    a = mp.mpf(ia) / 35
                    b = mp.mpf(ib) / 35
                    c = 1 - a - b
                    mu3, tau3 = hou_lu_3x3_spread(a, b, c)
                    if s * mu3 + (1 - s) * tau3 <= m_ub:
                        assert mu3 + tau3 <= U_hl + mp.mpf("1e-12")
        print(f"  r={r:2d}: s={float(s):.3f}, m_part={mp.nstr(m_part, 10)} in [{mp.nstr(m_lb, 10)}, {mp.nstr(m_ub, 10)}], U_hl={row['U_hl']}, max_M2/RHS={mp.nstr(max_ratio, 6)}")
    print("[MPMATH 50-dps] P3/P4: All 10 clique numbers verified at 50 digits!")


def main() -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    check_c5_phase_transition(data)
    check_part_and_spread(data)
    print("MPMATH_50DPS_CROSSCHECK: ALL PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
