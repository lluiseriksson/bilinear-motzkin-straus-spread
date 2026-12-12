import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))
import verify_zero_float as v  # noqa: E402

DATA = json.loads((ROOT / "data" / "c89_certificates.json").read_text(encoding="utf-8"))

def test_ast_zero_float():
    assert v.ast_audit(ROOT / "verify" / "verify_zero_float.py") == (0, 0, 0)

def test_pillar1_bms_identity_and_domination():
    assert v.verify_pillar1() == 24

def test_pillar1_bms_arbitrary_non_regular():
    # Random-looking asymmetric 6-vertex K4-free graph (W5 minus an edge) with asymmetric (p, q)
    A = v.adj_join_clique(v.adj_cycle(5), 1)
    A[0][5] = A[5][0] = 0
    p = [Fraction(3), Fraction(11), Fraction(2), Fraction(17), Fraction(5), Fraction(13)]
    q = [Fraction(19), Fraction(1), Fraction(23), Fraction(4), Fraction(7), Fraction(2)]
    assert v.verify_universal_identity(A, p, q)
    col = v.bms_construct_rpart(A, p, q, 3)
    A_K = [[1 if col[i] != col[j] else 0 for j in range(6)] for i in range(6)]
    assert v.bms_bilin(A_K, p, q) >= v.bms_bilin(A, p, q)

def test_pillar2_c5_and_w5_phase_transition():
    assert v.verify_pillar2(DATA["c5_phase_transition_witnesses"]) == 5

def test_pillar2_rho_boundary_c5_fails_to_break():
    # At exact rho = 1, BMS guarantees NO violation on C5!
    A5 = v.adj_cycle(5)
    f = [Fraction(1), Fraction(100), Fraction(1), Fraction(10), Fraction(11)]
    g = [Fraction(-1), Fraction(100), Fraction(-1), Fraction(10), Fraction(11)]
    p = [f[i] + g[i] for i in range(5)]
    q = [f[i] - g[i] for i in range(5)]
    col = v.bms_construct_rpart(A5, p, q, 2)
    A_K = [[1 if col[i] != col[j] else 0 for j in range(5)] for i in range(5)]
    assert v.bms_bilin(A_K, p, q) >= v.bms_bilin(A5, p, q)

def test_pillar3_all_10_s_glob_certificates():
    r_certs = DATA["r_certificates"]
    assert len(r_certs) == 10
    for r_key, rec in r_certs.items():
        r = int(r_key)
        s = v.frac(rec["s_glob"])
        m_lb = v.verify_part_witness_lb(r, s, rec["part_witness"])
        assert m_lb == v.frac(rec["m_lb"])
        assert v.check_m_part_ub_quadratic(r, s, v.frac(rec["m_ub"]))
        assert v.verify_bootstrap_exact(r, s, m_lb, rec["n_fine"], rec["n_coarse"])

def test_pillar4_kc_and_unweighted_spread_bounds():
    assert v.verify_kc_gt_51_20()
    total_r, total_boxes, total_s_slices = v.verify_pillars3_and_4(DATA["r_certificates"])
    assert total_r == 10
    assert total_boxes == 128 and total_s_slices == 53

def test_pillar4_k4_free_improvement_over_naive():
    # K4-free: U_hl = 1.07884 < 1.09357 (naive Turan + HL) < 1.15470 (2/sqrt(3))
    r3 = DATA["r_certificates"]["3"]
    U3 = v.frac(r3["U_hl"])
    U3_elem = v.frac(r3["U_elem"])
    assert U3 == Fraction(26971, 25000)
    assert U3 < Fraction(108, 100)
    assert U3_elem < Fraction(1088, 1000)
    assert 3 * U3 * U3 < 4

def test_pillar5_adversarial_negative_controls():
    assert v.verify_negative_controls(DATA["r_certificates"]) == 6

def test_all_r_analytic_elementary_bound():
    # For every r >= 3, s = 1 - 1/r^2 satisfies r^2 * t * (5/4)^2 < 2*(1+t) where t = 1/(r^2 - 1)
    for r in range(3, 250):
        t = Fraction(1, r * r - 1)
        assert r * r * t * Fraction(25, 16) < 2 * (1 + t)
