"""Pytest suite (with adversarial negative controls) for:
'Complete Exact Phase Diagrams for Poisson Renyi-Entropy Maximality
 and Schur Majorization over Ultra-Log-Concave and Binomial Laws'
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

import mpmath as mp
import pytest
import sympy as sp

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verify import hp_check, verify_zero_float as vzf  # noqa: E402


# ---------------------------------------------------------------------------
# Positive tests: Zero-float certificates and high-precision checks
# ---------------------------------------------------------------------------
def test_ast_zero_float_self_audit() -> None:
    src = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.audit_zero_float_ast(src) == (0, 0, 0)


def test_exact_rational_intervals_enclose_mpmath() -> None:
    with mp.workdps(60):
        for q in (Fraction(-3, 2), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(2)):
            lo, hi = vzf.exp_rat_interval(q, n_terms=30)
            val = mp.exp(mp.mpf(q.numerator) / q.denominator)
            assert mp.mpf(lo.numerator) / lo.denominator <= val <= mp.mpf(hi.numerator) / hi.denominator
        for q in (Fraction(1, 3), Fraction(1), Fraction(2), Fraction(7, 5)):
            lo, hi = vzf.ln_rat_interval(q, n_terms=16)
            val = mp.log(mp.mpf(q.numerator) / q.denominator)
            assert mp.mpf(lo.numerator) / lo.denominator <= val <= mp.mpf(hi.numerator) / hi.denominator


def test_all_zero_float_certificates() -> None:
    vzf.verify_c1_pade_identities()
    vzf.verify_c2_lower_mode_dominance()
    vzf.verify_c3_upper_mode_dominance()
    vzf.verify_c4_case3_upper_neighbor()
    vzf.verify_c5_case4_pair_dominance()
    vzf.verify_c6_abel_strict_separation()
    vzf.verify_c7_counterexamples_and_identities()


def test_bregman_stability_and_ulc_counterexamples() -> None:
    hp_check.check_2_bregman_stability()
    hp_check.check_3_ulc_failure_and_skewness()


def test_schur_and_strict_separation_on_1_sqrt2() -> None:
    hp_check.check_4_schur_and_strict_separation()


def test_lambert_omega_threshold() -> None:
    hp_check.check_5_lambert_omega()


# ---------------------------------------------------------------------------
# Adversarial negative controls
# ---------------------------------------------------------------------------
def test_negative_control_ast_catches_floats(tmp_path: pathlib.Path) -> None:
    bad1 = tmp_path / "bad_lit.py"
    bad1.write_text("x = 0.5\n", encoding="utf-8")
    assert vzf.audit_zero_float_ast(bad1) == (1, 0, 0)

    bad2 = tmp_path / "bad_call.py"
    bad2.write_text("x = float(1)\n", encoding="utf-8")
    assert vzf.audit_zero_float_ast(bad2) == (0, 1, 0)

    bad3 = tmp_path / "bad_imp.py"
    bad3.write_text("import math\n", encoding="utf-8")
    assert vzf.audit_zero_float_ast(bad3) == (0, 0, 1)


def test_negative_control_interval_domain_and_tail_guards() -> None:
    with pytest.raises(AssertionError):
        vzf.ln_rat_interval(Fraction(0))
    with pytest.raises(AssertionError):
        vzf.ln_rat_interval(Fraction(-1, 2))
    with pytest.raises(AssertionError):
        vzf.exp_rat_interval(Fraction(10), n_terms=5)
    with pytest.raises(AssertionError):
        vzf.poisson_f2_interval(Fraction(10), k_max=5)


def test_negative_control_poly_positivity_rejects_negative_coeff() -> None:
    m = sp.symbols("m")
    bad_poly = sp.Poly(2 * m**2 - m + 1, m)
    with pytest.raises(AssertionError):
        vzf.check_poly_all_positive(bad_poly, "perturbed_poly")


def test_negative_control_non_ulc_rejected() -> None:
    # Uniform on {0,1,2,3} has mean 3/2 and max 1/4, but is NOT ULC:
    # at k=1: 1*(1/4)^2 = 1/16 < 2*(1/4)*(1/4) = 1/8.
    p_unif = [Fraction(1, 4)] * 4
    ulc_ok = all(
        k * p_unif[k] ** 2 >= (k + 1) * p_unif[k - 1] * p_unif[k + 1]
        for k in range(1, len(p_unif) - 1)
    )
    assert not ulc_ok


@pytest.mark.parametrize("lam_str,n", [("0.5", 20), ("1.05", 20), ("1.3", 30), ("1.40", 120)])
def test_negative_control_schur_fails_outside_threshold(lam_str: str, n: int) -> None:
    with mp.workdps(60):
        lam = mp.mpf(lam_str)
        # For lam in (0, 1) U (1, sqrt(2)), B_n(lam) fails to Schur-majorize B_{n+1}(lam)
        # once n exceeds the onset threshold O((sqrt(2) - lam)^{-1}).
        bn = sorted(hp_check.bin_pmf(n, lam) + [mp.mpf(0)], reverse=True)
        bn1 = sorted(hp_check.bin_pmf(n + 1, lam), reverse=True)
        min_psum = mp.mpf(0)
        acc = mp.mpf(0)
        for a, b in zip(bn, bn1):
            acc += a - b
            if acc < min_psum:
                min_psum = acc
        assert min_psum < -mp.mpf("1e-7"), f"Expected Schur violation at lam={lam_str}, n={n}"


def test_negative_control_binomial_beats_poisson_above_alpha_star() -> None:
    with mp.workdps(60):
        lam = mp.mpf("0.5")
        a_star = hp_check.solve_alpha_star(lam, k_max=70)
        q = hp_check.pois_pmf(lam, k_max=70)
        b20 = hp_check.bin_pmf(20, lam)
        # Above alpha_*(0.5) ~ 1.4391: Binomial beats Poisson
        assert hp_check.renyi_entropy(b20, mp.mpf("2.0")) > hp_check.renyi_entropy(q, mp.mpf("2.0"))
        # Below alpha_*(0.5): Poisson beats Binomial
        assert a_star > mp.mpf("1.4")
        assert hp_check.renyi_entropy(b20, mp.mpf("1.2")) < hp_check.renyi_entropy(q, mp.mpf("1.2"))
