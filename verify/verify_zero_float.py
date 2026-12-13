"""Exact zero-float rational and symbolic verifier for:
'Complete Exact Phase Diagrams for Poisson Renyi-Entropy Maximality
 and Schur Majorization over Ultra-Log-Concave and Binomial Laws'

Every computation uses exclusively Python int, fractions.Fraction, and
exact SymPy rational/polynomial arithmetic. Zero floating-point literals,
zero float() calls, and zero floating-point numerical libraries appear
anywhere in this file (enforced by self-auditing AST check).
"""

from __future__ import annotations

import ast
import pathlib
import sys
from fractions import Fraction
import sympy as sp


# ---------------------------------------------------------------------------
# 0. AST zero-float self-audit (must return (0, 0, 0))
# ---------------------------------------------------------------------------
FORBIDDEN_IMPORTS = {
    "math",
    "cmath",
    "numpy",
    "scipy",
    "mpmath",
    "decimal",
    "statistics",
    "random",
}


def audit_zero_float_ast(source_path: pathlib.Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, float_imports) for source_path."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    float_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in {
                "evalf",
                "n",
                "Float",
            }:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                float_imports += 1

    return (float_literals, float_calls, float_imports)


# ---------------------------------------------------------------------------
# 1. Rigorous exact rational interval arithmetic for exp(r) and ln(r)
# ---------------------------------------------------------------------------
def exp_rat_interval(x: Fraction, n_terms: int = 30) -> tuple[Fraction, Fraction]:
    """Return exact rational [lo, hi] enclosing exp(x) for any rational x.

    For x >= 0: uses Taylor partial sum S_N + rigorous geometric remainder
    assuming N + 1 > x, where R_N <= (x^{N+1}/(N+1)!) * 1 / (1 - x/(N+1)).
    For x < 0: computes interval for exp(-x) and takes reciprocals.
    """
    if x == 0:
        return (Fraction(1), Fraction(1))
    if x < 0:
        lo_pos, hi_pos = exp_rat_interval(-x, n_terms=n_terms)
        return (Fraction(1) / hi_pos, Fraction(1) / lo_pos)

    assert n_terms + 1 > x, "n_terms must exceed x for geometric tail bound"
    partial = Fraction(0)
    term = Fraction(1)
    for k in range(n_terms + 1):
        partial += term
        term = term * x / (k + 1)
    # Now term == x^{n_terms+1} / (n_terms+1)!
    ratio = x / (n_terms + 2)
    assert ratio < 1, "tail geometric ratio must be strictly less than 1"
    rem_hi = term / (Fraction(1) - ratio)
    return (partial, partial + rem_hi)


def ln_rat_interval(r: Fraction, n_terms: int = 16) -> tuple[Fraction, Fraction]:
    """Return exact rational [lo, hi] enclosing ln(r) for rational r > 0.

    Uses ln(r) = 2 * artanh(y) with y = (r - 1) / (r + 1), |y| < 1:
        ln(r) = 2 * sum_{m=0}^{N-1} y^{2m+1} / (2m+1) + R_N,
    with rigorous remainder bound:
        0 <= R_N <= 2 * y^{2N+1} / ((2N+1) * (1 - y^2))   for y >= 0.
    """
    assert r > 0, "ln argument must be strictly positive"
    if r == 1:
        return (Fraction(0), Fraction(0))
    if r < 1:
        lo_inv, hi_inv = ln_rat_interval(Fraction(1) / r, n_terms=n_terms)
        return (-hi_inv, -lo_inv)

    y = (r - Fraction(1)) / (r + Fraction(1))
    assert abs(y) < 1, "artanh argument must satisfy |y| < 1"
    y2 = y * y
    partial = Fraction(0)
    ypow = y
    for m in range(n_terms):
        partial += Fraction(2) * ypow / (2 * m + 1)
        ypow *= y2
    # ypow == y^{2*n_terms + 1}
    rem_hi = Fraction(2) * ypow / ((2 * n_terms + 1) * (Fraction(1) - y2))
    return (partial, partial + rem_hi)


def poisson_f2_interval(
    lam: Fraction, k_max: int = 22
) -> tuple[Fraction, Fraction]:
    """Return exact rational [lo, hi] enclosing F_2(lam) = sum_{k>=0} q_k(lam)^2.

    Uses F_2(lam) = exp(-2*lam) * sum_{k>=0} lam^{2k} / (k!)^2 with a rigorous
    geometric tail bound requiring (lam / (k_max + 1))^2 < 1.
    """
    assert lam > 0
    assert lam < k_max + 1, "k_max must exceed lam for geometric tail bound"
    s_lo = Fraction(0)
    term = Fraction(1)
    lam2 = lam * lam
    for k in range(k_max + 1):
        s_lo += term
        term = term * lam2 / ((k + 1) * (k + 1))
    # Now term == lam^{2*(k_max+1)} / ((k_max+1)!)^2
    ratio = lam2 / ((k_max + 2) * (k_max + 2))
    assert ratio < 1, "tail ratio must satisfy ratio < 1"
    s_hi = s_lo + term / (Fraction(1) - ratio)
    e_lo, e_hi = exp_rat_interval(-2 * lam, n_terms=35)
    return (e_lo * s_lo, e_hi * s_hi)


# ---------------------------------------------------------------------------
# 2. Symbolic & polynomial certificates
# ---------------------------------------------------------------------------
def check_poly_all_positive(
    poly: sp.Poly, label: str
) -> tuple[int, int, int]:
    """Assert every nonzero coefficient of poly is strictly positive."""
    terms = poly.terms()
    assert len(terms) > 0, f"{label}: zero polynomial"
    neg = [(m, c) for m, c in terms if c <= 0]
    assert len(neg) == 0, f"{label}: found non-positive coeffs: {neg[:5]}"
    return (poly.total_degree(), len(terms), min(int(c) for _, c in terms))


def verify_c1_pade_identities() -> None:
    """Certify the three elementary rational logarithm derivative identities."""
    u, v = sp.symbols("u v", positive=True)
    # (L1) d/du [ln(1+u) - u(6+3u)/(6+6u+u^2)] = u^4 / ((1+u)(6+6u+u^2)^2)
    d1 = sp.simplify(
        1 / (1 + u) - sp.diff(u * (6 + 3 * u) / (6 + 6 * u + u**2), u)
    )
    assert sp.simplify(d1 - u**4 / ((1 + u) * (6 + 6 * u + u**2) ** 2)) == 0

    # (L2) d/du [-u(6-3u)/(6-6u+u^2) - ln(1-u)] = u^4 / ((1-u)(6-6u+u^2)^2)
    d2 = sp.simplify(
        sp.diff(-u * (6 - 3 * u) / (6 - 6 * u + u**2), u) + 1 / (1 - u)
    )
    assert sp.simplify(d2 - u**4 / ((1 - u) * (6 - 6 * u + u**2) ** 2)) == 0

    # (L3) d/dv [2v + 2v^3/(3(1-v^2)) - 2 artanh(v)] = 4v^4 / (3(1-v^2)^2)
    d3 = sp.simplify(
        sp.diff(2 * v + sp.Rational(2, 3) * v**3 / (1 - v**2), v)
        - 2 / (1 - v**2)
    )
    assert sp.simplify(d3 - sp.Rational(4, 3) * v**4 / (1 - v**2) ** 2) == 0
    print("C1_PADE_IDENTITIES: PASS (3/3 exact rational derivative identities)")


def verify_c2_lower_mode_dominance() -> None:
    """Certify lower-mode dominance psi(k) > 0 for all k = 2 + m (m >= 0)."""
    m = sp.symbols("m", nonnegative=True)
    k = 2 + m
    y1 = k + 2
    y2 = k**2 + 2 * k
    lb_lhs = sp.Rational(2) / y1 + sp.Rational(2) / (3 * y1**3)
    ub_rhs = k * (sp.Rational(2) / y2 + sp.Rational(2) / (3 * y2 * (y2**2 - 1)))
    num, den = sp.fraction(sp.together(lb_lhs - ub_rhs))
    p_num = sp.Poly(sp.expand(num), m)
    p_den = sp.Poly(sp.expand(den), m)
    deg_n, terms_n, min_n = check_poly_all_positive(p_num, "C2_num")
    deg_d, terms_d, min_d = check_poly_all_positive(p_den, "C2_den")
    assert p_num.all_coeffs() == [2, 36, 262, 980, 1966, 1972, 752]
    print(
        f"C2_LOWER_MODE: PASS (num deg={deg_n}, terms={terms_n}, min_coeff={min_n}; "
        f"den deg={deg_d}, terms={terms_d}, min_coeff={min_d})"
    )


def verify_c3_upper_mode_dominance() -> None:
    """Certify upper-mode dominance for all a = 1+A, k = 1+K (A, K >= 0)."""
    A, K = sp.symbols("A K", nonnegative=True)
    a = 1 + A
    k = 1 + K
    s = a / (a + k + 2)
    u1 = sp.Rational(1) / (a + k)
    lb1 = (a + k) * u1 * (6 + 3 * u1) / (6 + 6 * u1 + u1**2)
    u2 = sp.Rational(1) / (k + s)
    v2 = u2 / (2 + u2)
    ub2 = k * (2 * v2 + sp.Rational(2, 3) * v2**3 / (1 - v2**2))
    u3 = s / (k + 1)
    ub3 = u3
    num, den = sp.fraction(sp.together(lb1 - ub2 - ub3))
    p_num = sp.Poly(sp.expand(num), A, K)
    p_den = sp.Poly(sp.expand(den), A, K)
    deg_n, terms_n, min_n = check_poly_all_positive(p_num, "C3_num")
    deg_d, terms_d, min_d = check_poly_all_positive(p_den, "C3_den")
    print(
        f"C3_UPPER_MODE: PASS (num deg={deg_n}, terms={terms_n}, min_coeff={min_n}; "
        f"den deg={deg_d}, terms={terms_d}, min_coeff={min_d})"
    )


def verify_c4_case3_upper_neighbor() -> None:
    """Certify Case 3a (a=n) and Case 3b (a<n, d_{a+1} > 0) of Theorem 2."""
    # Case 3a: n = 2, 3 exact rational checks and n >= 4 uniform check
    # Need 1 + n / (1 + sqrt(n(n+1)/2)) < (1 + 1/n)^n
    # Equivalently ((1 + 1/n)^n - 1) * (1 + sqrt(n(n+1)/2)) > n
    # Equivalently (n / ((1+1/n)^n - 1) - 1)^2 < n(n+1)/2
    for n in (2, 3):
        lhs = (Fraction(n + 1, n) ** n) - Fraction(1)
        rhs_sq = Fraction(n * (n + 1), 2)
        gap = Fraction(n) / lhs - Fraction(1)
        assert gap > 0
        assert gap * gap < rhs_sq, f"Case 3a failed at n={n}"
    # For n >= 4: 1 + n/(1 + sqrt(n(n+1)/2)) < 1 + sqrt(2) < (5/4)^4 <= (1+1/n)^n
    b4 = Fraction(5, 4) ** 4 - Fraction(1)
    assert b4 * b4 > Fraction(2), "(5/4)^4 - 1 must exceed sqrt(2)"

    # Case 3b: k = 1+K, a = k+2+A (K, A >= 0), s = (a-k-1)/(2(a+k+2))
    K, A = sp.symbols("K A", nonnegative=True)
    k = 1 + K
    a = k + 2 + A
    s = (a - k - 1) / (2 * (a + k + 2))
    u1 = sp.Rational(1) / (a + k)
    lb1 = (a + k) * u1 * (6 + 3 * u1) / (6 + 6 * u1 + u1**2)
    u2 = sp.Rational(1) / (k + s)
    v2 = u2 / (2 + u2)
    ub2 = (k - 1) * (2 * v2 + sp.Rational(2, 3) * v2**3 / (1 - v2**2))
    u3 = (1 + s) / k
    v3 = u3 / (2 + u3)
    ub3 = 2 * v3 + sp.Rational(2, 3) * v3**3 / (1 - v3**2)
    num, den = sp.fraction(sp.together(lb1 - ub2 - ub3))
    p_num = sp.Poly(sp.expand(num), K, A)
    p_den = sp.Poly(sp.expand(den), K, A)
    deg_n, terms_n, min_n = check_poly_all_positive(p_num, "C4_num")
    deg_d, terms_d, min_d = check_poly_all_positive(p_den, "C4_den")
    print(
        f"C4_CASE3_UPPER_NEIGHBOR: PASS (Case3a n=2,3,>=4 exact; "
        f"Case3b num deg={deg_n}, terms={terms_n}, min_coeff={min_n}; "
        f"den deg={deg_d}, terms={terms_d}, min_coeff={min_d})"
    )


def verify_c5_case4_pair_dominance() -> None:
    """Certify Case 4 I_2 = {b-1, b} monotonicity in t and endpoint positivity."""
    B, D, T = sp.symbols("B D T", nonnegative=True)
    b = 2 + B
    k = b - 1 + D  # = 1 + B + D

    # Part A: Prove d/dt ln((b_{b-1}^n + b_b^n)/(b_{b-1}^{n+1} + b_b^{n+1})) < 0
    # for all b >= 2, k >= b-1, and t in (0, 1/2).
    # Substitute t = 1 / (2 + T) ?? Better: t in (0, 1/2) <=> t = T / (2*(1 + T)) for T > 0!
    t_sym = sp.symbols("t", positive=True)
    cn_t = 1 + b * (k - t_sym) / ((k + 1) * (b + t_sym))
    cn1_t = 1 + b * (k + 1 - t_sym) / ((k + 2) * (b + t_sym))
    # d/dt phi_expr = -t / ((k+1-t)(k-t))
    d_dt = (
        -t_sym / ((k + 1 - t_sym) * (k - t_sym))
        + sp.diff(cn_t, t_sym) / cn_t
        - sp.diff(cn1_t, t_sym) / cn1_t
    )
    # Substitute t_sym = T / (2*(1 + T)) (covers all t in (0, 1/2) for T > 0)
    neg_d_dt = sp.together(-d_dt.subs(t_sym, T / (2 * (1 + T))))
    mn_num, mn_den = sp.fraction(neg_d_dt)
    pm_num = sp.Poly(sp.expand(mn_num), B, D, T)
    pm_den = sp.Poly(sp.expand(mn_den), B, D, T)
    m_deg, m_terms, m_min = check_poly_all_positive(pm_num, "C5_monotone_num")
    check_poly_all_positive(pm_den, "C5_monotone_den")

    # Part B: At t = (k + 1 - b) / (2*(b + k + 2)), certify w > 0 and Padé LB > 0
    t = (k + 1 - b) / (2 * (b + k + 2))
    cn = 1 + b * (k - t) / ((k + 1) * (b + t))
    cn1 = 1 + b * (k + 1 - t) / ((k + 2) * (b + t))
    w = sp.together(cn1 / cn - 1)
    wn, wd = sp.fraction(w)
    check_poly_all_positive(sp.Poly(sp.expand(wn), B, D), "C5_w_num")
    check_poly_all_positive(sp.Poly(sp.expand(wd), B, D), "C5_w_den")

    u1 = sp.Rational(1) / (b + k)
    u2 = t / (k + 1 - t)
    u3 = sp.Rational(1) / (k - t)
    v3 = u3 / (2 + u3)
    lb1 = (b + k) * u1 * (6 + 3 * u1) / (6 + 6 * u1 + u1**2)
    lb2 = u2 * (6 + 3 * u2) / (6 + 6 * u2 + u2**2)
    ub3 = k * (2 * v3 + sp.Rational(2, 3) * v3**3 / (1 - v3**2))
    num, den = sp.fraction(sp.together(lb1 + lb2 - ub3 - w))
    p_num = sp.Poly(sp.expand(num), B, D)
    p_den = sp.Poly(sp.expand(den), B, D)
    deg_n, terms_n, min_n = check_poly_all_positive(p_num, "C5_pade_num")
    deg_d, terms_d, min_d = check_poly_all_positive(p_den, "C5_pade_den")
    print(
        f"C5_CASE4_PAIR: PASS (monotone -d/dt num deg={m_deg}, terms={m_terms}, min={m_min}; "
        f"Pade num deg={deg_n}, terms={terms_n}, min={min_n}; "
        f"den deg={deg_d}, terms={terms_d}, min={min_d})"
    )


def verify_c6_abel_strict_separation() -> None:
    """Certify Theorem 3 strict separation on (1, sqrt(2))."""
    # Part A: Certify f''(sqrt(2)) = ln(2) + sqrt(2) - 2 > 107/1000 > 0
    ln2_lo, ln2_hi = ln_rat_interval(Fraction(2), n_terms=14)
    sqrt2_lo = Fraction(1414213, 1000000)
    assert sqrt2_lo * sqrt2_lo < Fraction(2)
    f2_lo = ln2_lo + sqrt2_lo - Fraction(2)
    assert f2_lo > Fraction(107, 1000), f"f''(sqrt(2)) LB too small: {f2_lo}"

    # Part B: Exact rational Abel Padé expression with c_bar = (2-lam^2)/(2-lam)
    x, lam = sp.symbols("x lam", positive=True)
    c_bar = (2 - lam**2) / (2 - lam)
    u = lam / x
    pade_expr = (
        -u * (6 - 3 * u) / (6 - 6 * u + u**2)
        + lam * (x - 1) / (x * (x - lam))
        + c_bar * lam / (x * (x * (lam + c_bar) - c_bar * lam))
    )
    y, t = sp.symbols("y t", nonnegative=True)
    # Substitute x = 2 + y (y >= 0), lam = 1 + t (t in (0, sqrt(2)-1) subset (0, 1/2))
    expr_yt = sp.together(pade_expr.subs({x: 2 + y, lam: 1 + t}))
    num, den = sp.fraction(expr_yt)

    # Check denominator > 0 for y >= 0, t in (0, 1/2) via t = T / (2*(1+T))
    T = sp.symbols("T", nonnegative=True)
    # Actually substitute t = 1/(2*(1+U)) for U > 0? Even better:
    # t in (0, 1/2) <=> t = T / (2*(1 + T)) for T > 0!
    neg_num_yT = sp.together((-num).subs(t, T / (2 * (1 + T))))
    nn_n, nn_d = sp.fraction(neg_num_yT)
    p_nn = sp.Poly(sp.expand(nn_n), y, T)
    p_nd = sp.Poly(sp.expand(nn_d), y, T)
    deg_n, terms_n, min_n = check_poly_all_positive(p_nn, "C6_abel_neg_num")
    check_poly_all_positive(p_nd, "C6_abel_neg_num_den")

    den_yT = sp.together(den.subs(t, T / (2 * (1 + T))))
    dn_n, dn_d = sp.fraction(den_yT)
    check_poly_all_positive(sp.Poly(sp.expand(dn_n), y, T), "C6_abel_den_num")
    check_poly_all_positive(sp.Poly(sp.expand(dn_d), y, T), "C6_abel_den_den")

    # Also verify exact explicit polynomial identity in (y, t) quoted in the paper:
    # -num = (1+t)^2 * (P3(t) y^3 + P2(t) y^2 + P1(t) y + P0(t))
    # where P3..P0 are explicit polynomials in t, each positive on (0, 1/2)!
    p_y = sp.Poly(sp.expand(-num), y)
    assert p_y.degree() == 3
    coeffs_div = [sp.expand(sp.cancel(c / (1 + t) ** 2)) for c in p_y.all_coeffs()]
    for idx, poly_t in enumerate(coeffs_div):
        deg_y = 3 - idx
        # Verify exact divisibility by (1+t)^2
        assert sp.expand(poly_t * (1 + t) ** 2 - p_y.all_coeffs()[idx]) == 0
        # Verify strict positivity on t in (0, 1/2) via t = T/(2*(1+T))
        qt = sp.together(poly_t.subs(t, T / (2 * (1 + T))))
        qn, qd = sp.fraction(qt)
        check_poly_all_positive(sp.Poly(sp.expand(qn), T), f"C6_P{deg_y}")
        check_poly_all_positive(sp.Poly(sp.expand(qd), T), f"C6_P{deg_y}_den")

    print(
        f"C6_ABEL_SEPARATION: PASS (f''(sqrt(2)) > {f2_lo}; "
        f"Abel Pade -num in (y, T): deg={deg_n}, terms={terms_n}, min={min_n}; "
        f"all P3..P0 > 0 on t in (0, 1/2))"
    )


def verify_c7_counterexamples_and_identities() -> None:
    """Certify discrete heat identity, exact-Q ULC counterexamples, and Omega."""
    # 1. Exact discrete heat telescoping identity:
    #    q_k * (2*lam*k - k*(k-1) - lam^2) = -lam^2 * (q_k - 2*q_{k-1} + q_{k-2})
    # Check symbolically using q_{k-1} = (k/lam)*q_k and q_{k-2} = (k*(k-1)/lam^2)*q_k!
    lam_s, k_s = sp.symbols("lam k")
    lhs_h = 2 * lam_s * k_s - k_s * (k_s - 1) - lam_s**2
    rhs_h = -(lam_s**2) * (1 - 2 * k_s / lam_s + k_s * (k_s - 1) / lam_s**2)
    assert sp.simplify(lhs_h - rhs_h) == 0

    # 2. Exact-Q ULC(6/13) counterexample for alpha = 2:
    #    p = (8/13, 4/13, 1/13)
    p_a2 = [Fraction(8, 13), Fraction(4, 13), Fraction(1, 13)]
    lam_a2 = Fraction(6, 13)
    assert sum(p_a2) == 1
    assert sum(k * pk for k, pk in enumerate(p_a2)) == lam_a2
    # ULC condition: k * p_k^2 >= (k+1) * p_{k-1} * p_{k+1} for k = 1
    assert 1 * p_a2[1] ** 2 >= 2 * p_a2[0] * p_a2[2]
    p_a2_sq = sum(pk * pk for pk in p_a2)  # = 81/169
    assert p_a2_sq == Fraction(81, 169)
    f2_lo_a2, f2_hi_a2 = poisson_f2_interval(lam_a2, k_max=20)
    assert p_a2_sq < f2_lo_a2, "ULC(6/13) must beat Pois(6/13) at alpha=2"
    margin_a2 = f2_lo_a2 - p_a2_sq
    assert margin_a2 > Fraction(48, 10000)

    # 3. Exact-Q ULC(1) counterexample for alpha = 2 (integer mean!):
    #    Supported on {0, 1, 2, 3, 4} with w = (1, r, r^2/2, r^3/6, (1 - r^2/2 - r^3/3)/3)
    #    at r = 51/50. Exact mean = 1 (since w_2 + 2*w_3 + 3*w_4 = 1 = w_0).
    r1 = Fraction(51, 50)
    w1 = [
        Fraction(1),
        r1,
        r1**2 / Fraction(2),
        r1**3 / Fraction(6),
        (Fraction(1) - r1**2 / Fraction(2) - r1**3 / Fraction(3)) / Fraction(3),
    ]
    assert all(wi > 0 for wi in w1)
    Z1 = sum(w1)
    p1 = [wi / Z1 for wi in w1]
    assert sum(p1) == 1
    assert sum(k * pk for k, pk in enumerate(p1)) == 1
    for k in range(1, len(p1) - 1):
        assert k * p1[k] ** 2 >= (k + 1) * p1[k - 1] * p1[k + 1]
    p1_sq = sum(pk * pk for pk in p1)
    f2_lo_1, f2_hi_1 = poisson_f2_interval(Fraction(1), k_max=22)
    assert p1_sq < f2_lo_1, "ULC(1) must beat Pois(1) at alpha=2"
    margin_1 = f2_lo_1 - p1_sq
    assert margin_1 > Fraction(5, 10000)

    # 4. Exact-Q ULC(3/2) counterexample for alpha = infinity:
    #    p = (1/6, 1/3, 1/3, 1/6)
    p_inf = [Fraction(1, 6), Fraction(1, 3), Fraction(1, 3), Fraction(1, 6)]
    assert sum(p_inf) == 1
    assert sum(k * pk for k, pk in enumerate(p_inf)) == Fraction(3, 2)
    for k in range(1, len(p_inf) - 1):
        assert k * p_inf[k] ** 2 >= (k + 1) * p_inf[k - 1] * p_inf[k + 1]
    e_m32_lo, e_m32_hi = exp_rat_interval(Fraction(-3, 2), n_terms=30)
    q1_lo = Fraction(3, 2) * e_m32_lo
    assert max(p_inf) == Fraction(1, 3) < q1_lo
    margin_inf = q1_lo - Fraction(1, 3)
    assert margin_inf > Fraction(13, 10000)

    # 5. Exact-Q ULC(1/2) counterexample for alpha = infinity: Bern(1/2)
    e_m12_lo, _ = exp_rat_interval(Fraction(-1, 2), n_terms=25)
    assert Fraction(1, 2) < e_m12_lo

    # 6. Lambert-Omega constant enclosure: Omega in (5671/10000, 5672/10000)
    om_lo = Fraction(5671, 10000)
    om_hi = Fraction(5672, 10000)
    _, e_om_lo_hi = exp_rat_interval(om_lo, n_terms=25)
    e_om_hi_lo, _ = exp_rat_interval(om_hi, n_terms=25)
    assert om_lo * e_om_lo_hi < Fraction(1)
    assert om_hi * e_om_hi_lo > Fraction(1)

    # 7. Exact rational Binomial Schur majorization checks:
    #    Failure at lam = 13/10 in (1, sqrt(2)), n = 10:
    def bin_pmf_exact(n: int, lam_q: Fraction) -> list[Fraction]:
        p = lam_q / n
        q = Fraction(1) - p
        res = []
        comb = 1
        for k in range(n + 1):
            res.append(Fraction(comb) * (p**k) * (q ** (n - k)))
            comb = comb * (n - k) // (k + 1)
        return res

    # Failure for lam = 13/10 (top-2 of B_11 is {1, 0}):
    b10 = bin_pmf_exact(10, Fraction(13, 10))
    b11 = bin_pmf_exact(11, Fraction(13, 10))
    assert b11[1] > b11[0] > b11[2]
    assert (b10[1] + b10[0]) < (b11[1] + b11[0])  # S_2 < 0!

    # Failure for lam = 1/2 (top-1 of B_3 is {0}):
    b2_h = bin_pmf_exact(2, Fraction(1, 2))
    b3_h = bin_pmf_exact(3, Fraction(1, 2))
    assert b2_h[0] < b3_h[0]  # S_1 < 0!

    # Holding for lam = 1, 3/2, 2 across n = 2..8:
    for lam_ok in (Fraction(1), Fraction(3, 2), Fraction(2)):
        for n in range(2, 9):
            bn = bin_pmf_exact(n, lam_ok) + [Fraction(0)]
            bn1 = bin_pmf_exact(n + 1, lam_ok)
            s_bn = sorted(bn, reverse=True)
            s_bn1 = sorted(bn1, reverse=True)
            acc_n = Fraction(0)
            acc_n1 = Fraction(0)
            for a_val, b_val in zip(s_bn, s_bn1):
                acc_n += a_val
                acc_n1 += b_val
                assert acc_n >= acc_n1

    print(
        f"C7_COUNTEREXAMPLES_AND_IDENTITIES: PASS "
        f"(heat identity exact; ULC(6/13) a=2 margin>{Fraction(48,10000)}; "
        f"ULC(1) a=2 margin>{Fraction(5,10000)}; ULC(3/2) a=inf margin>{Fraction(13,10000)}; "
        f"Omega in ({om_lo}, {om_hi}); Schur exact checks PASS)"
    )


def main() -> int:
    this_file = pathlib.Path(__file__).resolve()
    ast_counts = audit_zero_float_ast(this_file)
    print(f"AST_ZERO_FLOAT_AUDIT: {ast_counts}")
    assert ast_counts == (0, 0, 0), f"AST audit failed: {ast_counts}"

    verify_c1_pade_identities()
    verify_c2_lower_mode_dominance()
    verify_c3_upper_mode_dominance()
    verify_c4_case3_upper_neighbor()
    verify_c5_case4_pair_dominance()
    verify_c6_abel_strict_separation()
    verify_c7_counterexamples_and_identities()

    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
