"""High-precision (60-digit mpmath) independent verifier for:
'Complete Exact Phase Diagrams for Poisson Renyi-Entropy Maximality
 and Schur Majorization over Ultra-Log-Concave and Binomial Laws'
"""

from __future__ import annotations

import sys
import mpmath as mp

mp.mp.dps = 60


def pois_pmf(lam: mp.mpf, k_max: int = 120) -> list[mp.mpf]:
    em = mp.exp(-lam)
    out = [em]
    for k in range(1, k_max):
        out.append(out[-1] * lam / k)
    return out


def bin_pmf(n: int, lam: mp.mpf) -> list[mp.mpf]:
    p = lam / n
    if p == 1:
        return [mp.mpf(0)] * n + [mp.mpf(1)]
    q = 1 - p
    out = []
    c = mp.mpf(1)
    for k in range(n + 1):
        out.append(c * (p**k) * (q ** (n - k)))
        c = c * (n - k) / (k + 1)
    return out


def renyi_entropy(pmf: list[mp.mpf], alpha: mp.mpf | str) -> mp.mpf:
    if alpha == "inf":
        return -mp.log(max(pmf))
    a = mp.mpf(alpha)
    if a == 1:
        return -mp.fsum(p * mp.log(p) for p in pmf if p > 0)
    s = mp.fsum(p**a for p in pmf if p > 0)
    return mp.log(s) / (1 - a)


def trpois_pmf(lam: mp.mpf, M: int) -> list[mp.mpf]:
    """Unique right-truncated tilted Poisson on {0, ..., M} with mean lam."""
    assert 0 < lam < M

    def mean_of(r: mp.mpf) -> mp.mpf:
        num = mp.mpf(0)
        den = mp.mpf(1)
        term = mp.mpf(1)
        for k in range(1, M + 1):
            term = term * r / k
            den += term
            num += k * term
        return num / den

    lo = lam
    hi = lam * 2 + 2
    while mean_of(hi) < lam:
        hi *= 2
    for _ in range(220):
        mid = (lo + hi) / 2
        if mean_of(mid) < lam:
            lo = mid
        else:
            hi = mid
    r = (lo + hi) / 2
    w = [mp.mpf(1)]
    for k in range(1, M + 1):
        w.append(w[-1] * r / k)
    Z = mp.fsum(w)
    pmf = [wk / Z for wk in w]
    # Verify mean and ULC
    mean_err = abs(mp.fsum(k * pk for k, pk in enumerate(pmf)) - lam)
    assert mean_err < mp.mpf("1e-52"), f"TrPois mean error {mean_err}"
    for k in range(1, M):
        assert k * pmf[k] ** 2 >= (k + 1) * pmf[k - 1] * pmf[k + 1] - mp.mpf("1e-55")
    return pmf


def psi_poisson(lam: mp.mpf, alpha: mp.mpf, k_max: int = 80) -> mp.mpf:
    q = pois_pmf(lam, k_max)
    qa = [qk**alpha for qk in q]
    F = mp.fsum(qa)
    num = mp.fsum(
        qa[k] * (k * (k - 1) - 2 * lam * k + lam**2) for k in range(k_max)
    )
    return num / F


def solve_alpha_star(lam: mp.mpf, k_max: int = 80) -> mp.mpf:
    """Solve Psi(lam, alpha) = 0 on (1, inf) to 55-digit precision."""
    lo = mp.mpf("1") + mp.mpf("1e-12")
    assert psi_poisson(lam, lo, k_max) < 0
    hi = mp.mpf("2")
    while psi_poisson(lam, hi, k_max) <= 0:
        hi *= 2
    for _ in range(230):
        mid = (lo + hi) / 2
        if psi_poisson(lam, mid, k_max) < 0:
            lo = mid
        else:
            hi = mid
    root = (lo + hi) / 2
    res = abs(psi_poisson(lam, root, k_max))
    assert res < mp.mpf("1e-52"), f"alpha_star residual {res}"
    return root


def check_1_alpha_star_table_and_asymptotics() -> None:
    print("=== HP1: 50-digit alpha_*(lam) table & endpoint asymptotics ===")
    lams = ["0.05", "0.1", "0.2", "0.3", "0.5", "0.7", "0.8", "0.9", "0.95", "0.99"]
    prev = mp.mpf(1)
    for ls in lams:
        lam = mp.mpf(ls)
        a_star = solve_alpha_star(lam, k_max=90)
        assert a_star > prev, "alpha_*(lam) must be strictly increasing"
        prev = a_star
        print(f"  lam={ls:>4}: alpha_* = {mp.nstr(a_star, 25)}")

    # Small-lambda asymptotic: alpha_*(lam) - 1 ~ ln(2) / (ln(1/lam))^2
    for ls in ("1e-4", "1e-6", "1e-9"):
        lam = mp.mpf(ls)
        a_star = solve_alpha_star(lam, k_max=50)
        pred = mp.log(2) / (mp.log(1 / lam) ** 2)
        rel = abs((a_star - 1) / pred - 1)
        assert rel < mp.mpf("0.15"), f"Small-lam asymptotic mismatch at {ls}: {rel}"

    # Near-1 asymptotic:
    # (alpha_*(1 - d) - 2) * 2^{alpha_*(1 - d)} * d = 1 + O(d * ln(1/d)^2)
    # <=> alpha_*(1 - d) = 2 + W(ln(2) / (4*d)) / ln(2) + O(d * ln(1/d))
    for ds, tol_prod, tol_w in (
        ("1e-3", "2e-2", "2e-2"),
        ("1e-5", "5e-4", "5e-4"),
        ("1e-8", "1e-6", "1e-6"),
        ("1e-12", "1e-9", "1e-9"),
    ):
        d = mp.mpf(ds)
        lam = 1 - d
        a_star = solve_alpha_star(lam, k_max=100)
        prod = (a_star - 2) * (mp.mpf(2) ** a_star) * d
        assert abs(prod - 1) < mp.mpf(tol_prod), f"Near-1 prod mismatch at d={ds}: {prod}"
        w_pred = 2 + mp.lambertw(mp.log(2) / (4 * d)) / mp.log(2)
        assert abs(a_star - w_pred) < mp.mpf(tol_w), f"Near-1 W mismatch at d={ds}: {a_star - w_pred}"
    print("HP1_ALPHA_STAR: PASS")


def check_2_bregman_stability() -> None:
    print("=== HP2: Theorem 1 (0 < alpha <= 1) Bregman stability ===")
    for ls in ("0.5", "1.0", "2.5", "5.0"):
        lam = mp.mpf(ls)
        q = pois_pmf(lam, k_max=110)
        n_bin = max(int(mp.ceil(lam)) + 2, 6)
        p_bin = bin_pmf(n_bin, lam) + [mp.mpf(0)] * (110 - n_bin - 1)
        p_tr = trpois_pmf(lam, int(mp.ceil(lam)) + 4)
        p_tr = p_tr + [mp.mpf(0)] * (110 - len(p_tr))
        for p in (p_bin, p_tr):
            l2_sq = mp.fsum((pk - qk) ** 2 for pk, qk in zip(p, q))
            l1 = mp.fsum(abs(pk - qk) for pk, qk in zip(p, q))
            for a_str in ("0.2", "0.5", "0.8"):
                a = mp.mpf(a_str)
                F_a = mp.fsum(qk**a for qk in q)
                breg = mp.fsum(
                    (qk**a - pk**a + a * (qk ** (a - 1)) * (pk - qk))
                    for pk, qk in zip(p, q)
                    if qk > 0
                )
                gap = renyi_entropy(q, a) - renyi_entropy(p, a)
                lb1 = breg / ((1 - a) * F_a)
                lb2 = a / (2 * F_a) * l2_sq
                assert gap >= lb1 - mp.mpf("1e-52")
                assert lb1 >= lb2 - mp.mpf("1e-52")
            # alpha = 1: KL and Pinsker
            kl = mp.fsum(pk * mp.log(pk / qk) for pk, qk in zip(p, q) if pk > 0)
            gap1 = renyi_entropy(q, mp.mpf(1)) - renyi_entropy(p, mp.mpf(1))
            assert gap1 >= kl - mp.mpf("1e-52")
            assert kl >= mp.mpf("0.5") * l1 * l1 - mp.mpf("1e-52")
    print("HP2_BREGMAN_STABILITY: PASS")


def check_3_ulc_failure_and_skewness() -> None:
    print("=== HP3: Theorem 1 (alpha > 1 & alpha = inf) skewness & ULC counterexamples ===")
    for ls in ("0.3", "1.0", "2.0", "4.0"):
        lam = mp.mpf(ls)
        q = pois_pmf(lam, k_max=130)
        for a_str in ("1.01", "1.1", "1.5", "2.0", "5.0"):
            a = mp.mpf(a_str)
            qa = [qk**a for qk in q]
            F_a = mp.fsum(qa)
            eq_x = mp.fsum(k * qa[k] for k in range(len(q))) / F_a
            delta = lam - eq_x
            holder_lb = lam * (1 - 1 / a) * mp.exp(-a * lam) / F_a
            assert delta >= holder_lb - mp.mpf("1e-52")
            assert delta > 0
            # Verify Theorem 1 explicit threshold M_0 = floor(lam + lam/delta):
            # the exact first variation d/deps H_alpha(p^{(M_0, eps)})|_{eps=0} > 0!
            M0 = int(mp.floor(lam + lam / delta))
            # Check exact first-variation bracket at M = M0 (using sufficient tail terms)
            q_ext = pois_pmf(lam, k_max=max(M0 + 40, 130))
            qa_ext = [qk**a for qk in q_ext]
            F_ext = mp.fsum(qa_ext)
            tail_q = mp.fsum((k - M0) * q_ext[k] for k in range(M0 + 1, len(q_ext)))
            tail_qa = mp.fsum((k - M0) * qa_ext[k] for k in range(M0 + 1, len(q_ext))) / F_ext
            cov_q = mp.fsum((k - lam) * (k - M0) * q_ext[k] for k in range(M0 + 1, len(q_ext)))
            # d/deps sum p^alpha = alpha * F_a * (-tail_qa + tail_q - (delta/lam)*cov_q) < 0
            bracket = -tail_qa + tail_q - (delta / lam) * cov_q
            assert bracket < 0, f"First variation failed at lam={ls}, alpha={a_str}, M0={M0}"
            # For M0 <= 55, also verify explicit finite-support TrPois_{M0}(lam) beats Pois(lam)
            if M0 <= 55:
                pmf_tr = trpois_pmf(lam, max(M0, int(mp.ceil(lam)) + 1))
                assert renyi_entropy(pmf_tr, a) > renyi_entropy(q, a), (
                    f"TrPois_{M0} did not beat Pois at lam={ls}, alpha={a_str}"
                )

    # alpha = inf non-integer ULC counterexamples
    for ls in ("0.25", "0.5", "1.3", "1.5", "2.7", "4.1"):
        lam = mp.mpf(ls)
        q = pois_pmf(lam, k_max=100)
        frac = lam - mp.floor(lam)
        M0 = int(mp.floor(lam + lam / frac)) + 1
        pmf_tr = trpois_pmf(lam, M0)
        assert max(pmf_tr) < max(q) - mp.mpf("1e-40"), f"alpha=inf failed at lam={ls}"
    print("HP3_ULC_SKEWNESS_AND_COUNTEREXAMPLES: PASS")


def check_4_schur_and_strict_separation() -> None:
    print("=== HP4: Theorems 2 & 3 (Schur majorization & strict separation on (1, sqrt(2))) ===")
    # Holding regimes: lam in {1} U [sqrt(2), inf)
    for lam in (mp.mpf(1), mp.sqrt(2), mp.mpf("1.4143"), mp.mpf("1.5"), mp.mpf("2.0"), mp.mpf("3.7"), mp.mpf("10.0")):
        n0 = int(mp.ceil(lam))
        for n in range(n0, n0 + 18):
            bn = sorted(bin_pmf(n, lam) + [mp.mpf(0)], reverse=True)
            bn1 = sorted(bin_pmf(n + 1, lam), reverse=True)
            acc = mp.mpf(0)
            for a, b in zip(bn, bn1):
                acc += a - b
                assert acc >= -mp.mpf("1e-54"), f"Schur failed at lam={lam}, n={n}"

    # Strict separation on (1, sqrt(2)): Schur fails (S_2 < 0) YET H_alpha increases for ALL alpha > 1!
    for ls, n_check in (("1.05", 20), ("1.2", 20), ("1.35", 30), ("1.40", 120)):
        lam = mp.mpf(ls)
        q = pois_pmf(lam, k_max=90)
        saw_schur_fail = False
        for n in range(2, 22):
            bn = bin_pmf(n, lam)
            bn1 = bin_pmf(n + 1, lam)
            if bn1[0] > bn1[2] and (bn[1] + bn[0]) < (bn1[1] + bn1[0]):
                saw_schur_fail = True
            for a in ("1.05", "1.5", "2.0", "5.0", "20.0", "inf"):
                assert renyi_entropy(bn, a) < renyi_entropy(bn1, a) + mp.mpf("1e-50")
                assert renyi_entropy(bn1, a) < renyi_entropy(q, a) + mp.mpf("1e-50")
        bn_c = bin_pmf(n_check, lam)
        bn1_c = bin_pmf(n_check + 1, lam)
        if bn1_c[0] > bn1_c[2] and (bn_c[1] + bn_c[0]) < (bn1_c[1] + bn1_c[0]):
            saw_schur_fail = True
        assert saw_schur_fail, f"Expected Schur failure at lam={ls} by n={n_check}"
    print("HP4_SCHUR_AND_SEPARATION: PASS")


def check_5_lambert_omega() -> None:
    print("=== HP5: 50-digit Lambert-Omega Bernoulli min-entropy threshold ===")
    omega = mp.lambertw(1)
    assert abs(omega * mp.exp(omega) - 1) < mp.mpf("1e-55")
    print(f"  Omega = {mp.nstr(omega, 52)}")
    eps = mp.mpf("1e-20")
    # Below Omega: Bern beats Pois in H_inf (i.e. max(1-lam, lam) < exp(-lam))
    lam_lo = omega - eps
    assert max(1 - lam_lo, lam_lo) < mp.exp(-lam_lo)
    # Above Omega: Pois beats Bern in H_inf
    lam_hi = omega + eps
    assert max(1 - lam_hi, lam_hi) > mp.exp(-lam_hi)
    print("HP5_LAMBERT_OMEGA: PASS")


def main() -> int:
    check_1_alpha_star_table_and_asymptotics()
    check_2_bregman_stability()
    check_3_ulc_failure_and_skewness()
    check_4_schur_and_strict_separation()
    check_5_lambert_omega()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
