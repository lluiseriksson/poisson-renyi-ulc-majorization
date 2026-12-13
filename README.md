# Complete Phase Diagrams for Poisson Rényi-Entropy Maximality and Schur Majorization over Ultra-Log-Concave and Binomial Laws

[![CI Verification](https://github.com/lluiseriksson/poisson-renyi-ulc-majorization/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/poisson-renyi-ulc-majorization/actions/workflows/ci.yml)

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and full multi-layer machine-checked verification suite for our exact global resolution of the Rényi-entropy and Schur-majorization phase diagrams of the classical Harremoës (2001), Johnson (2007), and Yu (2008) Poisson maximum-entropy problem across all $(\lambda, \alpha) \in (0, \infty) \times (0, \infty]$.

## Main Results

1. **Theorem 1 (Complete $\mathrm{ULC}(\lambda)$ Rényi-Entropy Phase Diagram):**
   - For all $\alpha \in (0, 1]$ and all $\lambda > 0$, $\mathrm{Pois}(\lambda)$ uniquely maximizes $H_\alpha$ over $\mathrm{ULC}(\lambda)$ with quantitative Bregman stability $H_\alpha(\mathrm{Pois}(\lambda)) - H_\alpha(p) \ge \frac{B_\alpha(p\|q)}{(1-\alpha)F_\alpha(\lambda)} \ge \frac{\alpha}{2F_\alpha(\lambda)}\|p - q\|_2^2$ (and KL/Pinsker at $\alpha = 1$).
   - For all $\alpha \in (1, \infty)$ and all $\lambda > 0$, $\mathrm{Pois}(\lambda)$ fails even to be a local maximizer of $H_\alpha$ over $\mathrm{ULC}(\lambda)$, certified via a two-line Hölder Poisson-skewness gap $\delta(\lambda, \alpha) \ge \lambda(1 - 1/\alpha)e^{-\alpha\lambda}/F_\alpha(\lambda) > 0$ and an explicit single-bend perturbation threshold $M_0(\lambda, \alpha) = \lfloor \lambda + \lambda/\delta(\lambda, \alpha) \rfloor$.
   - For $\alpha = \infty$, $\mathrm{Pois}(\lambda)$ maximizes $H_\infty$ over $\mathrm{ULC}(\lambda)$ if and only if $\lambda \in \mathbb{Z}_{\ge 1}$ (uniting Jakimiuk, Murawski, Nayar, and Słobodianiuk (2024) for integer $\lambda$ with a universal construction for all non-integer $\lambda > 0$).

2. **Theorem 2 (Exact Binomial-to-Poisson Schur Majorization Threshold $\lambda_{\mathrm{maj}} = \sqrt{2}$):**
   For fixed $\lambda > 0$, $B_n(\lambda) \succ_{\mathrm{Schur}} B_{n+1}(\lambda)$ for all integers $n \ge \lceil \lambda \rceil$ (equivalently $B_n(\lambda) \succ_{\mathrm{Schur}} \mathrm{Pois}(\lambda)$ for all large $n$) if and only if $\lambda \in \{1\} \cup [\sqrt{2}, \infty)$.

3. **Theorem 3 (Binomial Rényi-Entropy Phase Diagram and Strict Separation on $(1, \sqrt{2})$):**
   - For all $\lambda \ge 1$ and all $\alpha \in (0, \infty]$, $n \mapsto H_\alpha(B_n(\lambda))$ is monotonically non-decreasing to $H_\alpha(\mathrm{Pois}(\lambda))$, proving **strict separation** between Schur majorization and Rényi-entropy monotonicity across the entire strip $\lambda \in (1, \sqrt{2})$.
   - For every $\lambda \in (0, 1)$, there exists a unique critical exponent $\alpha_*(\lambda) \in (1, \infty)$ with exact endpoint asymptotics $\alpha_*(\lambda) - 1 \sim \ln 2 / (\ln(1/\lambda))^2$ ($\lambda \to 0^+$) and $(\alpha_*(1-\delta) - 2) 2^{\alpha_*(1-\delta)} \delta = 1 + O(\delta \ln^2(1/\delta))$ ($\delta \to 0^+$), above which $H_\alpha(B_n(\lambda)) > H_\alpha(\mathrm{Pois}(\lambda))$ for all sufficiently large $n$. At $\alpha = \infty$, $H_\infty(\mathrm{Bern}(\lambda)) > H_\infty(\mathrm{Pois}(\lambda))$ holds if and only if $\lambda \in (0, \Omega)$, where $\Omega = W(1) \approx 0.56714329$ is the Lambert-Omega constant.

## Verification Layers

| Layer | Path | Description |
| :--- | :--- | :--- |
| **(a) Zero-float exact verifier** | `verify/verify_zero_float.py` | Self-auditing AST `(0, 0, 0)` exact `int`/`Fraction`/`SymPy` certification of all 7 rational/polynomial certificates (C1 to C7). |
| **(b) High-precision check** | `verify/hp_check.py` | 60-digit `mpmath` verification of $\alpha_*(\lambda)$, endpoint asymptotics, Bregman stability, skewness gap, Schur majorization, and $\Omega = W(1)$. |
| **(c) Adversarial test suite** | `tests/test_poisson_renyi.py` | `pytest -W error` suite including adversarial negative controls. |
| **(d) Lean 4.36.0 (`Init`-only)** | `lean/` | Pure-`Init` (`-DwarningAsError=true`, `0 sorry`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$) formalization of the discrete Karlin-Yu convex-order theorem, discrete heat telescoping, Padé identities, Abel separation polynomials, and exact rational counterexamples. |
| **(e) Manuscript** | `paper/main.tex`, `paper/main.pdf` | Clean LaTeX compilation with zero warnings and TikZ phase diagrams. |

## Reproducing Locally

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License. See [LICENSE](LICENSE).
