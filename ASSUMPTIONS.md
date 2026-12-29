# ASSUMPTIONS.md: Frankl's Union-Closed Sets Conjecture (Constant Lower Bound)

Verified date: 2026-12-29.
Author: `@staccoverflow`.

## Problem Statement

Let `F` be a finite union-closed family of sets containing a nonempty set. Define
`freq(F) = max_{i in U F} |{A in F : i in A}| / |F|`, and `c_UC = inf_F freq(F)`.
Frankl's Union-Closed Sets Conjecture (1979) asserts `c_UC = 1/2`.

All entropies below use the natural logarithm `log`, with `H(x) = -x log x - (1-x) log(1-x)`.

## Verified World-Best Constants Timeline (through Dec 2026)

1. `c_UC >= 0.01` - Gilmer (2022), arXiv:2211.09055. First constant lower bound.
2. `c_UC >= (3 - sqrt(5))/2 = 0.38196601125010515179...` - Sharp one-coordinate i.i.d. bound, independently Chase-Lovett (arXiv:2211.11689), Alweiss-Huang-Sellke (arXiv:2211.11731), Sawin (arXiv:2211.11504).
3. `c_UC >= 0.3823455...` - Sawin max-entropy coupling, quantified by Yu (arXiv:2212.00658) and Cambie (arXiv:2212.12500).
4. `c_L = 1 - x* H(x*) / H(x*^2) = 0.382709087918735...` where `x* in (0,1)` is the unique root of `x^4 - 2x^3 + 3x^2 - 1 = 0` - Conjectured threshold of Jingbo Liu (2023, arXiv:2306.08824), rigorously proved as Theorem 1.1 of Costa-Sadhu (arXiv:2610.02295).
5. `c_UC >= 0.38288525` - Yunjiang Jiang (Sep 2026, arXiv:2609.08291), *Entropy bounds and global couplings for union-closed families*.
6. Prior world-best rigorous bound: `c_UC >= 0.3828852549667978` (`1 - m0`, `m0 = 3085573725166011 / 5000000000000000`) - Simone Costa and Ankan Sadhu (Oct 2026, arXiv:2610.02295, Theorem 1.2), *Beyond Liu's 0.382709 threshold for the union-closed sets conjecture*.

## Key Ceilings Inside Costa-Sadhu (arXiv:2610.02295)

- **Theorem 7.1 ceiling (`b_c = 0.3828852599667...`)**:
  Any proof of the form
  `w0 * int int H(xy) dP(x) dP(y) + sum_{j>=1} w_j (int psi_j dP)^2 >= (m(P)/m) * int H dP`
  with continuous `psi_j` satisfying `psi_j(x)^2 <= log 2` and `psi_j(1) = 0` must have `m >= m_hat = 1/2 + max_x (x H(x) - H(x^2)/2) / log 2`, so `1 - m <= 0.3828852599667...`.
- **Proposition 7.2 broad ceiling (`1 - x_c = 0.40036117239...`)**:
  Where `H(x_c) - H(x_c^2)/2 = (1/2) log 2`.
