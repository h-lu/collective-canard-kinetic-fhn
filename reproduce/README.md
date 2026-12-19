# Interpreting the calculations

Run commands from the [package root](../README.md). The numerical programs are in `reproduce` unless a different directory is shown. The two figures use $K=128$, $b=127/256$ and $a=a_0$, so $D_*=0$. The positive-diffusivity examples use the same $K,b$ and choose $a$ separately for each $D_*$.

## Figures 1 and 2 and the limit in (4.5)

Equation (4.5) measures the diffusivity difference between $R_{\min}$ and fixed $R$ in units of $\varepsilon^2$. The lower radius tends to zero with $\varepsilon$.

* `limits.py` solves (3.6) with equal endpoint values. It subtracts the local target at the fold and rescales by $bK^3/2$. DOP853 propagates the integrating factor exponent, a particular solution and the slow clock. The relative and absolute tolerances are $5\cdot10^{-13}$ and $2\cdot10^{-15}$.
* `figures.py` writes `loop.pdf` and `variance.pdf` under `manuscript/figures`. In Figure 1 the fast return joins endpoints at equal recovery mean and takes zero limiting slow time.
* `data/rise.csv` contains 569 ordered samples of the rise at $R=3/2$. Its columns are the fold offset $z$, the means $x,y$, elapsed slow time, the rescaled target $\widehat Q$ and the rescaled solution $\widehat T$. The point $z=0$ occurs once. The end-to-end voltage change is $3(1+\sqrt5)/4$.
* `data/width.csv` contains 151 rows with $R,L_0(R),\tau_0(R),q_0(R),\mathcal C(R)$ and total limiting slow time. The first row gives the continuous extensions at $R=0$. It does not represent a cycle. The last row gives $\mathcal C(3/2)\approx 0.01675854556612$.
* `enclose.py` uses rational Taylor coefficients and outward rounding at orders 52 and 60. See [the interval calculation](CERTIFICATE.md). The script `check.py` also tests the endpoint bounds in Appendix A with rational arithmetic, reruns eight radii with looser tolerances and compares the unscaled fold variance with direct nested quadrature.
* `checks/high_precision.py` recomputes the table entries with 65 working decimal digits. It also compares the frozen curves of §9.5. In that section the Gaussian comparison is formal. The script `closure.py` checks selected coefficients using Gaussian moments and the fold condition. Its final diagnostic replaces only $a_{\rm f}$ on the left of the reference equation preceding (9.14) and leaves the right side fixed. It measures the sensitivity of that scalar root. It does not compare two periodic solutions.

## Positive limiting diffusivity in (4.4)

Here both radii are fixed at $1/4$ and $3/2$. Each row uses $a=a_{\rm f}(D_*)$. The quantity evaluated is the coefficient of $\varepsilon$ in the diffusivity difference,

$$
\frac{D_*\chi_{D_*}}{a_{\rm f}'(D_*)}
\big[\tau_{D_*}(1/4)-\tau_{D_*}(3/2)\big].
$$

| $D_*$ | Numerical coefficient |
| --- | ---: |
| $10^{-5}$ | $1.91518\cdot10^{-11}$ |
| $10^{-3}$ | $1.91709\cdot10^{-9}$ |
| $10^{-2}$ | $1.93465\cdot10^{-8}$ |

* `stationary.py` uses two Gauss–Legendre calculations with 64 and 88 nodes in scaled voltage, cutoffs 10 and 12, and 24 and 36 nodes per side of the fold for the return. Derivatives come from differentiating normalized densities. A centered difference checks the slope of the fold parameter.
* `independent.py` solves the centering and fold equations jointly using 100 Gauss–Legendre nodes on $[-1,1]$ in the normalized fluctuation variable at 40 decimal digits. It differences the fold quantities. For the return it uses Simpson integration on 4,097 points, a tail integral on each side and a double-precision affine initial value problem. The two codes compare results at the end.
* `checks/positive.py` uses Gauss–Hermite nodes, a polynomial approximation to the weak Poisson equation and Chebyshev collocation for the return. It varies node counts, degrees and the differentiation step at 52 working decimal digits.

These three examples test consistency of the limiting calculations. Theorem 4.1 gives no numerical upper bound on $D_*$ or $\varepsilon$. None of the programs simulates the nonlinear PDE.
