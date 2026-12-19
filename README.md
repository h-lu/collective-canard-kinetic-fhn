# Collective canards in a kinetic FitzHugh–Nagumo population

[Read the paper (PDF)](collective-canards.pdf) · [Download the reproducibility package](collective-canards-source.zip)

Can changing only the voltage noise generate a sharp change in collective
oscillations, even when isolated deterministic cells return to rest?

The paper constructs a continuous branch of periodic joint densities for
the nonlinear kinetic FitzHugh–Nagumo equation. The mean voltage develops
a large excursion over a narrow diffusivity window. Along part of the
excursion, the joint law stays near fast equilibria that are unstable at
fixed recovery marginal. The paper relates the size of the window to the
recovery variance retained over a cycle and shows that the periodic
branch is orbitally unstable. This does not show that a slow sweep of
the noise selects an attracting oscillation.

## Build and verify

- `make paper` rebuilds the manuscript from LaTeX and the supplied vector figures (TeX Live and `latexmk`).
- `make check` reruns the interval and numerical checks (Python, NumPy and SciPy).
- `make reproduce` regenerates the tables and figures and rebuilds the manuscript (also requires Matplotlib).
- [Reproducibility notes](reproduce/README.md) explain what each check covers.

The manuscript contains a declaration of how OpenAI GPT-6.3 Astra was used.
