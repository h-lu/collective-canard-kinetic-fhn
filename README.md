# Collective canards in a kinetic FitzHugh–Nagumo population

[![Lean verification](https://github.com/h-lu/collective-canard-kinetic-fhn/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/collective-canard-kinetic-fhn/actions/runs/52027046430)

**Formalization scope:** Theorems 1.1 and 1.2, Corollary 1.3, and their joint result: 4/4 official pass. [Official run](https://github.com/h-lu/collective-canard-kinetic-fhn/actions/runs/52027046430).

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


## Lean formalization



**4/4 main targets proved.** Four main targets for collective canards in the nonlinear kinetic FitzHugh–Nagumo equation. The exact proof declarations have been checked locally using Lean checker, Con-Ron and NanoDa, with only the three standard Lean axioms.

- [Lean source and reproduction guide](formalization/README.md)
- [Exact proof-source manifest](formalization/PROOF-SOURCES.sha256)
- [Formalization metadata](formalization/formalization.yaml)
- [Continuous integration](https://github.com/h-lu/collective-canard-kinetic-fhn/actions/workflows/lean.yml)

Original Lean source is released under Apache-2.0; the original paper and other assets retain their existing terms.
