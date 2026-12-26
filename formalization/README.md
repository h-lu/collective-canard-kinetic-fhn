# Lean formalization

**4/4 main targets proved.** The Lean development proves Theorems 1.1 and 1.2, Corollary 1.3, and their joint realization by one common family. The four targets concern the nonlinear kinetic Fokker–Planck periodic joint laws, collective canard branch, instability in quadratic Wasserstein distance, and the specified convergence properties.

The archived proof source was independently checked locally with Lean checker, Con-Ron and NanoDa. The target declarations depend on the three standard axioms `propext`, `Quot.sound` and `Classical.choice`. The statement and solution files use matching declaration names and types. The public CI runs the pinned, sandboxed Palomar mechanical verification workflow on the configurations listed below.

## Target declarations

- `KineticCanards.theorem_1_1` — `Solution`
- `KineticCanards.theorem_1_2` — `Solution`
- `KineticCanards.corollary_1_3` — `Solution`
- `KineticCanards.joint` — `Solution`

## Reproduce

Install Elan and use the pinned versions in `lean-toolchain` and `lake-manifest.json`.

```sh
cd formalization
sha256sum -c PROOF-SOURCES.sha256
lake exe cache get
lake --no-cache comparator --config comparator.json
```

The [source checksums](PROOF-SOURCES.sha256) identify the exact mathematical sources and Comparator configurations. The [metadata](formalization.yaml) records the paper and formalization scope. The original Lean project is licensed under [Apache-2.0](LICENSE); third-party code retains its original notices.
