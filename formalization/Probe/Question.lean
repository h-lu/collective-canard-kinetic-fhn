module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Contracting

/-! A toolchain test about product marginals and contractions, independent of the paper. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A product of real Gaussian laws has the stated marginals, and a real contraction
has a fixed point. This is only the environment probe. -/
theorem KineticProbe.smoke (m n : ℝ) (s t q : ℝ≥0) (g : ℝ → ℝ) (hg : ContractingWith q g) :
    ((gaussianReal m s).prod (gaussianReal n t)).fst = gaussianReal m s ∧
    ((gaussianReal m s).prod (gaussianReal n t)).snd = gaussianReal n t ∧
    ∃ x : ℝ, g x = x := by
  sorry
