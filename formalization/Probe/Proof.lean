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
  exact ⟨Measure.fst_prod, Measure.snd_prod,
    ContractingWith.fixedPoint g hg, hg.fixedPoint_isFixedPt⟩

#print axioms KineticProbe.smoke
#check Measure.disintegrate
#check Measure.condKernel
#check Measure.map_fst_prod
#check Measure.map_snd_prod
#check Measure.withDensity
#check ProbabilityTheory.gaussianReal_zero_var
#check ProbabilityTheory.integral_id_gaussianReal
#check ProbabilityTheory.variance_id_gaussianReal
#check ProbabilityTheory.memLp_id_gaussianReal'
#check ProbabilityTheory.IsPreBrownianReal.hasLaw_sub
#check ProbabilityTheory.IsPreBrownianReal.hasIndepIncrements
#check ProbabilityTheory.IsBrownianReal.shift
#check ContractingWith.exists_fixedPoint'
#check IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
#check ODE_solution_unique
#check dist_le_of_trajectories_ODE

#print axioms Measure.disintegrate
#print axioms Measure.condKernel
#print axioms Measure.map_fst_prod
#print axioms Measure.map_snd_prod
#print axioms Measure.withDensity
#print axioms ProbabilityTheory.gaussianReal_zero_var
#print axioms ProbabilityTheory.integral_id_gaussianReal
#print axioms ProbabilityTheory.variance_id_gaussianReal
#print axioms ProbabilityTheory.memLp_id_gaussianReal'
#print axioms ProbabilityTheory.IsPreBrownianReal.hasLaw_sub
#print axioms ProbabilityTheory.IsPreBrownianReal.hasIndepIncrements
#print axioms ProbabilityTheory.IsBrownianReal.shift
#print axioms ContractingWith.exists_fixedPoint'
#print axioms IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
#print axioms ODE_solution_unique
#print axioms dist_le_of_trajectories_ODE

#check Distribution.ofFun
#check Distribution.ofFun_apply
#check ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily
#check ProbabilityTheory.eq_condKernel_of_measure_eq_compProd

#print axioms Distribution.ofFun
#print axioms Distribution.ofFun_apply
#print axioms ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily
#print axioms ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
