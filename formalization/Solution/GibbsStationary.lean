module
public import Solution.Stationary
public import Solution.GibbsFibre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Stationarity on the entire time axis for the original nonlinear fast
equation, at every self-consistent mean of an arbitrary recovery fibre.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards
namespace Gibbs

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
include hK hd

theorem scalar_stationary (m w : ℝ) {g : ℝ → ℝ} (hg : Test g) :
    (∫ v, force K m w v * deriv g v + D * deriv (deriv g) v ∂(voltage K D m w)) = 0 := by
  rw [voltage_integral hK hd]
  let F := fun v => D * deriv g v * weight K D m w v
  let L := fun v => force K m w v * deriv g v + D * deriv (deriv g) v
  have hL : Test L :=
    (hg.deriv_test.mul (ψ := force K m w) (by unfold force; fun_prop)).add
      (hg.deriv_test.deriv_test.mul contDiff_const)
  have hF : Test (fun v => D * deriv g v) := hg.deriv_test.mul contDiff_const
  have hderiv (v : ℝ) : HasDerivAt F (L v * weight K D m w v) v := by
    have h := (hg.deriv_test.smooth.differentiable (by simp) v).hasDerivAt
    convert! (h.const_mul D).mul (weight_deriv K D m w v) using 1
    unfold L
    field_simp
    ring
  have hw := weight_cont K D m w
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (integrable_test_mul hL.cont hL.compact hw) (integrable_test_mul hF.cont hF.compact hw)
  exact (congrArg (fun c => c / Z K D m w) hzero).trans (zero_div _)

theorem spatial_integral (b a m w : ℝ) {V : Plane → ℝ} (h : Test V) :
    (∫ v, spatial K b a 0 D m V (point v w) ∂(voltage K D m w)) = 0 := by
  have he := scalar_stationary hK hd m w (h.fixed_w w)
  simpa only [force_eq,dV_slice h.smooth,dVV_slice h.smooth,spatial,point_zero,point_one,
    zero_mul,add_zero] using he

theorem joint_stationary (b a m : ℝ) {ζ : Measure ℝ} [IsProbabilityMeasure ζ]
    (hζ : MemLp id 2 ζ) (hm : fixedMean K D m ζ) :
    FP K b a 0 D univ (fun _ => joint hK hd m hζ) := by
  apply stationary_of_generator
  intro V hv
  have hs := hv.spatial_test K b a 0 D m
  rw [joint_fixed hK hd m hζ hm, joint_integral hK hd m hζ hs.cont.measurable (hs.integrable _)]
  simp only [spatial_integral hK hd _ _ _ _ hv,integral_zero]

theorem stationary_fibre (b a m : ℝ) {ζ : Measure ℝ} [IsProbabilityMeasure ζ]
    (hζ : MemLp id 2 ζ) :
    fixedMean K D m ζ ↔
      ∃ q : Law, recovery q = ζ ∧ x q = m ∧
        FP K b a 0 D univ (fun _ => q) ∧ conditionalGibbs K D q := by
  constructor
  · intro hm
    exact ⟨joint hK hd m hζ,joint_recovery hK hd _ _,joint_fixed hK hd m hζ hm,
      joint_stationary hK hd b a m hζ hm,joint_conditional hK hd m hζ hm⟩
  · rintro ⟨q,rfl,rfl,_,h⟩
    exact fixed_of_conditional hK hd h

theorem stationary_graph (b a m : ℝ) :
    ∃ q : Law, recovery q = Measure.dirac (Tilt.graph K D m) ∧ x q = m ∧
      FP K b a 0 D univ (fun _ => q) ∧ conditionalGibbs K D q := by
  let w := Tilt.graph K D m
  have hw : MemLp id 2 (Measure.dirac w) := memLp_dirac (by finiteness)
  exact (stationary_fibre hK hd b a m hw).mp ((fixed_dirac hK hd m).mpr rfl)

end Gibbs

theorem conditionalGibbs.stationary {K D : ℝ} {q : Law} (h : conditionalGibbs K D q)
    (hK : 128 ≤ K) (hd : 0 < D) (b a : ℝ) : FP K b a 0 D univ (fun _ => q) := by
  let : IsProbabilityMeasure _ := recovery_probability q
  have he := Gibbs.identify hK hd (recovery_memLp q) rfl h
  exact he.symm ▸ Gibbs.joint_stationary hK hd b a (x q) (recovery_memLp q)
    (Gibbs.fixed_of_conditional hK hd h)

end KineticCanards
