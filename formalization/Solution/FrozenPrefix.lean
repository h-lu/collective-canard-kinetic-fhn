module
public import Solution.FrozenAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Variable upper endpoints and differentiation of the flux quotient. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

def prim (F : TestFn) (y : Point) := ∫ t in (0:ℝ)..y.2, F (y.1,t)
def lowerMass (K : ℝ) (F : TestFn) (y : Point) := raw K (Iic y.2) F y.1
def kernel (K : ℝ) (F : TestFn) (y : Point) := lowerMass K F y / ρ K y

theorem prim_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (prim F) := by
  let f (y : Point) (t : ℝ) := F (y.1,t*y.2)
  have hs : ContDiff ℝ ∞ (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have he : prim F = fun y : Point => y.2 * ∫ t in Ioc (0:ℝ) 1, f y t := by
    ext y
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa only [prim,f,zero_mul,one_mul] using (intervalIntegral.mul_integral_comp_mul_right
      (f := fun t => F (y.1,t)) (a := 0) (b := 1) y.2).symm
  rw [he]
  exact contDiff_snd.mul (ContDiff.parametric_integral (f := f) isCompact_Icc
    Ioc_subset_Icc_self measure_Ioc_lt_top.ne hs)

theorem prim_deriv (h : ContDiff ℝ ∞ F) (p : Base) (u : ℝ) :
    HasDerivAt (fun t => prim F (p,t)) (F (p,u)) u := by
  have hc : Continuous (fun t => F (p,t)) := h.continuous.comp
    (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem lowerMass_eq (hK : 128 ≤ K) (h : Regular F) :
    lowerMass K F = fun y => prim (fun x => F x * ρ K x) y + raw K (Iic 0) F y.1 := by
  ext y
  have hi := integrable hK h y.1
  change (∫ t in Iic y.2, weight K F y.1 t) =
    (∫ t in (0:ℝ)..y.2, weight K F y.1 t) + ∫ t in Iic 0, weight K F y.1 t
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel]

theorem lowerMass_smooth (hK : 128 ≤ K) (h : Regular F) : ContDiff ℝ ∞ (lowerMass K F) := by
  rw [lowerMass_eq hK h]
  exact (prim_smooth (h.smooth.mul (ρ_smooth hK))).add ((raw_smooth hK h _).comp contDiff_fst)

theorem kernel_smooth (hK : 128 ≤ K) (h : Regular F) : ContDiff ℝ ∞ (kernel K F) :=
  (lowerMass_smooth hK h).div (ρ_smooth hK) fun _ => (ρ_pos _ _).ne'

theorem kernel_volt (hK : 128 ≤ K) (h : Regular F) (p : Base) (u : ℝ) :
    HasDerivAt (fun t => kernel K F (p,t)) (F (p,u)-A K (p,u)*kernel K F (p,u)) u := by
  have hd : HasDerivAt (fun t => lowerMass K F (p,t)) (weight K F p u) u := by
    rw [lowerMass_eq hK h]
    exact (prim_deriv (h.smooth.mul (ρ_smooth hK)) p u).add_const (raw K (Iic 0) F p)
  convert! hd.div (ρ_deriv K p u) (ρ_pos K (p,u)).ne' using 1
  have hρ := ρ_pos K (p,u)
  unfold kernel weight
  field_simp

theorem kernel_param (hK : 128 ≤ K) (h : Regular F) {p : ℝ → Base} {v : Base}
    (hp : ∀ r, HasDerivAt p v r) (x u : ℝ) :
    HasDerivAt (fun t => kernel K F (p t,u))
      (kernel K (adjust K v F) (p x,u) - kernel K F (p x,u)*paramDir v (potential K) (p x,u)) x := by
  have hd := raw_deriv hK h (Iic u) hp x
  have hρ := ρ_pos K (p x,u)
  have hc : HasDerivAt (fun t => ρ K (p t,u))
      (ρ K (p x,u)*paramDir v (potential K) (p x,u)) x :=
    (param_deriv (regular_potential hK) (hp x) u).exp
  convert! hd.div hc hρ.ne' using 1
  unfold kernel lowerMass
  dsimp only
  field_simp

end KineticCanards.Poisson
