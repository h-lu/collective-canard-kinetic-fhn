module
public import Solution.KernelGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Induction through mixed derivatives of the flux quotient. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

def line (p v : Base) (r : ℝ) := p+r • v

theorem line_deriv (p v : Base) (r : ℝ) : HasDerivAt (line p v) v r := by
  simpa only [one_smul,line] using!
    ((hasDerivAt_id' r).smul_const v).const_add p

theorem line_zero (p v : Base) : line p v 0 = p := by simp [line]

theorem Vanishes.adjusted (hz : Vanishes K F) (hK : 128 ≤ K) (h : Regular F) (v : Base) :
    Vanishes K (adjust K v F) := by
  intro p
  have hd := raw_deriv hK h univ (line_deriv p v) 0
  rw [line_zero] at hd
  have he : (fun r => raw K univ F (line p v r)) = fun _ => 0 := funext fun _ => hz _
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem dir_eq (_h : ContDiff ℝ ∞ F) (v : Point) (y : Point) :
    δ v F y = paramDir v.1 F y + v.2*voltage F y := by
  let L := fderiv ℝ F y
  change L v = L (v.1,0) + v.2*L (0,1)
  rw [← smul_eq_mul,← map_smul,← map_add]
  simp

theorem kernel_direction (hK : 128 ≤ K) (h : Regular F) (v : Point) :
    δ v (kernel K F) = fun y =>
      (kernel K (adjust K v.1 F) y + (-1)*(kernel K F y*paramDir v.1 (potential K) y)) +
      v.2*(F y + (-1)*(A K y*kernel K F y)) := by
  have hs := kernel_smooth hK h
  ext ⟨p,u⟩
  have hv := (hs.differentiable (by simp) (p,u)).hasFDerivAt
  have hd := (hs.differentiable (by simp) (line p v.1 0,u)).hasFDerivAt
  have he' : HasDerivAt (fun r => kernel K F (line p v.1 r,u))
      (paramDir v.1 (kernel K F) (line p v.1 0,u)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (line p v.1 t,u)) (0:ℝ) hd ((line_deriv p v.1 0).prodMk (hasDerivAt_const _ u))
  have he := he'.unique (kernel_param hK h (line_deriv p v.1) 0 u)
  rw [line_zero] at he
  have hu' : HasDerivAt (fun t => kernel K F (p,t)) (voltage (kernel K F) (p,u)) u :=
    hv.comp_hasDerivAt u ((hasDerivAt_const u p).prodMk (hasDerivAt_id' u))
  have hu := hu'.unique (kernel_volt hK h p u)
  rw [dir_eq hs]
  simp only [he,hu]
  ring

theorem kernel_regular (hK : 128 ≤ K) (h : Regular F) (hz : Vanishes K F) :
    Regular (kernel K F) := by
  refine ⟨kernel_smooth hK h,fun n => ?_⟩
  induction n generalizing F with
  | zero => exact kernel_growth hK h hz
  | succ n ih =>
    refine ⟨kernel_growth hK h hz,fun v => ?_⟩
    rw [kernel_direction hK h]
    have hs := kernel_smooth hK h
    have ha := regular_adjust hK h v.1
    have hp := (regular_potential hK).dir (v.1,0)
    have hc := regular_A hK
    have hl := ih h hz
    have h₁ := hl.mul (hp.control n) hs hp.smooth
    have h₂ := (hc.control n).mul hl hc.smooth hs
    have h₃ := ((constant (-1)).control n).mul h₁ contDiff_const (hs.mul hp.smooth)
    have h₄ := ((constant (-1)).control n).mul h₂ contDiff_const (hc.smooth.mul hs)
    have h₅ := (ih ha (hz.adjusted hK h _)).add h₃ (kernel_smooth hK ha)
      (contDiff_const.mul (hs.mul hp.smooth))
    have h₆ := (h.control n).add h₄ h.smooth (contDiff_const.mul (hc.smooth.mul hs))
    exact h₅.add (((constant v.2).control n).mul h₆ contDiff_const
      (h.smooth.add (contDiff_const.mul (hc.smooth.mul hs))))
      ((kernel_smooth hK ha).add (contDiff_const.mul (hs.mul hp.smooth)))
      (contDiff_const.mul (h.smooth.add (contDiff_const.mul (hc.smooth.mul hs))))

end KineticCanards.Poisson
