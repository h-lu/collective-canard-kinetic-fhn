module
public import Solution.RegularAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Centered potential, drift and changes of the unnormalized law. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

def potential (K : ℝ) (y : Point) := Tilt.logDensity K (y.1,Tilt.center K y.1) y.2
def ρ (K : ℝ) (y : Point) := exp (potential K y)
def A (K : ℝ) (y : Point) := Tilt.center K y.1 - (K-1+y.1.2^2)*y.2 -
  y.1.1*y.1.2*y.2^2 - y.1.1^2/3*y.2^3
def weight (K : ℝ) (F : TestFn) (p : Base) (t : ℝ) := F (p,t)*ρ K (p,t)
def paramDir (v : Base) (F : TestFn) := δ (v,0) F
def voltage (F : TestFn) := δ (0,1) F
def adjust (K : ℝ) (v : Base) (F : TestFn) (y : Point) :=
  paramDir v F y + F y*paramDir v (potential K) y

theorem regular_potential (hK : 128 ≤ K) : Regular (potential K) := by
  have hs : Regular (fun p => p.1.1) := regular_param contDiff_fst
  have hx : Regular (fun p => p.1.2) := regular_param contDiff_snd
  have hu := regular_coord
  have hh := regular_param (Tilt.center_smooth hK)
  have he : potential K = fun y : Point => Tilt.center K y.1*y.2 -
      (K-1+y.1.2^2)*y.2^2/2 - y.1.1*y.1.2*y.2^3/3 - y.1.1^2*y.2^4/12 :=
    funext fun _ => Tilt.logDensity_eq ..
  rw [he]
  exact (((hh.mul hu).sub ((((constant (K-1)).add (hx.pow 2)).mul
    (hu.pow 2)).div_const 2)).sub (((hs.mul hx).mul (hu.pow 3)).div_const 3)).sub
    (((hs.pow 2).mul (hu.pow 4)).div_const 12)

theorem regular_A (hK : 128 ≤ K) : Regular (A K) := by
  have hs : Regular (fun p => p.1.1) := regular_param contDiff_fst
  have hx : Regular (fun p => p.1.2) := regular_param contDiff_snd
  have hu := regular_coord
  have hh := regular_param (Tilt.center_smooth hK)
  exact ((hh.sub (((constant (K-1)).add (hx.pow 2)).mul hu)).sub
    ((hs.mul hx).mul (hu.pow 2))).sub (((hs.pow 2).div_const 3).mul (hu.pow 3))

theorem regular_adjust (hK : 128 ≤ K) (h : Regular F) (v : Base) : Regular (adjust K v F) :=
  (h.dir _).add (h.mul ((regular_potential hK).dir _))

theorem ρ_pos (K : ℝ) (y : Point) : 0 < ρ K y := exp_pos _
theorem ρ_smooth (hK : 128 ≤ K) : ContDiff ℝ ∞ (ρ K) := (regular_potential hK).smooth.exp

theorem ρ_deriv (K : ℝ) (p : Base) (u : ℝ) :
    HasDerivAt (fun t => ρ K (p,t)) (A K (p,u)*ρ K (p,u)) u :=
  Tilt.density_deriv K p.1 p.2 (Tilt.center K p) u

theorem weight_cont (hK : 128 ≤ K) (h : Regular F) (p : Base) : Continuous (weight K F p) :=
  (h.smooth.continuous.mul (ρ_smooth hK).continuous).comp (continuous_const.prodMk continuous_id)

theorem param_deriv (h : Regular F) {p : ℝ → Base} {v : Base} {s : ℝ}
    (hp : HasDerivAt p v s) (u : ℝ) :
    HasDerivAt (fun r => F (p r,u)) (paramDir v F (p s,u)) s :=
  (h.smooth.differentiable (by simp) (p s,u)).hasFDerivAt.comp_hasDerivAt s
    (hp.prodMk (hasDerivAt_const s u))

theorem voltage_deriv (h : Regular F) (p : Base) (u : ℝ) :
    HasDerivAt (fun t => F (p,t)) (voltage F (p,u)) u :=
  (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u p).prodMk (hasDerivAt_id' u))

theorem weight_deriv (hK : 128 ≤ K) (h : Regular F) {p : ℝ → Base} {v : Base} {s : ℝ}
    (hp : HasDerivAt p v s) (u : ℝ) :
    HasDerivAt (fun r => weight K F (p r) u) (weight K (adjust K v F) (p s) u) s := by
  convert! (param_deriv h hp u).mul (param_deriv (regular_potential hK) hp u).exp using 1
  unfold weight adjust ρ
  ring

end KineticCanards.Poisson
