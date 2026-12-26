module
public import Solution.FourierMode
import Mathlib.Tactic.Ring

/-! The two transport coordinates of the plane wave and the voltage diffusion. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

theorem wave_cos (k : Plane) :
    dV (dV (fun p => cos (dot k p))) = (fun p => -cos (dot k p)*(k 0)^2) := by
  have hs := (dot_mode k).sin
  have hn (p : Plane) : -sin (dot k p) = -1*sin (dot k p) := by simp
  unfold dV
  rw [(dot_mode k).diff_cos,dot_diff]
  simp only [hn]
  rw [partial_mul ((Mode.const (-1)).mul hs).smooth (Mode.const _).smooth,
    partial_mul (Mode.const (-1)).smooth hs.smooth,
    (dot_mode k).diff_sin,dot_diff,Mode.diff_const,Mode.diff_const]
  ext p
  simp [dot]
  ring

theorem wave_sin (k : Plane) :
    dV (dV (fun p => sin (dot k p))) = (fun p => -sin (dot k p)*(k 0)^2) := by
  unfold dV
  rw [(dot_mode k).diff_sin,dot_diff,
    partial_mul (dot_mode k).cos.smooth (Mode.const _).smooth,
    (dot_mode k).diff_cos,dot_diff,Mode.diff_const]
  ext p
  simp [dot]
  ring

def shiftTerm (K b a ε D m : ℝ) (V : Plane → ℝ) (k p : Plane) : ℝ :=
  k 0 * (voltageDrift K m p * V p + 2*D*dV V p) + k 1 * (recoveryDrift b a ε p * V p)

def diffTerm (K b a ε D m : ℝ) (V : Plane → ℝ) (k p : Plane) : ℝ :=
  spatial K b a ε D m V p - D * (k 0)^2 * V p

theorem op_cos (h : Mode V) (K b a ε D m : ℝ) (k p : Plane) :
    spatial K b a ε D m (fun q => V q * cos (dot k q)) p =
      diffTerm K b a ε D m V k p * cos (dot k p) -
        shiftTerm K b a ε D m V k p * sin (dot k p) := by
  rw [spatial_product _ _ _ _ _ _ h.smooth (dot_mode k).cos.smooth]
  unfold spatial diffTerm shiftTerm voltageDrift recoveryDrift
  rw [wave_cos]
  unfold dV dW
  rw [(dot_mode k).diff_cos,(dot_mode k).diff_cos,dot_diff,dot_diff]
  simp only [dot,point_zero,point_one,spatial,dV,dW]
  ring

theorem op_sin (h : Mode V) (K b a ε D m : ℝ) (k p : Plane) :
    spatial K b a ε D m (fun q => V q * sin (dot k q)) p =
      diffTerm K b a ε D m V k p * sin (dot k p) +
        shiftTerm K b a ε D m V k p * cos (dot k p) := by
  rw [spatial_product _ _ _ _ _ _ h.smooth (dot_mode k).sin.smooth]
  unfold spatial diffTerm shiftTerm voltageDrift recoveryDrift
  rw [wave_sin]
  unfold dV dW
  rw [(dot_mode k).diff_sin,(dot_mode k).diff_sin,dot_diff,dot_diff]
  simp only [dot,point_zero,point_one,spatial,dV,dW]
  ring

theorem op_pair (h : Mode V) (K b a ε D m : ℝ) (k p : Plane) :
    (spatial K b a ε D m (fun q => V q * cos (dot k q)) p : ℂ) +
      (spatial K b a ε D m (fun q => V q * sin (dot k q)) p : ℂ) * I =
    (diffTerm K b a ε D m V k p : ℂ)*osc k p +
      I*((shiftTerm K b a ε D m V k p : ℂ)*osc k p) := by
  rw [op_cos h, op_sin h, osc_split]
  push_cast
  linear_combination -(shiftTerm K b a ε D m V k p : ℂ)*Complex.sin (dot k p) * Complex.I_sq

end KineticCanards.Transform
