module
public import Solution.FourierPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The recovery transport is eliminated by moving along an affine line
in Fourier variables, with a logarithmic parametrization of time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

def bend (b : ℝ) (k : Plane) := point (-(k 1)) (k 1*b)

def clock (b ε t s : ℝ) := t + log (1 + b*s)/(ε*b)

def rate (b ε s : ℝ) := 1/(ε*(1 + b*s))

@[simp] theorem line_zero (k l : Plane) : line k l 0 = k := by simp [line]
@[simp] theorem clock_zero (b ε t : ℝ) : clock b ε t 0 = t := by simp [clock]

theorem line_x (b : ℝ) (k : Plane) (s : ℝ) :
    line k (bend b k) s 0 = k 0 - k 1*s := by
  simp [line,bend]
  ring

theorem line_y (b : ℝ) (k : Plane) (s : ℝ) :
    line k (bend b k) s 1 = k 1*(1 + b*s) := by
  simp [line,bend]
  ring

theorem clock_deriv (hb : 0 < b) (he : 0 < ε) (t : ℝ) {s : ℝ} (hs : 0 < 1+b*s) :
    HasDerivAt (clock b ε t) (rate b ε s) s := by
  have h := (((hasDerivAt_id' s).const_mul b).const_add 1).log hs.ne'
  convert (h.div_const (ε*b)).const_add t using 1
  · rfl
  unfold rate
  field_simp

theorem shift_cancel (H : MomentFlow K b a ε D μ) (h : Mode V) (he : 0 < ε)
    (k : Plane) (t : ℝ) {s : ℝ} (hs : 0 < 1+b*s) :
    let r := line k (bend b k) s
    (rate b ε s : ℂ)*r 1*coeff μ (fun p => recoveryDrift b a ε p * V p) t r +
      coeff μ (fun p => V p*dot (bend b k) p) t r = ↑(a*k 1)*coeff μ V t r := by
  dsimp only
  rw [← Complex.ofReal_mul,← coeff_smul,
    ← coeff_add H ((Mode.const _).mul ((Mode.recovery _ _ _).mul h)) (h.mul (dot_mode _)),
    ← coeff_smul]
  congr 1
  ext p
  rw [line_y]
  simp only [rate,recoveryDrift,dot,bend,point_zero,point_one]
  field_simp
  ring

def zeroPart (K b a ε D : ℝ) (μ : ℝ → Law) (V : Plane → ℝ) (t : ℝ) (r : Plane) :=
  coeff μ (spatial K b a ε D 0 V) t r + ↑(K*x (μ t))*coeff μ (dV V) t r

def firstPart (K D : ℝ) (μ : ℝ → Law) (V : Plane → ℝ) (t : ℝ) (r : Plane) :=
  coeff μ (fun p => voltageDrift K 0 p * V p) t r +
    ↑(K*x (μ t))*coeff μ V t r + 2*↑D*coeff μ (dV V) t r

def traveling (b ε : ℝ) (μ : ℝ → Law) (V : Plane → ℝ) (t : ℝ) (k : Plane) (s : ℝ) :=
  coeff μ V (clock b ε t s) (line k (bend b k) s)

theorem traveling_deriv (H : MomentFlow K b a ε D μ) (h : Mode V)
    (hb : 0 < b) (he : 0 < ε) (t : ℝ) (k : Plane) {s : ℝ} (hs : 0 < 1+b*s) :
    let r := line k (bend b k) s
    let u := clock b ε t s
    let Z := traveling b ε μ V t k s
    HasDerivAt (traveling b ε μ V t k)
      (-(rate b ε s * D * (r 0)^2) • Z + (a*k 1) • (I*Z) +
        (rate b ε s) • zeroPart K b a ε D μ V u r +
        (rate b ε s*r 0) • (I*firstPart K D μ V u r)) s := by
  dsimp only
  convert along H h k (bend b k) (clock_deriv hb he t hs) using 1
  · rfl
  have hh := shift_cancel H h he k (clock b ε t s) hs
  dsimp only at hh
  simp only [Complex.real_smul,traveling,zeroPart,firstPart,timeOp]
  push_cast at hh ⊢
  linear_combination -I * hh

end KineticCanards.Transform
