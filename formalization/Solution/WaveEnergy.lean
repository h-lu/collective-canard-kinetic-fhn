module
public import Solution.KineticLine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A rotation and a forcing affine in the first frequency. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

theorem perpendicular (Z : ℂ) : inner ℝ Z (I * Z) = 0 := by
  change ((I*Z) * (starRingEnd ℂ) Z).re = 0
  simp
  ring

theorem mixed_bound {d r C ξ y : ℝ} (hd : 0 < d)
    (hy : |y| ≤ r*C) : 2*ξ*y ≤ d*ξ^2*r^2 + C^2/d := by
  calc
    _ ≤ 2*|ξ| *(r*C) := by
      have h₁ := le_abs_self (ξ*y)
      rw [abs_mul] at h₁
      have h₂ := mul_le_mul_of_nonneg_left hy (abs_nonneg ξ)
      linarith
    _ ≤ _ := by
      have hh := sq_nonneg (d*|ξ| *r - C)
      field_simp
      have ht := congrArg (fun x => d^2 * x * r^2) (sq_abs ξ)
      linarith

theorem rotation_energy {Z A B : ℂ} {c d C : ℝ} (ξ θ : ℝ) (hd : 0 < d)
    (hc : d ≤ c) (hZ : ‖Z‖ ≤ C) (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    2*inner ℝ Z (-(c*ξ^2) • Z + θ • (I*Z) + A + ξ • B) ≤
      2*C^2 + C^2/d - d*ξ^2*‖Z‖^2 := by
  have hm := mixed_bound (ξ := ξ) hd ((abs_real_inner_le_norm Z B).trans
    (mul_le_mul_of_nonneg_left hB (norm_nonneg Z)))
  have hp := (le_abs_self (inner ℝ Z A)).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hZ hA (norm_nonneg A) ((norm_nonneg _).trans hZ)))
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,perpendicular,mul_zero]
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ ξ^2*‖Z‖^2 by positivity)]

theorem traveling_scaled (H : MomentFlow K b a ε D μ) (h : Mode V)
    (hb : 0 < b) (he : 0 < ε) (t : ℝ) (k : Plane) {s : ℝ} (hs : 0 < 1+b*s) (w : ℝ) :
    let r := line k (bend b k) s
    let u := clock b ε t s
    let Z := w • traveling b ε μ V t k s
    let A := (rate b ε s) • (w • zeroPart K b a ε D μ V u r)
    let B := (rate b ε s) • (I*(w • firstPart K D μ V u r))
    HasDerivAt (fun v => w • traveling b ε μ V t k v)
      (-(rate b ε s * D * (r 0)^2) • Z + (a*k 1) • (I*Z) +
        A + (r 0) • B) s := by
  dsimp only
  convert (traveling_deriv H h hb he t k hs).const_smul w using 1
  simp only [Complex.real_smul]
  push_cast
  ring

end KineticCanards.Transform
