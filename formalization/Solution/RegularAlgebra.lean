module
public import Solution.LocalGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Closure under the differentiated polynomial operations used by the scalar generator. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

variable {n : ℕ}

theorem dir_smooth (hf : ContDiff ℝ ∞ F) (v : Point) : ContDiff ℝ ∞ (δ v F) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem dir_add (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (v : Point) :
    δ v (fun y => F y + G y) = fun y => δ v F y + δ v G y := by
  ext y
  unfold δ
  rw [fderiv_fun_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  rfl

theorem dir_mul (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (v : Point) :
    δ v (fun y => F y * G y) = fun y => F y * δ v G y + G y * δ v F y := by
  ext y
  unfold δ
  rw [fderiv_fun_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  simp

theorem Level.add (h : Level n F) (g : Level n G) (hf : ContDiff ℝ ∞ F)
    (hg : ContDiff ℝ ∞ G) : Level n (fun p => F p + G p) := by
  induction n generalizing F G with
  | zero => exact h.growth.add g.growth
  | succ n ih =>
    refine ⟨h.growth.add g.growth,fun v => ?_⟩
    rw [dir_add hf hg]
    exact ih (h.dir v) (g.dir v) (dir_smooth hf v) (dir_smooth hg v)

theorem Level.down (h : Level (n+1) F) : Level n F := by
  induction n generalizing F with
  | zero => exact h.growth
  | succ n ih => exact ⟨h.growth,fun v => ih (h.dir v)⟩

theorem Level.mul (h : Level n F) (g : Level n G) (hf : ContDiff ℝ ∞ F)
    (hg : ContDiff ℝ ∞ G) : Level n (fun p => F p * G p) := by
  induction n generalizing F G with
  | zero => exact h.growth.mul g.growth
  | succ n ih =>
    refine ⟨h.growth.mul g.growth,fun v => ?_⟩
    rw [dir_mul hf hg]
    have ha := dir_smooth hf v
    have hb := dir_smooth hg v
    exact (ih h.down (g.dir v) hf hb).add (ih g.down (h.dir v) hg ha) (hf.mul hb) (hg.mul ha)

theorem param_dir {f : Base → ℝ} (h : ContDiff ℝ ∞ f) (v : Point) :
    δ v (param f) = param (fun p => fderiv ℝ f p v.1) := by
  ext y
  unfold δ param
  exact congrArg (fun L : Point →L[ℝ] ℝ => L v)
    (((h.differentiable (by simp) y.1).hasFDerivAt.comp y hasFDerivAt_fst).fderiv)

theorem regular_param {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) : Regular (param f) := by
  refine ⟨hf.comp contDiff_fst,fun n => ?_⟩
  induction n generalizing f with
  | zero => exact Growth.param hf.continuous
  | succ n ih =>
    refine ⟨Growth.param hf.continuous,fun v => ?_⟩
    rw [param_dir hf]
    exact ih ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

theorem constant (c : ℝ) : Regular (fun _ => c) := regular_param contDiff_const

theorem regular_coord : Regular coord := by
  refine ⟨contDiff_snd,?_⟩
  rintro (_|n)
  · exact growth_coord
  · refine ⟨growth_coord,fun v => ?_⟩
    rw [show δ v coord = fun _ => v.2 by
      ext y
      change fderiv ℝ Prod.snd y v = _
      rw [fderiv_snd]
      rfl]
    exact (constant _).control _

namespace Regular

theorem add (h : Regular F) (g : Regular G) : Regular (fun p => F p + G p) :=
  ⟨h.smooth.add g.smooth,fun n => (h.control n).add (g.control n) h.smooth g.smooth⟩

theorem mul (h : Regular F) (g : Regular G) : Regular (fun p => F p * G p) :=
  ⟨h.smooth.mul g.smooth,fun n => (h.control n).mul (g.control n) h.smooth g.smooth⟩

theorem neg (h : Regular F) : Regular (fun p => -F p) := by
  simpa using (constant (-1)).mul h

theorem sub (h : Regular F) (g : Regular G) : Regular (fun p => F p-G p) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem div_const (h : Regular F) (c : ℝ) : Regular (fun p => F p/c) := by
  simpa only [div_eq_mul_inv] using h.mul (constant c⁻¹)

theorem pow (h : Regular F) (n : ℕ) : Regular (fun p => F p ^ n) := by
  induction n with
  | zero => simpa using constant 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Regular
end KineticCanards.Poisson
