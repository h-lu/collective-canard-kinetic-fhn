module
public import Solution.AllMoments
import Mathlib.Tactic.Ring

/-! An algebra of spatial observables, stable under the generator,
containing all polynomials and real and imaginary plane waves. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards
open KineticCanards.Dual Moments

inductive Mode : (Plane → ℝ) → Prop
  | const (c : ℝ) : Mode fun _ => c
  | coord (i : Fin 2) : Mode fun p => p i
  | add {V W} : Mode V → Mode W → Mode fun p => V p + W p
  | mul {V W} : Mode V → Mode W → Mode fun p => V p * W p
  | cos {V} : Mode V → Mode fun p => cos (V p)
  | sin {V} : Mode V → Mode fun p => sin (V p)

namespace Mode
variable {V W : Plane → ℝ}

theorem smooth (h : Mode V) : ContDiff ℝ ∞ V := by induction h <;> fun_prop

theorem growth (h : Mode V) {ι : Type*} : Growth (fun _ : ι => V) := by
  induction h with
  | const c => exact Growth.const c
  | coord i => exact Growth.coord i
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | cos => exact Growth.bounded (C := 1) fun _ _ => abs_cos_le_one _
  | sin => exact Growth.bounded (C := 1) fun _ _ => abs_sin_le_one _

theorem neg (h : Mode V) : Mode (fun p => -V p) := by
  simpa only [neg_one_mul] using (const (-1)).mul h

theorem sub (h : Mode V) (g : Mode W) : Mode (fun p => V p - W p) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem pow (h : Mode V) (n : ℕ) : Mode (fun p => V p^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem diff_sin (h : Mode V) (e : Plane) :
    partialAt e (fun p => Real.sin (V p)) = fun p => Real.cos (V p) * partialAt e V p := by
  ext p
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l e)
    (h.smooth.differentiable (by simp) p).hasFDerivAt.sin.fderiv

theorem diff_cos (h : Mode V) (e : Plane) :
    partialAt e (fun p => Real.cos (V p)) = fun p => -Real.sin (V p) * partialAt e V p := by
  ext p
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l e)
    (h.smooth.differentiable (by simp) p).hasFDerivAt.cos.fderiv

theorem diff_coord (i : Fin 2) (e : Plane) :
    partialAt e (fun p => p i) = fun _ => e i := by
  ext p
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l e)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := p)).fderiv

theorem diff_const (c : ℝ) (e : Plane) : partialAt e (fun _ => c) = fun _ => 0 := by
  ext p
  simp [partialAt]

theorem diff (h : Mode V) (e : Plane) : Mode (partialAt e V) := by
  induction h with
  | const c => rw [diff_const]; exact const _
  | coord i => rw [diff_coord]; exact const _
  | add hf hg ih ih' => rw [partial_add hf.smooth hg.smooth]; exact ih.add ih'
  | mul hf hg ih ih' =>
    rw [partial_mul hf.smooth hg.smooth]
    exact (ih.mul hg).add (hf.mul ih')
  | cos hf ih => rw [diff_cos hf]; exact hf.sin.neg.mul ih
  | sin hf ih => rw [diff_sin hf]; exact hf.cos.mul ih

theorem dv (h : Mode V) : Mode (dV V) := h.diff _
theorem dw (h : Mode V) : Mode (dW V) := h.diff _

theorem voltage (K m : ℝ) : Mode (voltageDrift K m) := by
  have hh := (coord 0).sub (((coord 0).pow 3).mul (const (3:ℝ)⁻¹))
  simp only [← div_eq_mul_inv] at hh
  exact (hh.sub (coord 1)).sub ((const K).mul ((coord 0).sub (const m)))

theorem recovery (b a ε : ℝ) : Mode (recoveryDrift b a ε) :=
  (const ε).mul (((coord 0).add (const a)).sub ((const b).mul (coord 1)))

theorem op (h : Mode V) (K b a ε D m : ℝ) : Mode (spatial K b a ε D m V) :=
  (((voltage K m).mul h.dv).add ((recovery b a ε).mul h.dw)).add ((const D).mul h.dv.dv)

end Mode
end KineticCanards
