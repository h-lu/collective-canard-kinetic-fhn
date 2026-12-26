module
public import Solution.DiscreteField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A short Euler step on observables, with a prescribed translation in
voltage. Higher derivatives may depend on the cutoff. The first derivative
bound uses the two signs in Stable and avoids that dependence. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Dual

def advance (F G : Plane → ℝ) (h k : ℝ) (p : Plane) :=
  (p + h • (F p • point 1 0 + G p • point 0 1)) + point k 0

theorem advance_eq (F G : Plane → ℝ) (h k : ℝ) (p : Plane) :
    advance F G h k p = shift k (p + h • point (F p) (G p)) := by
  ext i
  fin_cases i <;> simp [advance,shift]

variable {F G V : Plane → ℝ} {A B C h : ℝ} (H : Stable C F G)

include H
theorem advance_smooth (h k : ℝ) : ContDiff ℝ ∞ (advance F G h k) := by
  have hF := H.first
  have hG := H.second
  unfold advance
  fun_prop

theorem advance_diff (hv : ContDiff ℝ ∞ V) (h k : ℝ) (e : Plane) :
    partialAt e (V ∘ advance F G h k) = fun p =>
      partialAt e V (advance F G h k p) +
      h * (partialAt e F p * dV V (advance F G h k p) +
        partialAt e G p * dW V (advance F G h k p)) := by
  ext p
  have hF := (H.first.differentiable (by simp) p).hasFDerivAt.smul_const (point 1 0)
  have hG := (H.second.differentiable (by simp) p).hasFDerivAt.smul_const (point 0 1)
  have hx := ((hasFDerivAt_id p).add ((hF.add hG).const_smul h)).add_const (point k 0)
  have hd := (hv.differentiable (by simp) (advance F G h k p)).hasFDerivAt.comp p hx
  have he := congrArg (fun f : Plane →L[ℝ] ℝ => f e) hd.fderiv
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,
    smul_eq_mul] at he
  exact he

omit H in
theorem Jet.reduce {i j : ℕ} (hf : Jet j A F) (hij : i ≤ j) : Jet i A F := by
  induction hij with
  | refl => exact hf
  | step _ h => exact h hf.lower

theorem advance_higher {i : ℕ} (hi : i ≤ 3) (hv : Jet i B V)
    (hh : 0 ≤ h) (k : ℝ) : Jet i ((1+8*C*h)^i * B) (V ∘ advance F G h k) := by
  have hc := (H.jets _ axisV).1.nonneg
  have hs : 1 ≤ 1+8*C*h := le_add_of_nonneg_right (by positivity)
  induction i generalizing V with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨hv.smooth.comp (advance_smooth H h k),fun p => hv.le _⟩
  | succ i ih =>
    have hn : i ≤ 2 := by omega
    have h₂ : (2:ℝ)^i ≤ 4 := by
      convert! pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hn using 1
      norm_num
    have hV := ih (by omega) (hv.diff axisV)
    have hW := ih (by omega) (hv.diff axisW)
    apply Jet.build (hv.smooth.comp (advance_smooth H h k))
    · exact fun p => (hv.le _).trans (le_mul_of_one_le_left hv.nonneg (one_le_pow₀ hs))
    intro e he
    rw [advance_diff H hv.smooth]
    have h₁ := ((H.jets _ he).1.reduce hn).mul hV
    have h₂' := ((H.jets _ he).2.reduce hn).mul hW
    have hu := (ih (by omega) (hv.diff he)).add ((h₁.add h₂').mul_left hh)
    refine hu.mono ?_
    have hb := hv.nonneg
    have hh' := mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ C * ((1+8*C*h)^i * B) * h by positivity)
    rw [pow_succ]
    linarith

omit H in
theorem one_component {x y u v : ℝ} (hh : 0 ≤ h) (hs : h*C ≤ 1)
    (hx : |x| ≤ C) (hn : x ≤ 0) (hy : |y| ≤ 1) (hu : |u| ≤ A) (hv : |v| ≤ A) :
    |u + h*(x*u + y*v)| ≤ (1+h)*A := by
  have h₁ : 0 ≤ 1+h*x := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hh]
  have h₂ : 1+h*x ≤ 1 := by linarith [mul_nonpos_of_nonneg_of_nonpos hh hn]
  rw [show u + h*(x*u+y*v) = (1+h*x)*u + h*(y*v) by ring,add_mul 1 h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg h₁,abs_mul,abs_of_nonneg hh,abs_mul]
  exact add_le_add (mul_le_mul h₂ hu (abs_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hy).trans hv) hh)

theorem advance_first (hv : Jet 1 A V) (hh : 0 ≤ h) (hs : h*C ≤ 1) (k : ℝ) :
    Jet 1 ((1+h)*A) (V ∘ advance F G h k) := by
  refine Jet.build (hv.smooth.comp (advance_smooth H h k))
    (fun p => (hv.le _).trans (le_mul_of_one_le_left hv.nonneg (by linarith))) ?_
  intro e he
  refine ⟨partial_smooth (hv.smooth.comp (advance_smooth H h k)) e,?_⟩
  rw [advance_diff H hv.smooth]
  intro p
  rcases he with rfl|rfl
  · exact one_component hh hs ((H.jets _ axisV).1.le _) (H.sign p).1 (H.cross p).1
      ((hv.diff axisV).le _) ((hv.diff axisW).le _)
  · dsimp only
    rw [add_comm (partialAt (point 0 1) F p * _)]
    exact one_component hh hs ((H.jets _ axisW).2.le _) (H.sign p).2 (H.cross p).2
      ((hv.diff axisW).le _) ((hv.diff axisV).le _)

end KineticCanards.Dual
