module
public import Solution.ProcessFP
public import Solution.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds on iterated partial derivatives for a discrete backward
test. These tests themselves need no compact support. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ContDiff
namespace KineticCanards.Dual

def Axis (e : Plane) : Prop := e = point 1 0 ∨ e = point 0 1

theorem axisV : Axis (point 1 0) := Or.inl rfl
theorem axisW : Axis (point 0 1) := Or.inr rfl

def bounds : ℕ → ℝ → (Plane → ℝ) → Prop
  | 0, B, F => ∀ p, |F p| ≤ B
  | k+1, B, F => (∀ p, |F p| ≤ B) ∧ ∀ e, Axis e → bounds k B (partialAt e F)

structure Jet (k : ℕ) (B : ℝ) (F : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  control : bounds k B F

variable {k : ℕ} {A B C : ℝ} {F G : Plane → ℝ}

theorem Jet.le (hf : Jet k A F) (p : Plane) : |F p| ≤ A := by
  cases k with
  | zero => exact hf.control p
  | succ k => exact hf.control.1 p

theorem Jet.nonneg (hf : Jet k A F) : 0 ≤ A := (abs_nonneg _).trans (hf.le 0)

theorem Jet.diff (hf : Jet (k+1) A F) {e : Plane} (he : Axis e) :
    Jet k A (partialAt e F) :=
  ⟨partial_smooth hf.smooth e,hf.control.2 _ he⟩

theorem Jet.build (hf : ContDiff ℝ ∞ F) (h : ∀ p, |F p| ≤ A)
    (hd : ∀ e, Axis e → Jet k A (partialAt e F)) : Jet (k+1) A F :=
  ⟨hf, h,fun e he => (hd e he).control⟩

theorem Jet.mono (hf : Jet k A F) (hle : A ≤ B) : Jet k B F := by
  induction k generalizing F with
  | zero => exact ⟨hf.smooth,fun p => (hf.le p).trans hle⟩
  | succ k ih =>
    exact Jet.build hf.smooth (fun p => (hf.le p).trans hle)
      (fun _ he => ih (hf.diff he))

theorem Jet.lower (hf : Jet (k+1) A F) : Jet k A F := by
  induction k generalizing F with
  | zero => exact ⟨hf.smooth,hf.le⟩
  | succ k ih => exact Jet.build hf.smooth hf.le (fun _ he => ih (hf.diff he))

theorem partial_add (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (e : Plane) :
    partialAt e (fun p => F p + G p) = fun p => partialAt e F p + partialAt e G p := by
  ext p
  have hd := ((hf.differentiable (by simp) p).hasFDerivAt.add
    (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  exact congrArg (fun l : Plane →L[ℝ] ℝ => l e) hd

theorem partial_mul (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (e : Plane) :
    partialAt e (fun p => F p * G p) =
      fun p => partialAt e F p * G p + F p * partialAt e G p := by
  ext p
  have hd := ((hf.differentiable (by simp) p).hasFDerivAt.mul
    (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  have he := congrArg (fun l : Plane →L[ℝ] ℝ => l e) hd
  simp only [add_apply,smul_apply,smul_eq_mul] at he
  unfold partialAt
  convert! he using 1
  ring

theorem Jet.add (hf : Jet k A F) (hg : Jet k B G) :
    Jet k (A+B) (fun p => F p + G p) := by
  have he (p : Plane) := (abs_add_le _ _).trans (add_le_add (hf.le p) (hg.le p))
  induction k generalizing F G with
  | zero => exact ⟨hf.smooth.add hg.smooth,he⟩
  | succ k ih =>
    apply Jet.build (hf.smooth.add hg.smooth) he
    intro e ha
    rw [partial_add hf.smooth hg.smooth]
    exact ih (hf.diff ha) (hg.diff ha) (fun p => (abs_add_le _ _).trans
      (add_le_add ((hf.diff ha).le p) ((hg.diff ha).le p)))

theorem Jet.mul_left (hf : Jet k A F) (hc : 0 ≤ C) :
    Jet k (C*A) (fun p => C * F p) := by
  induction k generalizing F with
  | zero =>
    refine ⟨contDiff_const.mul hf.smooth,fun p => ?_⟩
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hf.le _) hc
  | succ k ih =>
    apply Jet.build (contDiff_const.mul hf.smooth)
    · intro p
      rw [abs_mul,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hf.le _) hc
    intro e ha
    rw [partial_mul contDiff_const hf.smooth]
    have hh : partialAt e (fun _ => C) = 0 := by ext x; simp [partialAt]
    simp only [hh,Pi.zero_apply,zero_mul,zero_add]
    exact ih (hf.diff ha)

theorem Jet.mul (hf : Jet k A F) (hg : Jet k B G) :
    Jet k (2^k*(A*B)) (fun p => F p * G p) := by
  induction k generalizing F G with
  | zero =>
    refine ⟨hf.smooth.mul hg.smooth, fun p => ?_⟩
    rw [pow_zero,one_mul,abs_mul]
    exact mul_le_mul (hf.le _) (hg.le _) (abs_nonneg _) hf.nonneg
  | succ k ih =>
    apply Jet.build (hf.smooth.mul hg.smooth)
    · intro p
      rw [abs_mul]
      exact (mul_le_mul (hf.le _) (hg.le _) (abs_nonneg _) hf.nonneg).trans
        (le_mul_of_one_le_left (mul_nonneg hf.nonneg hg.nonneg) (one_le_pow₀ (by norm_num)))
    intro e ha
    rw [partial_mul hf.smooth hg.smooth]
    exact ((ih (hf.diff ha) hg.lower).add (ih hf.lower (hg.diff ha))).mono
      (le_of_eq (by rw [pow_succ]; ring))

theorem jet_of_test (k : ℕ) (hf : Test F) : ∃ B : ℝ, Jet k B F := by
  induction k generalizing F with
  | zero =>
    obtain ⟨B,_,hB⟩ := hf.sup_bound
    exact ⟨B,hf.smooth,hB⟩
  | succ k ih =>
    obtain ⟨A,_,hA⟩ := hf.sup_bound
    obtain ⟨B,hB⟩ := ih (hf.diff (point 1 0))
    obtain ⟨C,hC⟩ := ih (hf.diff (point 0 1))
    refine ⟨max A (max B C),Jet.build hf.smooth
      (fun p => (hA p).trans (le_max_left _ _)) ?_⟩
    rintro e (rfl|rfl)
    · exact hB.mono (le_max_of_le_right (le_max_left _ _))
    · exact hC.mono (le_max_of_le_right (le_max_right _ _))

theorem Jet.lip (h : Jet 1 A F) :
    LipschitzWith ⟨2*A,mul_nonneg (by norm_num) h.nonneg⟩ F := by
  apply lipschitzWith_of_nnNorm_fderiv_le (h.smooth.differentiable (by simp))
  intro x
  change ‖fderiv ℝ F x‖ ≤ 2*A
  have hA := h.nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  have he := fderiv_point F x (p 0) (p 1)
  rw [point_eta] at he
  rw [he,Real.norm_eq_abs,two_mul,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_comm A]
  exact add_le_add (mul_le_mul (p.norm_apply_le 0) ((h.diff axisV).le _) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (p.norm_apply_le 1) ((h.diff axisW).le _) (abs_nonneg _) (norm_nonneg _))

theorem Jet.dist (h : Jet 1 A F) (p q : Plane) : |F p - F q| ≤ 2*A*‖p-q‖ := by
  have he := h.lip.dist_le_mul p q
  rwa [Real.dist_eq,dist_eq_norm_sub] at he

end KineticCanards.Dual
