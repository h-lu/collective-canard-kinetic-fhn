module
public import Solution.CubicExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The upper bounds on the diagonal partials and the off-diagonal
bounds do not depend on the extension radius. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards.Dual

variable {k n : ℕ} {A B K b ε : ℝ} {F G : Plane → ℝ}

theorem jet_const (k : ℕ) (x : ℝ) : Jet k |x| (fun _ => x) := by
  induction k generalizing x with
  | zero => exact ⟨contDiff_const,fun _ => le_rfl⟩
  | succ k ih =>
    refine Jet.build contDiff_const (fun _ => le_rfl) ?_
    intro e _
    have h : partialAt e (fun _ => x) = (fun _ => 0) := by ext; simp [partialAt]
    rw [h]
    exact (ih 0).mono (by simp)

theorem voltage_lift (k : ℕ) {φ : ℝ → ℝ} (hφ : Test φ) :
    ∃ B, Jet k B (fun p => φ (p 0)) := by
  have hc : ContDiff ℝ ∞ (fun p : Plane => φ (p 0)) := hφ.smooth.comp (by fun_prop)
  obtain ⟨A,hA,ha⟩ := hφ.bound
  induction k generalizing φ A with
  | zero => exact ⟨A,hc,fun p => ha _⟩
  | succ k ih =>
    obtain ⟨M,hM,hm⟩ := hφ.deriv_test.bound
    have hd : ContDiff ℝ ∞ (fun p : Plane => deriv φ (p 0)) :=
      hφ.deriv_test.smooth.comp (by fun_prop)
    obtain ⟨B,hB⟩ := ih hφ.deriv_test hd M hM hm
    refine ⟨max A B,Jet.build hc (fun p => (ha _).trans (le_max_left _ _)) ?_⟩
    rintro e (rfl|rfl)
    · have he : dV (fun p => φ (p 0)) = fun p => deriv φ (p 0) := by
        ext p
        simpa only [point_eta,point_zero] using (dV_slice hc (p 0) (p 1)).symm
      unfold dV at he
      rw [he]
      exact hB.mono (le_max_right _ _)
    · have he : dW (fun p => φ (p 0)) = fun _ => 0 := by
        ext p
        simpa only [point_eta,point_zero,deriv_const'] using (dW_slice hc (p 0) (p 1)).symm
      unfold dW at he
      rw [he]
      exact (jet_const k 0).mono (by simpa using hA.trans (le_max_left A B))

def field (n : ℕ) (K m : ℝ) (p : Plane) :=
  K*m - p 1 - (K-1)*(p 0) - primitive n (p 0)

theorem field_eq {p : Plane} (hp : window n p ≠ 0) (K m : ℝ) :
    field n K m p = voltageDrift K m p := by
  rw [field,window_exact hp,voltageDrift,f]
  ring

theorem field_smooth (n : ℕ) (K m : ℝ) : ContDiff ℝ ∞ (field n K m) := by
  have hc := primitive_smooth n
  unfold field
  fun_prop

theorem recovery_smooth (b a ε : ℝ) : ContDiff ℝ ∞ (recoveryDrift b a ε) := by
  unfold recoveryDrift
  fun_prop

theorem field_dV (n : ℕ) (K m : ℝ) :
    dV (field n K m) = fun p => -(K-1) + (-1)*curvature n (p 0) := by
  ext p
  have hd := dV_slice (field_smooth n K m) (p 0) (p 1)
  rw [point_eta] at hd
  rw [← hd]
  have he := ((((hasDerivAt_id' (p 0)).const_mul (K-1)).const_sub
    (K*m-p 1)).sub (primitive_deriv n (p 0))).deriv
  exact he.trans (by ring)

theorem field_dW (n : ℕ) (K m : ℝ) : dW (field n K m) = fun _ => -1 := by
  ext p
  have hd := dW_slice (field_smooth n K m) (p 0) (p 1)
  rw [point_eta] at hd
  rw [← hd]
  exact ((((hasDerivAt_id' (p 1)).const_sub (K*m)).sub_const ((K-1)*p 0)).sub_const
    (primitive n (p 0))).deriv

theorem recovery_dV (b a ε : ℝ) : dV (recoveryDrift b a ε) = fun _ => ε := by
  ext p
  have hd := dV_slice (recovery_smooth b a ε) (p 0) (p 1)
  rw [point_eta] at hd
  rw [← hd]
  exact ((((hasDerivAt_id' (p 0)).add_const a).sub_const (b*p 1)).const_mul ε).deriv.trans (mul_one ε)

theorem recovery_dW (b a ε : ℝ) : dW (recoveryDrift b a ε) = fun _ => -(ε*b) := by
  ext p
  have hd := dW_slice (recovery_smooth b a ε) (p 0) (p 1)
  rw [point_eta] at hd
  rw [← hd]
  exact ((((hasDerivAt_id' (p 1)).const_mul b).const_sub (p 0+a)).const_mul ε).deriv.trans (by ring)

structure Stable (C : ℝ) (F G : Plane → ℝ) : Prop where
  first : ContDiff ℝ ∞ F
  second : ContDiff ℝ ∞ G
  jets : ∀ e, Axis e → Jet 2 C (partialAt e F) ∧ Jet 2 C (partialAt e G)
  sign : ∀ p, dV F p ≤ 0 ∧ dW G p ≤ 0
  cross : ∀ p, |dV G p| ≤ 1 ∧ |dW F p| ≤ 1

theorem stable_exists (h : Driven.Range K b ε) (a : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, Stable C (field n K m) (recoveryDrift b a ε) := by
  obtain ⟨B,hB⟩ := voltage_lift 2 (curvature_test n)
  have hv := (jet_const 2 (-(K-1))).add ((jet_const 2 (-1)).mul hB)
  let X := |-(K-1)| + 2^2 * (|(-1:ℝ)| * B)
  have hx : 0 ≤ X := hv.nonneg
  refine ⟨1+X+|ε*b|,by positivity,?_⟩
  intro m
  refine ⟨field_smooth _ _ _,recovery_smooth _ _ _,?_,?_,?_⟩
  · rintro e (rfl|rfl)
    · change Jet 2 _ (dV (field n K m)) ∧ Jet 2 _ (dV (recoveryDrift b a ε))
      rw [field_dV,recovery_dV]
      exact ⟨hv.mono (by change X ≤ _; linarith [abs_nonneg (ε*b)]),
        (jet_const _ _).mono (by rw [abs_of_nonneg h.slow.1]; linarith [h.slow.2,abs_nonneg (ε*b)])⟩
    · change Jet 2 _ (dW (field n K m)) ∧ Jet 2 _ (dW (recoveryDrift b a ε))
      rw [field_dW,recovery_dW]
      exact ⟨(jet_const _ _).mono (by rw [abs_neg,abs_one]; linarith [abs_nonneg (ε*b)]),
        (jet_const _ _).mono (by rw [abs_neg]; linarith)⟩
  · intro p
    rw [field_dV,recovery_dW]
    exact ⟨by linarith [h.large,curvature_nonneg n (p 0)],neg_nonpos.mpr (mul_nonneg h.slow.1 h.positive)⟩
  · intro p
    rw [field_dW,recovery_dV,abs_of_nonneg h.slow.1]
    exact ⟨h.slow.2,by norm_num⟩

end KineticCanards.Dual
