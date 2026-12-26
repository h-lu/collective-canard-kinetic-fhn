module
public import Solution.PairedPropagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The same scalar tests serve for the weak moment equations and the frozen density. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

namespace Tests
variable {f g a : ℝ → ℝ} {n m : ℕ} {B C : ℝ}
variable {φ ψ ξ : ι → ℝ → ℝ} {d e : ι → ℝ}


def static (f : ℝ → ℝ) (y : (ℝ × ℝ) × ℝ) := f y.2

namespace Nice
variable (H : Nice f)
include H
theorem moderate : Moderate f := by
  obtain ⟨m,C,hc,h⟩ := Bundle.poly H
  exact ⟨H.smooth.continuous,m,C,hc.le,fun u => by simpa [growth] using h () u⟩

theorem first (p v : ℝ) : D₁ f p v = deriv f p*v := by
  apply once (H.smooth.of_le (by simp))
  simpa only [smul_eq_mul,one_mul,zero_mul,add_zero] using!
    ((H.smooth.differentiable (by simp) _).hasDerivAt.comp (0:ℝ)
      (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add p))

theorem second (p v : ℝ) : D₂ f p v = deriv (deriv f) p*v^2 := by
  apply twice (H.smooth.of_le (by simp))
  simp only [H.first,smul_eq_mul]
  refine ((((H.slope.smooth.differentiable (by simp) _).hasDerivAt.comp (0:ℝ)
    (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add p)).mul_const v).congr_deriv ?_)
  simp; ring

theorem probe : Probe f := by
  refine ⟨H.smooth.of_le (by simp),H.moderate,?_,?_⟩
  · simp only [H.first]
    exact (Moderate.identity.fst.comp H.slope.moderate).mul Moderate.identity.snd
  simp only [H.second]
  exact (Moderate.identity.fst.comp H.slope.slope.moderate).mul (Moderate.identity.snd.pow 2)

theorem static_smooth : ContDiff ℝ ∞ (static f) := H.smooth.comp contDiff_snd
theorem static_dir (v : (ℝ × ℝ) × ℝ) :
    Poisson.δ v (static f) = static (fun u => v.2*deriv f u) := by
  funext p
  rw [Poisson.δ,static,show static f = f ∘ (@Prod.snd (ℝ × ℝ) ℝ) from rfl,
    fderiv_comp _ (H.smooth.differentiable (by simp) _) differentiableAt_snd]
  rw [show fderiv ℝ (@Prod.snd (ℝ × ℝ) ℝ) p =
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ from hasFDerivAt_snd.fderiv,
    ContinuousLinearMap.comp_apply,mul_comm]
  exact H.first p.2 v.2

theorem regular : Poisson.Regular (static f) := by
  refine ⟨H.static_smooth,?_⟩
  intro n
  have h₀ (f : ℝ → ℝ) (h : Nice f) : Poisson.Growth (static f) := by
    obtain ⟨m,C,hc,h⟩ := Bundle.poly h
    exact fun _ _ => ⟨m,C,hc,fun _ _ => h ()⟩
  induction n generalizing f with
  | zero => exact h₀ _ H
  | succ n ih =>
    refine ⟨h₀ _ H,fun v => ?_⟩
    rw [H.static_dir]
    exact ih (H.slope.cmul _)

theorem static_volt : Poisson.voltage (static f) = static (deriv f) := by
  simp only [Poisson.voltage,H.static_dir,one_mul]

theorem static_par (v : ℝ × ℝ) : Poisson.paramDir v (static f) = fun _ => 0 := by
  simp only [Poisson.paramDir,H.static_dir,zero_mul]; rfl

end Nice

end Tests
end KineticCanards.Response
