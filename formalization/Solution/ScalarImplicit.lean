module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp

/-! Scalar implicit equations with an arbitrary Banach parameter. -/

public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace KineticCanards.ScalarImplicit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E × ℝ → ℝ} {x : E} {y d : ℝ}

theorem invertible {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible := by
  have he (t : ℝ) : L t = t * L 1 := by
    simpa using L.map_smul t (1 : ℝ)
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [he]
    field_simp
  · apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [he t]
    field_simp

theorem root_local (hF : ContDiffAt ℝ ∞ F (x,y)) (hz : F (x,y) = 0)
    (hdy : HasDerivAt (fun t => F (x,t)) d y) (hne : d ≠ 0) :
    ∃ g : E → ℝ, g x = y ∧ ContDiffAt ℝ ∞ g x ∧ ∀ᶠ z in 𝓝 x, F (z, g z) = 0 := by
  have h : (fderiv ℝ F (x,y) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply invertible
    have hd := (hF.differentiableAt (by simp)).hasFDerivAt
    have eq := hd.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    exact (eq.unique hdy).trans_ne hne
  refine ⟨hF.implicitFunction (by simp) h, hF.implicitFunction_apply_self _ _,
    hF.contDiffAt_implicitFunction _ _, ?_⟩
  exact (hF.eventually_apply_implicitFunction (by simp) h).mono fun _ h' => h'.trans hz

/-- A fixed open isolating interval gives local uniqueness, so the chosen
root is smooth independently of the choice mechanism. -/
theorem root_smooth {g : E → ℝ} {I : Set ℝ}
    (hF : ContDiffAt ℝ ∞ F (x,g x))
    (hdy : HasDerivAt (fun t => F (x,t)) d (g x)) (hne : d ≠ 0)
    (hx : I ∈ 𝓝 (g x)) (hu : ∀ᶠ z in 𝓝 x, ∀ t ∈ I, F (z,t) = 0 ↔ t = g z) :
    ContDiffAt ℝ ∞ g x := by
  have hz := (hu.self_of_nhds _ (mem_of_mem_nhds hx)).mpr rfl
  obtain ⟨f, hf, hfd, hfe⟩ := root_local hF hz hdy hne
  apply hfd.congr_of_eventuallyEq
  have hfi := hfd.continuousAt.eventually (show ∀ᶠ y in 𝓝 (f x), y ∈ I by rw [hf]; exact hx)
  filter_upwards [hu, hfe, hfi] with z hzu hzf hzi
  exact ((hzu _ hzi).mp hzf).symm

end KineticCanards.ScalarImplicit
