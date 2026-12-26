module
public import Solution.WindowCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stability of the equal-height landing with respect to diffusivity. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt
open EvenDescent
variable {K b Rm d D E R : ℝ}

namespace Window
variable (h : Window K b d Rm) (hK : 128 ≤ K) (hm : Rm < 2)
include h hK hm

theorem landing_change :
    ∃ C > 0, ∀ D ∈ Icc 0 d, ∀ E ∈ Icc 0 d, ∀ R ∈ Ioc 0 Rm,
      |landing K D R - landing K E R| ≤ C * |D-E| := by
  obtain ⟨c,hc,C,hC,hb⟩ := h.bend_limits hK
  obtain ⟨B,hB,hv⟩ := h.rise_change hK
  let W := √(16*C/c)
  have hp : 0 < W := by unfold W; positivity
  let M := 2*B*(1+W)/c
  have hh : 0 < M := by unfold M; positivity
  suffices H : ∀ D ∈ Icc 0 d, ∀ E ∈ Icc 0 d, ∀ R ∈ Ioc 0 Rm,
      landing K D R ≤ landing K E R →
      landing K E R - landing K D R ≤ M * |D-E| by
    refine ⟨M,hh,fun D hD E hE R hR => ?_⟩
    rcases le_total (landing K D R) (landing K E R) with h|h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact H _ hD _ hE _ hR h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm D E]
    exact H _ hE _ hD _ hR h
  intro D hD E hE R hR hle
  let u := landing K D R
  let v := landing K E R
  have su := h.shape D hD
  have sv := h.shape E hE
  have hu : u ∈ Ioo (0:ℝ) 1 := (su.landing_spec hK hR).1
  have hv' : v ∈ Ioo (0:ℝ) 1 := (sv.landing_spec hK hR).1
  have h₀ : rise K D (-u) = rise K D R := su.landing_eq hK hR
  have h₁ : rise K E (-v) = rise K E R := sv.landing_eq hK hR
  have hx : R ≤ W*v := sv.landing_lower hK hR hm hc hC (hb _ hE)
  have hi := (su.left_height hK (hb _ hD) (Ioo_subset_Icc_self hu)
    (Ioo_subset_Icc_self hv') hle).1
  change c*((v^2-u^2)/2) ≤ rise K D (-v) - rise K D (-u) at hi
  have h₂ := hv D hD E hE (-v) ⟨by linarith [hv'.2],by linarith [hv'.1]⟩
  have h₃ := hv D hD E hE R ⟨by linarith [hR.1],by linarith [hR.2]⟩
  rw [abs_neg,abs_of_pos hv'.1] at h₂
  rw [abs_of_pos hR.1] at h₃
  have H : c*v*(v-u) ≤ 2*B*(1+W)*|D-E| *v := by
    have hu' : 0 ≤ c*u*(v-u) := mul_nonneg (mul_pos hc hu.1).le (sub_nonneg.mpr hle)
    linarith [(abs_le.mp h₂).2,(abs_le.mp h₃).1,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ B*|D-E| by positivity)]
  have hv0 := hv'.1
  apply (mul_le_mul_iff_right₀ (mul_pos hc hv0)).mp
  change c*v*(v-u) ≤ c*v*(M*|D-E|)
  exact H.trans_eq (by unfold M; field_simp)

end Window
end KineticCanards.Tilt
