module
public import Solution.GaussianTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A polynomial bound on the one-dimensional Poisson gradient for every centered regular test. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

variable {p : Base} {M C : ℝ} {n : ℕ}

theorem tail_integral (hK : 128 ≤ K) (hp : Tilt.center K p ^ 2 ≤ M) (hc : 0 < C)
    (hf : ∀ t, |F (p,t)| ≤ C*(1+|t|)^n) {s : Set ℝ} (hs : MeasurableSet s)
    (hu : ∀ t ∈ s, 0 ≤ u*(t-u)) :
    |raw K s F p| ≤ C*(1+|u|)^n*ρ K (p,u)*(∫ r, envelope n M r) := by
  let c := C*(1+|u|)^n*ρ K (p,u)
  have h₀ : 0 ≤ c := by unfold c; have := ρ_pos K (p,u); positivity
  have hi := ((envelope_int n M).comp_sub_right u).const_mul c
  have hn := ae_of_all volume fun t => mul_nonneg h₀ (envelope_nonneg n M (t-u))
  have hl : ∀ᵐ t ∂volume.restrict s, ‖weight K F p t‖ ≤ c*envelope n M (t-u) :=
    (ae_restrict_mem hs).mono (fun t ht => tail_le hK hp hc hf (hu t ht))
  rw [raw,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.integrableOn hl).trans ((setIntegral_le_integral hi hn).trans_eq ?_)
  rw [integral_const_mul,integral_sub_right_eq_self]

theorem outward (hK : 128 ≤ K) (h : Regular F) (hz : Vanishes K F)
    (hp : Tilt.center K p ^ 2 ≤ M) (hc : 0 < C)
    (hf : ∀ t, |F (p,t)| ≤ C*(1+|t|)^n) (u : ℝ) :
    |lowerMass K F (p,u)| ≤ C*(1+|u|)^n*ρ K (p,u)*(∫ r, envelope n M r) := by
  rcases le_total u 0 with hu|hu
  · exact tail_integral hK hp hc hf measurableSet_Iic
      (fun _ ht => mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr ht))
  have he : lowerMass K F (p,u) + raw K (Iic u)ᶜ F p = 0 := by
    simpa only [lowerMass,raw,Measure.restrict_univ,integral_add_compl measurableSet_Iic
      (integrable hK h p)] using
      (integral_add_compl (measurableSet_Iic (a := u)) (integrable hK h p)).trans
        (by simpa only [raw,Measure.restrict_univ] using hz p)
  rw [eq_neg_of_add_eq_zero_left he,abs_neg,compl_Iic]
  exact tail_integral hK hp hc hf measurableSet_Ioi
    (fun _ ht => mul_nonneg hu (sub_nonneg.mpr (mem_Ioi.mp ht).le))

theorem kernel_growth (hK : 128 ≤ K) (h : Regular F) (hz : Vanishes K F) :
    Growth (kernel K F) := by
  intro s hs
  obtain ⟨n,C,hc,hh⟩ := h.growth s hs
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn
    ((Tilt.center_smooth hK).continuous.pow 2).continuousOn
  let B := ∫ r, envelope n M r
  refine ⟨n,C*(|B|+1),by positivity,fun p hp u => ?_⟩
  have hl : Tilt.center K p ^ 2 ≤ M := (le_abs_self _).trans (hm p hp)
  have he := outward hK h hz hl hc (hh p hp) u
  rw [kernel,abs_div,abs_of_pos (ρ_pos _ _),div_le_iff₀ (ρ_pos _ _)]
  refine he.trans ?_
  have hρ := ρ_pos K (p,u)
  calc
    _ ≤ C*(1+|u|)^n*ρ K (p,u)*(|B|+1) :=
      mul_le_mul_of_nonneg_left (show B ≤ |B|+1 by linarith [le_abs_self B]) (by positivity)
    _ = _ := by ring

end KineticCanards.Poisson
