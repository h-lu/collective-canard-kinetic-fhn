module
public import Solution.VarianceMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Exact affine one-turn variance map in the signed chart. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}
namespace Problem
variable (P : Problem K b R)

theorem landing :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Ioc (0:ℝ) R, Tilt.Shape K (σ^2) R →
      P.F (σ,-Tilt.landing K (σ^2) z) = -P.F (σ,z) := by
  filter_upwards [P.correct] with σ h
  intro z hz hs
  have hl := (hs.landing_spec P.strong hz).1
  have he : P.F (σ,-Tilt.landing K (σ^2) z)^2 = P.F (σ,z)^2 := by
    rw [h _ ⟨by linarith [hl.2],by linarith [hl.1,hz.1,hz.2]⟩,h _ ⟨by linarith [hz.1],hz.2⟩,
      hs.landing_eq P.strong hz]
  nlinarith [P.pos σ hz.1,P.neg σ (neg_lt_zero.mpr hl.1)]

def W (p : ℝ × ℝ) := P.data.W (P.coord p)
def shift (p : ℝ × ℝ) := P.data.N (P.coord p)/factor K b
def invariant (p : ℝ × ℝ) (t : ℝ) := P.center p.1 + P.W p * (t-P.center p.1) - P.shift p

theorem ws : ContDiff ℝ ∞ P.W := P.data.ws.comp P.coord_smooth
theorem shift_smooth : ContDiff ℝ ∞ P.shift := (P.data.ns.comp P.coord_smooth).div_const _

theorem invariant_zero (σ t : ℝ) : P.invariant (σ,0) t = t := by
  simp [invariant,shift,W,coord,P.zero,Data.W,Data.J,Data.N,anti]

theorem endpoint_eq (σ s : ℝ) :
    P.data.N (σ,s) - P.data.N (σ,-s) =
      (P.data.W (σ,s)-P.data.W (σ,-s))*P.data.M (σ,s) := by
  rw [← evenSum_eq P.data.ns,← evenSum_eq P.data.ws,Data.M]
  have hh := P.data.den_pos σ s
  field_simp

theorem affine {w : ℝ} (he : P.F (σ,w) = -P.F (σ,z)) (t : ℝ) :
    P.invariant (σ,w) t =
      P.q (σ,z)*P.invariant (σ,z) t + (1-P.q (σ,z))*P.τ (σ,z) := by
  have hx : 0 < P.data.W (σ,P.F (σ,z)) := exp_pos _
  have hf := P.fp
  have hn := P.endpoint_eq σ (P.F (σ,z))
  unfold invariant q τ W shift coord Data.T
  dsimp only
  rw [he]
  field_simp
  linear_combination P.data.W (σ,-P.F (σ,z)) * hn

theorem memory_lt (σ : ℝ) (hz : 0 < z) : P.q (σ,z) < 1 :=
  sub_pos.mp ((mul_pos hz (P.loss_pos σ z)).trans_eq (P.q_formula σ z).symm)

theorem fixed (σ : ℝ) (hz : 0 < z) (t : ℝ) :
    P.q (σ,z)*t + (1-P.q (σ,z))*P.τ (σ,z) = t ↔ t = P.τ (σ,z) := by
  have h : 0 < 1 - P.q (σ,z) := sub_pos.mpr (P.memory_lt σ hz)
  constructor
  · intro he
    apply mul_left_cancel₀ h.ne'
    linarith
  rintro rfl
  ring

end Problem
end KineticCanards.Variance
