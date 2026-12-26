module
public import Solution.LagCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Regular division for the planar correction and the fold jet of the slow speed. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}
namespace Physical
variable (P : Physical K b R)

def a (p : ℝ × ℝ) := 2*P.v p*right P.F p
def flow (p : ℝ × ℝ) := P.B b p*(right (P.B b) p + b)
def planar (σ : ℝ) := P.flow (σ,0)
def B₁ (p : ℝ × ℝ) := divided P.flow p/P.a p
def planarNext (p : ℝ × ℝ) :=
  (b+right (P.B b) p)*P.B₁ p + P.B b p*right P.B₁ p

theorem a_pos (p : ℝ × ℝ) : 0 < P.a p :=
  mul_pos (mul_pos two_pos (P.v_pos _ _)) (P.deriv_pos _ _)

theorem a_smooth : ContDiff ℝ ∞ P.a :=
  (contDiff_const.mul P.vs).mul (right_smooth P.smooth)

theorem flow_smooth : ContDiff ℝ ∞ P.flow :=
  (P.b_smooth b).mul ((right_smooth (P.b_smooth b)).add contDiff_const)

theorem planar_smooth : ContDiff ℝ ∞ P.planar :=
  P.flow_smooth.comp (contDiff_id.prodMk contDiff_const)

theorem B₁_smooth : ContDiff ℝ ∞ P.B₁ :=
  (divided_smooth P.flow_smooth).div P.a_smooth fun p => (P.a_pos p).ne'

theorem next_smooth : ContDiff ℝ ∞ P.planarNext :=
  ((contDiff_const.add (right_smooth (P.b_smooth b))).mul P.B₁_smooth).add
    ((P.b_smooth b).mul (right_smooth P.B₁_smooth))

theorem factor_tangent (σ z : ℝ) : P.jv (σ,z) = z * P.a (σ,z) := by
  rw [Chart.jv,← P.v_eq,a]
  ring

theorem correction_eq (σ z : ℝ) : P.jv (σ,z)*P.B₁ (σ,z) = P.flow (σ,z)-P.planar σ := by
  rw [P.factor_tangent,B₁,mul_assoc,mul_div_cancel₀ _ (P.a_pos _).ne',
    divided_eq P.flow_smooth,planar]

theorem at_fold (σ : ℝ) : P.a (σ,0) = 2*P.v (σ,0)^2 ∧ P.B b (σ,0) = 1/P.a (σ,0) := by
  have hv : P.v (σ,0) = right P.F (σ,0) := divided_zero _ _
  have hs : P.safeSpeed b (σ,0) = 1 := by
    simp only [Chart.safeSpeed,Chart.speed,mul_zero,zero_mul,sub_zero]
    exact clip_eq (by norm_num) (by norm_num)
  exact ⟨by rw [a,hv]; ring,by rw [Chart.B,hs,a]⟩

theorem germ (σ : ℝ) : ∀ᶠ z in 𝓝 (0:ℝ), P.B b (σ,z) = P.speed b (σ,z)/P.a (σ,z) := by
  have hh := (along_smooth (P.speed_smooth b) σ).continuous.tendsto 0
  have h₀ : 2*(1/4) < along (P.speed b) σ 0 := by norm_num [along,Chart.speed]
  filter_upwards [hh.eventually (lt_mem_nhds h₀)] with z hz
  rw [Chart.B,Chart.safeSpeed,clip_eq (by norm_num) (show 2*(1/4) ≤ P.speed b (σ,z) from hz.le)]
  rfl

theorem B_jet (σ : ℝ) : right (P.B b) (σ,0) = -b/2-right P.a (σ,0)/P.a (σ,0)^2 := by
  have hv := right_deriv P.vs σ 0
  have hs : HasDerivAt (along (P.speed b) σ) (-b*P.v (σ,0)^2) 0 := by
    convert! ((((hasDerivAt_id' (0:ℝ)).const_mul b).mul (hv.pow 2)).const_sub 1) using 1
    simp
  have ha := P.a_pos (σ,0)
  have hd := (hs.div (right_deriv P.a_smooth σ 0) ha.ne').congr_of_eventuallyEq (P.germ σ)
  rw [(right_deriv (P.b_smooth b) σ 0).unique hd]
  have he : along (P.speed b) σ 0 = 1 := by simp [along,Chart.speed]
  rw [he]
  field_simp
  nlinarith only [congrArg (fun t => b*P.a (σ,0)*t) (P.at_fold σ).1]

end Physical
end KineticCanards.Variance
