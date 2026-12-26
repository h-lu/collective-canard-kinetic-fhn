module
public import Solution.HeightChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A global signed chart whose square and derivative give the exact rise and tangent on the required interval. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R : ℝ}

theorem Height.raw_right (H : Height K) (hK : 128 ≤ K) (hz : z < 2) :
    0 < right H.raw (0,z) := by
  have hh : 0 < 1-z/3 := by linarith
  have he : along H.raw 0 =ᶠ[𝓝 z] (fun t => t*√(1-t/3)) := by
    filter_upwards [gt_mem_nhds hz] with t ht
    change t*√(clip (1/8) (H.H (0,t))) = t*√(1-t/3)
    rw [H.cubic hK,clip_eq (by norm_num) (by linarith : 2*(1/8) ≤ 1-t/3)]
  have hd := (hasDerivAt_id' z).mul
    ((((hasDerivAt_id' z).div_const 3).const_sub 1).sqrt hh.ne')
  have ht := (right_deriv H.raw_smooth 0 z).unique (hd.congr_of_eventuallyEq he)
  rw [ht]
  have hs := sqrt_pos.mpr hh
  have hsq := sq_sqrt hh.le
  generalize √(1-z/3) = w at hs hsq ⊢
  field_simp
  nlinarith

structure Chart (K R : ℝ) extends Change where
  correct : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R, F (σ,z)^2 = Tilt.rise K (σ^2) z

theorem chart_exists (hK : 128 ≤ K) (hr : 1 < R ∧ R < 2) : Nonempty (Chart K R) := by
  obtain ⟨H⟩ := height_exists hK
  obtain ⟨C,hc⟩ := extend H.raw_smooth (fun _ => by simp [Height.raw])
    (by linarith [hr.1] : 0 ≤ R) (fun _ hz => H.raw_right hK (hz.2.trans_lt hr.2))
  refine ⟨⟨C,?_⟩⟩
  filter_upwards [hc,H.raw_square hK hr.2] with σ he hh
  intro z hz
  rw [(he z hz).1,(hh z hz).1]

namespace Chart
variable (C : Chart K R)

def v := divided C.F
def jv (p : ℝ × ℝ) := 2*C.F p * right C.F p

theorem vs : ContDiff ℝ ∞ C.v := divided_smooth C.smooth
theorem js : ContDiff ℝ ∞ C.jv :=
  (contDiff_const.mul C.smooth).mul (right_smooth C.smooth)

theorem v_eq (σ z : ℝ) : z * C.v (σ,z) = C.F (σ,z) := by
  rw [v,divided_eq C.smooth,C.zero,sub_zero]

theorem v_pos (σ z : ℝ) : 0 < C.v (σ,z) := by
  rcases lt_trichotomy z 0 with h|rfl|h
  · apply pos_of_mul_neg_right _ h.le
    rw [C.v_eq,← C.zero σ]
    exact C.mono σ h
  · rw [v,divided_zero]
    exact C.deriv_pos _ _
  · apply pos_of_mul_pos_right _ h.le
    rw [C.v_eq,← C.zero σ]
    exact C.mono σ h

theorem tangent (hK : 128 ≤ K) (hr : 1 < R) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R, C.jv (σ,z) = Tilt.tangent K (σ^2) z := by
  filter_upwards [C.correct] with σ he
  intro z hz
  have hu := uniqueDiffOn_Icc (show -1 < R by linarith) z hz
  have hd : HasDerivAt (fun t => C.F (σ,t)^2) (C.jv (σ,z)) z := by
    convert (right_deriv C.smooth σ z).pow 2 using 1
    simp [jv]
  exact UniqueDiffWithinAt.eq_deriv _ hu (hd.hasDerivWithinAt.congr
    (fun t ht => (he t ht).symm) (he z hz).symm) (Tilt.rise_deriv hK _ z).hasDerivWithinAt

theorem cubic (hK : 128 ≤ K) (hz : z ∈ Icc (-1:ℝ) R) :
    C.F (0,z)^2 = z^2-z^3/3 := by
  rw [C.correct.self_of_nhds z hz,zero_pow (by decide),Tilt.rise_cubic hK]

theorem j_eq (hK : 128 ≤ K) (hr : 1 < R) (hz : z ∈ Icc (-1:ℝ) R) :
    C.jv (0,z) = j z := by
  rw [(C.tangent hK hr).self_of_nhds z hz,zero_pow (by decide),Tilt.tangent,sqrt_zero,
    Tilt.fold_zero hK,Tilt.slope_zero hK,j]
  ring

end Chart
end KineticCanards.Variance
