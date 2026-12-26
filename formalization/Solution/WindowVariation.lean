module
public import Solution.OrbitGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fast-window estimates from the diameter and the recovery equation.
A zero of the recovery derivative exists by periodicity. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards
open Gibbs Rise

namespace Cycle.periodic
variable {K b a ε R t s B c : ℝ} {g : Geometry} {q : Cycle}
    (hq : q.periodic g K b a ε R) (hε : 0 < ε) (hd : q.diameterBounds c B R)
include hq hε hd

theorem drift_bound (ht : t ∈ Icc 0 q.P) :
    |x (q.μ t)+a-b*y (q.μ t)| ≤ (1+|b|)*B*R := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun s => y (q.μ s))
    (fun s => ε*(x (q.μ s)+a-b*y (q.μ s))) hq.period_pos
    hq.y_continuous.continuousOn (fun s _ => hq.hasDerivAt_y s)
  rw [show q.μ q.P = q.μ 0 by simpa using hq.2.2.1 0,sub_self,zero_div] at he
  have hz := (mul_eq_zero.mp he).resolve_left hε.ne'
  have hD := hd.1 t ht s (Ioo_subset_Icc_self hs)
  rw [show x (q.μ t)+a-b*y (q.μ t) = x (q.μ t)-x (q.μ s)-b*(y (q.μ t)-y (q.μ s))
    by linarith]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [(x_bound _ _).trans hD,mul_le_mul_of_nonneg_left ((y_bound _ _).trans hD) (abs_nonneg b)]

theorem variation (hs : 0 ≤ s) (ht : t ≤ q.P) (hst : s ≤ t) :
    |y (q.μ t)-y (q.μ s)| ≤ ε*((1+|b|)*B*R)*(t-s) := by
  rcases hst.eq_or_lt with he | h
  · simp [he]
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun s => y (q.μ s))
    (fun s => ε*(x (q.μ s)+a-b*y (q.μ s))) h
    hq.y_continuous.continuousOn (fun s _ => hq.hasDerivAt_y s)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he,abs_mul,abs_mul,abs_of_pos hε,
    abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hq.drift_bound hε hd ⟨hs.trans hr.1.le,hr.2.le.trans ht⟩) hε.le) (sub_nonneg.mpr hst)
end Cycle.periodic

namespace Rise
variable {K D γ r l u v B : ℝ} {μ ν : Law} {hK : 128 ≤ K} {hd : 0 < D}

theorem base_bound (hK : 128 ≤ K) (hd : 0 < D) (u v : ℝ) :
    W₂ (base hK hd u) (base hK hd v) ≤
      2*|u-v| + 2*|Tilt.graph K D u-Tilt.graph K D v| := by
  have hh := joint_dirac_le hK hd (ζ := Measure.dirac (Tilt.graph K D u))
    (memLp_dirac (by finiteness)) u v (Tilt.graph K D v)
  rw [spread_dirac] at hh
  exact hh

theorem arc_secant (hK : 128 ≤ K) (huv : u ≤ v)
    (hr : ∀ x ∈ Icc u v, Regular .middle K D x γ r) :
    γ*|u-v| ≤ |Tilt.graph K D u-Tilt.graph K D v| := by
  rcases huv.eq_or_lt with he | h
  · simp [he]
  have hc := continuous_iff_continuousAt.mpr fun t => (Tilt.graph_deriv hK D t).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (Tilt.graph K D)
    (fun t => Tilt.slope K (sqrt D,t)) h hc.continuousOn (fun t _ => Tilt.graph_deriv hK D t)
  have hh := hr s (Ioo_subset_Icc_self hs)
  have hi := hh.slope_bound s ⟨by linarith [hh.radius],by linarith [hh.radius]⟩
  rw [Side.orientation,one_mul] at hi
  have hg : γ ≤ Tilt.slope K (sqrt D,s) := by nlinarith [hh.pos]
  rw [he] at hg
  rw [abs_of_neg (sub_neg.mpr h),abs_sub_comm]
  linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hg,le_abs_self (Tilt.graph K D v-Tilt.graph K D u)]

theorem graph_y (hK : 128 ≤ K) (hd : 0 < D) (μ : Law) :
    |y μ-Tilt.graph K D (x μ)| ≤ W₂ μ (base hK hd (x μ)) := by
  simpa only [spread_dirac] using spread_mean_le (μ := μ) (base_recovery hK hd (x μ))

theorem window_bound (hμ : W₂ μ (base hK hd (x μ)) ≤ B)
    (hν : W₂ ν (base hK hd (x ν)) ≤ B) (hxy : x μ ≤ x ν)
    (hr : ∀ z ∈ Icc (x μ) (x ν), Regular .middle K D z γ r)
    (hy : |y ν-y μ| ≤ l) :
    W₂ μ (base hK hd (x ν)) ≤ B + 2*((2*B+l)/γ) + 2*(2*B+l) := by
  have hi := (graph_y hK hd μ).trans hμ
  have hj := (graph_y hK hd ν).trans hν
  have hb : |Tilt.graph K D (x μ)-Tilt.graph K D (x ν)| ≤ 2*B+l := by
    rw [abs_le] at hi hj hy ⊢
    constructor <;> linarith [hi.1,hi.2,hj.1,hj.2,hy.1,hy.2]
  have hg := (hr (x μ) (left_mem_Icc.mpr hxy)).pos
  have hx := (le_div_iff₀' hg).mpr ((arc_secant hK hxy hr).trans hb)
  apply (w₂_triangle _ (base hK hd (x μ)) _).trans
  linarith [base_bound hK hd (x μ) (x ν)]

end Rise
end KineticCanards
