module

public import Solution.Response
public import Solution.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Local slope estimates for the mean map. Far from the prescribed recovery
value only the global displacement estimate is used. In particular the
recovery marginal need not be supported in a compact set.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

def Side.orientation : Side → ℝ
  | .left => -1
  | .middle => 1

@[simp] theorem Side.abs_orientation (s : Side) : |s.orientation| = 1 := by
  cases s <;> simp [orientation]

namespace Gibbs
open Tilt

structure Regular (s : Side) (K D m γ r : ℝ) : Prop where
  pos : 0 < γ
  small : γ ≤ 1/2
  radius : 0 < r
  slope_bound : ∀ x ∈ Icc (m - 3*r) (m + 3*r),
    2 * K * γ ≤ s.orientation * slope K (Real.sqrt D,x)

variable {s : Side} {K D m γ r : ℝ} (hK : 128 ≤ K) (hd : 0 < D)

theorem Regular.secant (h : Regular s K D m γ r) (hK : 128 ≤ K) {x y : ℝ}
    (hx : m - 3*r ≤ x) (hy : y ≤ m + 3*r) (hxy : x ≤ y) :
    2*K*γ * (y - x) ≤ s.orientation * (graph K D y - graph K D x) := by
  let F := fun z => s.orientation * graph K D z - 2*K*γ * z
  have hf (z : ℝ) : HasDerivAt F (s.orientation * slope K (Real.sqrt D,z) - 2*K*γ) z := by
    simpa only [mul_one] using! ((graph_deriv hK D z).const_mul s.orientation).sub
      ((hasDerivAt_id' z).const_mul (2*K*γ))
  have hdiff : Differentiable ℝ F := fun z => (hf z).differentiableAt
  have hm : MonotoneOn F (Icc (m-3*r) (m+3*r)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro z hz
    rw [(hf z).deriv]
    exact sub_nonneg.mpr (h.slope_bound z (interior_subset hz))
  have H := hm ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy
  unfold F at H
  linarith

theorem sign_algebra (hK : 128 ≤ K) (hγ : 0 < γ) (hγ' : γ ≤ 1/2)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 2*K*γ * q ≤ s.orientation * K * (q-p)) :
    γ * p ≤ s.orientation * (q-p) := by
  have hk : 0 < K := by linarith
  have H : 2*γ*q ≤ s.orientation * (q-p) := by
    apply le_of_mul_le_mul_left _ hk
    linarith
  cases s <;> simp only [Side.orientation,one_mul,neg_mul] at H ⊢
  · by_cases he : p ≤ 2*q
    · nlinarith
    · nlinarith
  · have hpq : p ≤ q := by nlinarith
    nlinarith

include hK hd

theorem response_in {n w : ℝ}
    (hn : n ∈ Icc (m-r) (m+r)) (hw : |w - graph K D m| ≤ r) :
    response K D n w ∈ Icc (m-3*r) (m+3*r) := by
  have hn' : |n-m| ≤ r := abs_le.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩
  have hb := response_bound hK hd n w m (graph K D m)
  rw [(response_graph hK hd _ _).mpr rfl,abs_le] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

theorem response_secant (h : Regular s K D m γ r) {l u w : ℝ}
    (hl : m-r ≤ l) (hu : u ≤ m+r) (hlu : l ≤ u)
    (hw : |w - graph K D m| ≤ r) :
    γ * (u-l) ≤ s.orientation * (response K D u w - response K D l w - (u-l)) := by
  have hx := response_in hK hd (m := m) ⟨hl,hlu.trans hu⟩ hw
  have hy := response_in hK hd (m := m) ⟨hl.trans hlu,hu⟩ hw
  have hxy := response_mono hK hd (sub_le_sub (mul_le_mul_of_nonneg_left hlu
    (by linarith : 0 ≤ K)) (le_refl w))
  have hsec := h.secant hK hx.1 hy.2 hxy
  apply sign_algebra hK h.pos h.small (sub_nonneg.mpr hlu) (sub_nonneg.mpr hxy)
  have he : graph K D (response K D u w) - graph K D (response K D l w) =
      K * (response K D u w - response K D l w - (u-l)) := by
    linarith [forcing hK hd u w,forcing hK hd l w]
  rw [he,← mul_assoc] at hsec
  exact hsec

theorem response_secant_global (h : Regular s K D m γ r) {l u : ℝ}
    (hl : m-r ≤ l) (hu : u ≤ m+r) (hlu : l ≤ u) (w : ℝ) :
    (γ - 2/r * |w - graph K D m|) * (u-l) ≤
      s.orientation * (response K D u w - response K D l w - (u-l)) := by
  by_cases hw : |w - graph K D m| ≤ r
  · apply le_trans _ (response_secant hK hd h hl hu hlu hw)
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hlu)
    exact sub_le_self _ (mul_nonneg (div_nonneg (by norm_num) h.radius.le) (abs_nonneg _))
  have ha : γ - 2/r * |w - graph K D m| ≤ -1 := by
    rw [div_mul_eq_mul_div]
    have H : 2 ≤ 2 * |w - graph K D m| / r := by
      rw [le_div_iff₀ h.radius]
      linarith
    linarith [h.small]
  apply (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hlu)).trans
  have hx := response_mono hK hd (sub_le_sub (mul_le_mul_of_nonneg_left hlu
    (by linarith : 0 ≤ K)) (le_refl w))
  have hy := response_bound hK hd u w l w
  rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr hlu),
    sub_self,abs_zero] at hy
  cases s <;> simp only [Side.orientation] <;> linarith

end Gibbs
end KineticCanards
