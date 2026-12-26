module
public import Solution.RiseObservable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparison of the Poisson observable and the actual mean gap. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Rise
open Gibbs

theorem between_slope {f g : ℝ → ℝ} (hf : ∀ v, HasDerivAt f (g v) v) (p q : ℝ) :
    ∃ z, |z-q| ≤ |p-q| ∧ f p - f q = (p-q)*g z := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  rcases lt_trichotomy p q with h | h | h
  · obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun x _ => hf x)
    refine ⟨z,?_,?_⟩
    · rw [abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr h)]
      linarith [hz.1]
    · linarith [(eq_div_iff (sub_pos.mpr h).ne').mp he]
  · exact ⟨q,by simp,by simp [h]⟩
  · obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun x _ => hf x)
    refine ⟨z,?_,?_⟩
    · rw [abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr h)]
      linarith [hz.2]
    · linarith [(eq_div_iff (sub_pos.mpr h).ne').mp he]

variable {K D m w W : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (hw : w = Tilt.graph K D m)
include hK hd hw

theorem potential_lip : LipschitzWith 2 (potential K D m w) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  obtain ⟨z,_,he⟩ := between_slope (Φ_deriv hK hd m w) (p 0) (q 0)
  have hi := (coordinate_lipschitz 0).dist_le_mul p q
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at hi
  rw [Real.dist_eq,potential,potential,he,abs_mul,mul_comm]
  exact mul_le_mul ((U_bound hK hd m w hw _).trans (by norm_num)) hi (abs_nonneg _) (by positivity)

theorem level_lip (ν μ : Law) : |level K D m w ν - level K D m w μ| ≤ 2*W₂ ν μ := by
  simpa only [NNReal.coe_ofNat,level] using observable_bound (potential_lip hK hd hw) ν μ

theorem potential_residual (p q : Plane) (hb : |p 0-q 0| ≤ 2*W) :
    |(potential K D m w p-p 0) - (potential K D m w q-q 0)| ≤
      2*W*(102/100+2*W) + (-2*W)*U K D m w (q 0) := by
  obtain ⟨z,hz,he⟩ := between_slope (Φ_deriv hK hd m w) (p 0) (q 0)
  have hi : |U K D m w z-1| ≤ 102/100+2*W - U K D m w (q 0) := by
    have h₁ := abs_le.mp ((U_sub hK hd m w hw (q 0) z).trans (hz.trans hb))
    have h₂ := abs_le.mp (U_bound hK hd m w hw (q 0))
    exact abs_le.mpr ⟨by linarith [h₁.1],by linarith [h₁.2,h₂.2]⟩
  rw [potential,potential,show Φ K D m w (p 0)-p 0-(Φ K D m w (q 0)-q 0) =
    (p 0-q 0)*(U K D m w z-1) by linarith,abs_mul]
  linarith [mul_le_mul hb hi (abs_nonneg _) ((abs_nonneg _).trans hb)]

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {X Y : α → Plane} {ν μ : Law}

theorem level_compare (hx : MeasurePreserving X P ν.val) (hy : MeasurePreserving Y P μ.val)
    (hh : ∀ z, |X z 0 - Y z 0| ≤ 2*W) (hW : 0 ≤ W) (hs : W ≤ 1/256)
    (hu : 1 ≤ sensitivity K D m w μ) :
    |level K D m w ν - level K D m w μ - (x ν-x μ)| ≤ W/16 := by
  have hi (q : Law) : Integrable (fun p => potential K D m w p-p 0) q.val :=
    (potential_integrable hK hd hw q).sub (coordinate_integrable q 0)
  have he := compare_observable hx hy (hi ν) (hi μ) (U_mem hK hd hw μ)
    (fun z => potential_residual hK hd hw _ _ (hh z))
  rw [integral_sub (potential_integrable hK hd hw ν) (coordinate_integrable ν 0),
    integral_sub (potential_integrable hK hd hw μ) (coordinate_integrable μ 0)] at he
  unfold level x
  unfold sensitivity at hu
  rw [sub_sub_sub_comm]
  apply he.trans
  linarith [mul_le_mul_of_nonneg_left hs hW,mul_le_mul_of_nonneg_left hu hW]

end KineticCanards.Rise
