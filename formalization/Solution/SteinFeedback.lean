module
public import Solution.SteinBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The feedback measured by the gradient of the Poisson solution can
be computed by a change of the frozen input, without differentiating
the voltage law with respect to that input. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards.Gibbs

def sensitivity (K D m w : ℝ) (μ : Law) := ∫ p, U K D m w (p 0) ∂μ.val

variable {K D m w : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (hw : w = Tilt.graph K D m)
include hK hd hw

theorem U_mem (μ : Law) : Integrable (fun p : Plane => U K D m w (p 0)) μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  exact Integrable.of_bound (((U_smooth hK hd m w).continuous.comp
    (coordinate_lipschitz 0).continuous).aestronglyMeasurable) _
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (U_bound hK hd _ _ hw (p 0)))

theorem sensitivity_bound (μ ν : Law) :
    |sensitivity K D m w μ - sensitivity K D m w ν| ≤ W₂ μ ν := by
  have h := observable_bound ((U_lipschitz hK hd m w hw).comp (coordinate_lipschitz 0)) μ ν
  simpa only [one_mul,NNReal.coe_one] using! h

theorem weighted_U (n : ℝ) :
    Integrable (fun v => U K D m w v * weight K D n w v) :=
  (weight_integrable hK hd n w).bdd_mul (U_smooth hK hd m w).continuous.aestronglyMeasurable
    (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (U_bound hK hd m w hw v))

theorem response_ibp (n : ℝ) :
    (n-m) * ∫ v, U K D m w v ∂(voltage K D n w) = response K D n w - m := by
  let g := fun v => D * (U K D m w v * weight K D n w v)
  let g' := fun v => K * ((n-m) * (U K D m w v * weight K D n w v) +
    (m * weight K D n w v - v * weight K D n w v))
  have h (v : ℝ) : HasDerivAt g (g' v) v := by
    have hu := ((U_smooth hK hd m w).differentiable (by simp) v).hasDerivAt
    convert! (hu.mul (weight_deriv K D n w v)).const_mul D using 1
    have he := stein hK hd m w v
    have hf : force K n w v = force K m w v + K*(n-m) := by unfold force; ring
    unfold g'
    rw [hf]
    field_simp
    linarith [congrArg (fun x => x * weight K D n w v) he]
  have hi := weighted_U hK hd hw n
  have hj := (weight_integrable hK hd n w).const_mul m
  have hv : Integrable (fun v => v * weight K D n w v) := by simpa using weight_moment hK hd n w 1
  have hs : Integrable (fun v => m * weight K D n w v - v * weight K D n w v) := hj.sub hv
  have ht := (hi.const_mul (n-m)).add hs
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable h (ht.const_mul K) (hi.const_mul D)
  unfold g' at hz
  rw [integral_const_mul,integral_add (hi.const_mul _) hs,integral_sub hj hv,
    integral_const_mul,integral_const_mul] at hz
  have he := (mul_eq_zero.mp hz).resolve_left (by linarith)
  rw [response, voltage_integral hK hd,voltage_integral hK hd, ← mul_div_assoc,
    div_eq_iff (Z_pos hK hd n w).ne',sub_mul (_ / _),div_mul_cancel₀ _ (Z_pos hK hd n w).ne']
  unfold Z
  linarith

theorem changed_sensitivity (n : ℝ) (hζ : MemLp id 2 (Measure.dirac w)) :
    (n-m) * sensitivity K D m w (joint hK hd n hζ) = response K D n w - m := by
  rw [sensitivity,joint_integral hK hd n hζ _ (U_mem hK hd hw _),integral_dirac]
  · exact response_ibp hK hd hw n
  · exact (U_smooth hK hd m w).continuous.measurable.comp
      (coordinate_lipschitz 0).continuous.measurable

omit hw in
theorem sensitivity_ge {γ r : ℝ} (h : Regular .middle K D m γ r) :
    1 + γ ≤ sensitivity K D m (Tilt.graph K D m) (base hK hd m) := by
  let w₀ := Tilt.graph K D m
  have hζ : MemLp id 2 (Measure.dirac w₀) := memLp_dirac (by finiteness)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let n := m + min r (δ/2)
  have hn : m < n := lt_add_of_pos_right m (lt_min h.radius (half_pos hδ))
  have hnr : n ≤ m+r := by unfold n; linarith [min_le_left r (δ/2)]
  have he := response_secant hK hd h (l := m) (w := w₀) (by linarith [h.radius])
    hnr hn.le (by simpa [w₀] using h.radius.le)
  rw [(response_graph hK hd m w₀).mpr rfl,Side.orientation,one_mul] at he
  have hu : 1 + γ ≤ sensitivity K D m w₀ (joint hK hd n hζ) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    rw [changed_sensitivity hK hd (show w₀ = Tilt.graph K D m from rfl)]
    linarith
  have hb := (sensitivity_bound hK hd (show w₀ = Tilt.graph K D m from rfl)
    (joint hK hd n hζ) (base hK hd m)).trans (joint_le hK hd hζ n m)
  rw [abs_of_pos (sub_pos.mpr hn)] at hb
  have hd' : n-m ≤ δ/2 := by unfold n; linarith [min_le_right r (δ/2)]
  apply hu.trans
  linarith [(abs_le.mp hb).2]

end KineticCanards.Gibbs
