module
public import Solution.BranchSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict ordering of the mean oscillations also when the two radii
are arbitrarily close, and the estimate at the limiting landing. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

variable {B : Model} {L : ℝ}
namespace Slice
variable (H : Slice K b a ε d Rm c C M L B)
include H

theorem variation (hr : R ∈ band M Rm ε) (hs : S ∈ band M Rm ε) (hrs : R < S) :
    let D := B.diff K b a ε d R
    let E := B.diff K b a ε d S
    L*|D-E| + C*|√D-√E| ≤ (S-R)/4 := by
  intro D E
  have h := H.width hr hs hrs
  have ht := H.rightEnd.2
  have h₂ : S < 2 := hs.2.trans_lt ht
  have hp := hi_pos H.beta (right_pos H.high)
  have he := H.small.1
  have hg : 0 < 4*hi K b (right C)*ε*(S-R) :=
    mul_pos (by positivity) (sub_pos.mpr hrs)
  have hv := h.dist H.beta (right_pos H.high) he (H.in_diff hr).1 hrs h₂
  have hu := h.sigma H.beta (right_pos H.high) he (H.in_diff hs).1 (H.in_diff hr).2 hrs h₂
  have hw : |D-E| ≤ 4*hi K b (right C)*ε*d*(S-R) :=
    hv.trans (by linarith [mul_le_mul_of_nonneg_left (H.in_diff hr).2 hg.le])
  have hl := mul_le_mul_of_nonneg_left hw H.lip.le
  have hc := mul_le_mul_of_nonneg_left hu H.high.le
  have hh := mul_le_mul_of_nonneg_right H.threshold (sub_nonneg.mpr hrs.le)
  linarith

theorem osc_strict :
    StrictMonoOn (fun R => (B.select K b a ε d R).osc) (band M Rm ε) := by
  intro R hr S hs hrs
  let D := B.diff K b a ε d R
  let E := B.diff K b a ε d S
  have hd := H.in_slab hr
  have he := H.in_slab hs
  have hd' := Ioc_subset_Icc_self (H.in_diff hr)
  have he' := Ioc_subset_Icc_self (H.in_diff hs)
  have h₀ := (abs_le.mp (H.landing _ hd' _ he' _ (H.in_radius hs))).2
  have h₁ := (abs_le.mp (H.excursions.ampR _ hd R (H.in_broad hr) S (H.in_broad hs) hrs)).1
  have h₂ := (abs_le.mp (H.excursions.ampD _ hd _ he S (H.in_broad hs))).2
  have h₃ := (H.window.shape D hd').landing_mono H.coupling (H.in_radius hr) (H.in_radius hs) hrs
  have h₄ := H.variation hr hs hrs
  unfold Model.error at h₁ h₂
  change (B.cycle D R).osc < (B.cycle E S).osc
  linarith

theorem amplitude (hr : R ∈ band M Rm ε) :
    |(B.select K b a ε d R).osc - (R + Tilt.landing K (Tilt.inverse K b d a) R)| ≤
      Upper K b C L * ε * |Real.log ε| / R := by
  let D := B.diff K b a ε d R
  let s := Tilt.inverse K b d a
  have hd := H.in_slab hr
  have hs := H.location hr
  have ht := H.excursions.amp _ hd _ (H.in_broad hr)
  have h₁ : |Tilt.landing K D R - Tilt.landing K s R| ≤ L*(upper K b*ε) := by
    apply (H.landing _ (Ioc_subset_Icc_self (H.in_diff hr)) _ H.star _ (H.in_radius hr)).trans
    rw [abs_of_pos (sub_pos.mpr hs.strict)]
    exact mul_le_mul_of_nonneg_left hs.loc.2 H.lip.le
  have hR := H.in_radius hr
  have hp := H.lip
  have hv := H.small.1
  have hu := upper_pos H.recovery H.beta
  have h₂ : L*(upper K b*ε) ≤ 2*L*upper K b*ε*|Real.log ε| / R := by
    rw [le_div_iff₀ hR.1]
    linarith [mul_le_mul_of_nonneg_left (show R ≤ 2*|Real.log ε| by linarith [H.log,hR.2,H.rightEnd.2])
      (show 0 ≤ L*upper K b*ε by positivity)]
  rw [show (B.select K b a ε d R).osc - (R + Tilt.landing K s R) =
    B.error K D R + (Tilt.landing K D R - Tilt.landing K s R) by
      change (B.cycle D R).osc - _ = _
      unfold Model.error
      ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ht (h₁.trans h₂)).trans
  rw [← add_div,← add_mul,← add_mul]
  have h₃ : C+2*L*upper K b ≤ Upper K b C L :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  gcongr
  exact hR.1.le

end Slice
end KineticCanards.Branch
