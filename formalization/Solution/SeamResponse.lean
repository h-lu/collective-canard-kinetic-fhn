module
public import Solution.SeamBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Response to a unit perturbation of the drift, with an explicit nonzero terminal lower bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

namespace Seam
variable {L J H M A B δ : ℝ} {D E F G Y Z : ℝ → ℝ}

structure Response (a : ℝ) (D Y : ℝ → ℝ) : Prop where
  zero : Y a = 0
  cont : ContinuousOn Y (Icc a 1)
  deriv : ∀ t ∈ Ioo a 1, HasDerivAt Y (1-D t*Y t) t

theorem response_exists (ha : a ≤ 1) (hd : ContinuousOn D (Icc a 1)) :
    ∃ Y, Response a D Y := by
  let d (t : ℝ) := D (projIcc a 1 ha t)
  have h : Continuous d := hd.domRestrict.comp continuous_projIcc
  let X (t : ℝ) := exp (integralPath d t)
  have hx : Continuous X := continuous_exp.comp (integral_cont h)
  have hp (t : ℝ) : 0 < X t := exp_pos _
  let F := integralPath X
  refine ⟨fun t => (F t-F a)/X t,by simp,
    ((integral_cont hx).sub continuous_const).continuousOn.div hx.continuousOn
      (fun t _ => (hp _).ne'),fun t ht => ?_⟩
  have he : d t = D t := by simp [d,projIcc_of_mem ha (Ioo_subset_Icc_self ht)]
  have hu : HasDerivAt X (X t*D t) t := he ▸ (integral_deriv h t).exp
  convert! ((integral_deriv hx t).sub_const (F a)).div hu (hp t).ne' using 1
  have := hp t
  change 1-D t*((F t-F a)/X t) = (X t*X t-(F t-F a)*(X t*D t))/X t^2
  field_simp

namespace Response
variable (S : Window a c N) (h : Response a D Y)
include h

theorem nn (hD : ∀ t ∈ Ioo a 1, 0 ≤ D t) (ht : t ∈ Icc a 1) : 0 ≤ Y t := by
  apply compare (F := fun _ => (0:ℝ)) continuousOn_const h.cont h.zero.ge _ ht
  intro z hz hy
  exact ⟨_,_,hasDerivAt_const _ _,h.deriv _ hz,
    by linarith [mul_nonpos_of_nonneg_of_nonpos (hD z hz) hy.le]⟩

include S

theorem upper (hD : ∀ t ∈ Ioo a 1, c*drag N t ≤ D t) (ht : t ∈ Icc a 1) :
    |Y t| ≤ 4/c*kernel N t := by
  have hh := S.estimate (J := 0) (A := 1) (B := 0) le_rfl zero_le_one le_rfl h.cont
    (by simp [h.zero]) (fun z hz => ⟨_,_,h.deriv _ hz,hD z hz,by simp⟩) ht
  simpa only [envelope,zero_mul,one_mul,zero_add,add_zero] using hh

theorem lower (hL : 0 < L) (hD : ∀ t ∈ Ioo a 1, D t ∈ Icc 0 (L*drag N t)) :
    (1/√N)/(1+L) ≤ Y 1 := by
  let p := 1-1/√N
  have hn := S.np
  have hs := S.sp
  have ha : a ≤ p := by unfold p; linarith [S.room]
  have hp : p ≤ 1 := sub_le_self _ (by positivity)
  have h₁ : 0 < 1+L := by positivity
  have h₀ : (1/√N)/(1+L) = (1-p)/(1+L) := by unfold p; ring
  rw [h₀]
  apply compare (F := fun z => (z-p)/(1+L)) (by fun_prop)
    (h.cont.mono (Icc_subset_Icc_left ha)) _ _ (right_mem_Icc.mpr hp)
  · simpa using h.nn (fun z hz => (hD z hz).1) (show p ∈ Icc a 1 from ⟨ha,hp⟩)
  intro z hz hy
  have hz' : z ∈ Ioo a 1 := ⟨ha.trans_lt hz.1,hz.2⟩
  obtain ⟨hl,hu⟩ := hD z hz'
  refine ⟨_,_,((hasDerivAt_id' z).sub_const p).div_const _,h.deriv _ hz',?_⟩
  have hk : drag N z ≤ √N := by
    have hi : 1-z ≤ 1/√N := by unfold p at hz; linarith [hz.1]
    have he := mul_le_mul_of_nonneg_left hi hn.le
    exact he.trans_eq (by rw [mul_one_div,div_eq_iff hs.ne',← sq,sq_sqrt hn.le])
  have hv : (z-p)/(1+L) ≤ (1/√N)/(1+L) :=
    div_le_div_of_nonneg_right (by unfold p; linarith [hz.2]) h₁.le
  have hg := mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left hk hL.le))
    (hy.le.trans hv) (h.nn (fun t ht => (hD t ht).1) (Ioo_subset_Icc_self hz')) (by positivity)
  refine le_sub_comm.mp ?_
  exact hg.trans_eq (by field_simp; ring)

end Response
end Seam
end KineticCanards.Speed
