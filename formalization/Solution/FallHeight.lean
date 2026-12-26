module
public import Solution.FallDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Logarithmic correction to the equal-height rule for a descending piece. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L n m η δ ι : ℝ}

namespace Fall
variable (P : Fall L n η) {Y Z : ℝ → ℝ}

variable (Q : Fall L m η)

def correction (Y : ℝ → ℝ) (t : ℝ) := P.G t/2 + P.constPart t/(2*speed Y t)

def err (n a b t : ℝ) := a*(t+logs n t)+b*weight n t
def density (n a b t : ℝ) := a*(1+logSlope n t)+b*slope n t

structure Height (H : ℝ → ℝ) : Prop where
  zero : H 0 = 0
  cont : ContinuousOn H seg
  deriv : ∀ t ∈ piece, HasDerivAt H (P.B t/2) t

theorem corr_deriv (h : P.Solution Y) {H : ℝ → ℝ} (hH : P.Height H) (ht : t ∈ piece) :
    HasDerivAt (speed Y - H) (P.correction Y t) t := by
  convert! (P.velocity_deriv h ht).sub (hH.deriv t ht) using 1
  unfold change correction linPart
  ring

theorem prim_bound {F : ℝ → ℝ} (hn : 0 < n) (hf : ContinuousOn F seg) (hi : F 0 = 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∃ v, HasDerivAt F v t ∧ |v| ≤ density n a b t)
    (ht : t ∈ seg) : |F t| ≤ err n a b t := by
  have hc : ContinuousOn (err n a b) seg := by
    have hl : Continuous (logs n) := by unfold logs; fun_prop (disch := intro x; positivity)
    have hw : Continuous (weight n) := by unfold weight; fun_prop
    unfold err
    fun_prop
  apply abs_compare hf hc (by simp [hi,err,logs,weight]) _ ht
  intro z hz i hi _
  obtain ⟨v,hv,hh⟩ := hd z hz
  refine ⟨_,_,hv,(((hasDerivAt_id' z).add (logSlope_deriv hn hz.1)).const_mul a).add
    ((weight_deriv hn hz.1).const_mul b),?_⟩
  apply (le_abs_self _).trans
  rw [abs_mul,hi,one_mul]
  exact hh

theorem log_cost (h : P.Solution Y) (ht : t ∈ piece) :
    n/(2*speed Y t) ≤ 8*L*logSlope n t := by
  have hh := P.prod_weight h (Ioc_subset_Icc_self ht)
  have hx := h.speed_pos ht
  have hw := weight_pos P.np ht.1
  have hn := P.np
  unfold logSlope
  field_simp
  linarith only [hh]

theorem log_common (g : Q.Solution Z) (H : P.Nearby Q δ ι) (ht : t ∈ piece) :
    n/(2*speed Z t) ≤ 8*L^2*logSlope n t := by
  have hh := P.common_weight Q H g (Ioc_subset_Icc_self ht)
  have hx := g.speed_pos ht
  have hw := weight_pos P.np ht.1
  have hn := P.np
  unfold logSlope
  field_simp
  linarith only [hh]

theorem const_bound (h : P.Solution Y) (ht : t ∈ piece) :
    |P.constPart t/(2*speed Y t)| ≤ 64*L*logSlope n t+8*L*η*slope n t := by
  have hs := Ioc_subset_Icc_self ht
  have he := P.hp
  have hp := mul_pos two_pos (h.speed_pos ht)
  rw [abs_div,abs_of_pos hp]
  have ha : |P.A t| ≤ 8*n := by rw [abs_of_nonneg (P.a t hs).1]; exact (P.a t hs).2
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ha (P.force t hs)))
    hp.le).trans ?_
  rw [add_div,mul_div_assoc,mul_assoc η n,mul_div_assoc η]
  linarith only [P.log_cost h ht,mul_le_mul_of_nonneg_left (P.scaled_lip h ht) he]

theorem corr_bound (h : P.Solution Y) (ht : t ∈ piece) :
    |P.correction Y t| ≤ density n (64*L) (8*L*η) t := by
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold density
  linarith only [P.regular t (Ioc_subset_Icc_self ht),P.const_bound h ht,P.lp]

theorem height_bound (h : P.Solution Y) {H : ℝ → ℝ} (hH : P.Height H)
    (ht : t ∈ seg) : |speed Y t-H t| ≤ err n (64*L) (8*L*η) t :=
  prim_bound P.np (h.speed_cont.sub hH.cont) (by simp [h.speed_zero,hH.zero])
    (fun z hz => ⟨_,P.corr_deriv h hH (Ioo_subset_Ioc_self hz),
      P.corr_bound h (Ioo_subset_Ioc_self hz)⟩) ht

end Fall
end KineticCanards.Speed
