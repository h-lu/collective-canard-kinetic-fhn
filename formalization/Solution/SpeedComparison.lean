module
public import Solution.MatchingJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar barriers allowing a singular derivative at the initial endpoint. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {F G : ℝ → ℝ}

theorem upper (hc : ContinuousOn F (Icc a b)) (h₀ : F a ≤ 0)
    (hd : ∀ t ∈ Ioo a b, 0 < F t → ∃ v, HasDerivAt F v t ∧ v ≤ 0)
    (ht : t ∈ Icc a b) : F t ≤ 0 := by
  by_contra! h
  have hs := (isCompact_Icc (a := a) (b := t)).of_isClosed_subset
    ((hc.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := 0))) inter_subset_left
  obtain ⟨x,⟨hx,hfx⟩,hm⟩ := hs.exists_isMaxOn
    ⟨a,⟨left_mem_Icc.mpr ht.1,h₀⟩⟩ continuousOn_id
  have hh (y : ℝ) (hy : y ∈ Ioo x t) : ∃ v, HasDerivAt F v y ∧ v ≤ 0 := by
    apply hd y ⟨hx.1.trans_lt hy.1,hy.2.trans_le ht.2⟩
    by_contra! hn
    exact hy.1.not_ge (hm (a := y) ⟨⟨hx.1.trans hy.1.le,hy.2.le⟩,hn⟩)
  have ha : AntitoneOn F (Icc x t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (hc.mono (Icc_subset_Icc hx.1 ht.2))
    · rw [interior_Icc]
      exact fun y hy => (hh y hy).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro y hy
    obtain ⟨v,hv,hv'⟩ := hh y hy
    rwa [hv.deriv]
  exact h.not_ge ((ha (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hx.2).trans hfx)

theorem compare (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (h₀ : F a ≤ G a)
    (hd : ∀ t ∈ Ioo a b, G t < F t → ∃ v w, HasDerivAt F v t ∧ HasDerivAt G w t ∧ v ≤ w)
    (ht : t ∈ Icc a b) : F t ≤ G t := by
  refine sub_nonpos.mp (upper (F := F-G) (hf.sub hg) (sub_nonpos.mpr h₀) ?_ ht)
  intro z hz h
  obtain ⟨v,w,hv,hw,he⟩ := hd z hz (sub_pos.mp h)
  exact ⟨_,hv.sub hw,sub_nonpos.mpr he⟩

theorem abs_compare (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (h₀ : |F a| ≤ G a)
    (hd : ∀ t ∈ Ioo a b, ∀ i : ℝ, |i| = 1 → G t < i*F t →
      ∃ v w, HasDerivAt F v t ∧ HasDerivAt G w t ∧ i*v ≤ w) (ht : t ∈ Icc a b) :
    |F t| ≤ G t := by
  have hh (i : ℝ) (hi : |i| = 1) : i*F t ≤ G t := by
    refine compare (continuousOn_const.mul hf) hg
      ((le_abs_self _).trans (by rwa [Pi.mul_apply,abs_mul,hi,one_mul])) ?_ ht
    intro z hz h
    obtain ⟨v,w,hv,hw,he⟩ := hd z hz i hi h
    exact ⟨_,_,hv.const_mul _,hw,he⟩
  exact abs_le.mpr ⟨by linarith [hh (-1) (by norm_num)],by simpa using hh 1 (by norm_num)⟩

theorem same (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (h₀ : F a = G a)
    (hd : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt F v t ∧ HasDerivAt G v t) : EqOn F G (Icc a b) := by
  intro t ht
  apply le_antisymm (compare hf hg h₀.le _ ht) (compare hg hf h₀.ge _ ht)
  · intro z hz _
    obtain ⟨v,hv,hw⟩ := hd z hz
    exact ⟨_,_,hv,hw,le_rfl⟩
  · intro z hz _
    obtain ⟨v,hv,hw⟩ := hd z hz
    exact ⟨_,_,hw,hv,le_rfl⟩

end KineticCanards.Speed
