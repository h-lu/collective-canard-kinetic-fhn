module
public import Solution.FoldIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The equal-height landing function. Both root uniqueness and the bound
L ≤ 2R remain valid down to arbitrarily small positive radii.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KineticCanards.Tilt

open scoped Classical in
def landing (K D R : ℝ) :=
  if h : ∃ l ∈ Ioo (0 : ℝ) 1, rise K D (-l) = rise K D R then h.choose else 0

variable {K D Rm R : ℝ}

namespace Shape

theorem increasing (hs : Shape K D Rm) (hK : 128 ≤ K) :
    StrictMonoOn (tangent K D) (Icc (-1 : ℝ) (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (tangent_continuous hK D).continuousOn
  intro z hz
  rw [(tangent_deriv hK D z).deriv]
  exact hs.convex _ (interior_subset hz)

theorem tangent_pos (hs : Shape K D Rm) (hK : 128 ≤ K) {z : ℝ}
    (hz : z ∈ Ioc 0 Rm) : 0 < tangent K D z := by
  rcases le_total (1/2) z with h | h
  · exact hs.positive _ ⟨h,hz.2⟩
  · rw [← hs.critical]
    exact hs.increasing hK (by norm_num) ⟨by linarith [hz.1], h⟩ hz.1

theorem tangent_neg (hs : Shape K D Rm) (hK : 128 ≤ K) {z : ℝ}
    (hz : z ∈ Ico (-1 : ℝ) 0) : tangent K D z < 0 := by
  rw [← hs.critical]
  exact hs.increasing hK ⟨hz.1, by linarith [hz.2]⟩ (by norm_num) hz.2

theorem rise_pos_mono (hs : Shape K D Rm) (hK : 128 ≤ K) :
    StrictMonoOn (rise K D) (Icc 0 Rm) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (rise_continuous hK D).continuousOn
  rw [interior_Icc]
  intro z hz
  rw [(rise_deriv hK D z).deriv]
  exact hs.tangent_pos hK (Ioo_subset_Ioc_self hz)

theorem rise_neg_anti (hs : Shape K D Rm) (hK : 128 ≤ K) :
    StrictAntiOn (rise K D) (Icc (-1 : ℝ) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (rise_continuous hK D).continuousOn
  rw [interior_Icc]
  intro z hz
  rw [(rise_deriv hK D z).deriv]
  exact hs.tangent_neg hK (Ioo_subset_Ico_self hz)

theorem landing_spec (hs : Shape K D Rm) (hK : 128 ≤ K) (hR : R ∈ Ioc 0 Rm) :
    landing K D R ∈ Ioo (0 : ℝ) 1 ∧
    ∀ l ∈ Ioo (0 : ℝ) 1, rise K D (-l) = rise K D R ↔ l = landing K D R := by
  have h₀ := hR.1.le.trans hR.2
  have hp := hs.rise_pos_mono hK (left_mem_Icc.mpr h₀) (Ioc_subset_Icc_self hR) hR.1
  have hl := (hs.rise_pos_mono hK).monotoneOn (Ioc_subset_Icc_self hR)
    (right_mem_Icc.mpr h₀) hR.2
  have hlt := hl.trans_lt hs.gap
  have ex : ∃ l ∈ Ioo (0 : ℝ) 1, rise K D (-l) = rise K D R := by
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (a := -1) (b := 0) (by norm_num)
      (rise_continuous hK D).continuousOn (mem_Icc.mpr ⟨hp.le, hlt.le⟩)
    have h₁ : z ≠ -1 := by rintro rfl; exact hlt.ne' he
    have h₂ : z ≠ 0 := by rintro rfl; exact hp.ne he
    refine ⟨-z, ⟨by linarith [lt_of_le_of_ne hz.2 h₂], by linarith [lt_of_le_of_ne hz.1 h₁.symm]⟩, ?_⟩
    rwa [neg_neg]
  have ht : landing K D R ∈ Ioo 0 1 ∧ rise K D (-landing K D R) = rise K D R := by
    rw [landing, dite_eq_left ex]
    exact ex.choose_spec
  refine ⟨ht.1, fun l h => ⟨?_, ?_⟩⟩
  · intro he
    apply neg_injective
    exact (hs.rise_neg_anti hK).injOn ⟨neg_le_neg h.2.le, neg_nonpos.mpr h.1.le⟩
      ⟨neg_le_neg ht.1.2.le, neg_nonpos.mpr ht.1.1.le⟩ (he.trans ht.2.symm)
  · rintro rfl
    exact ht.2

theorem landing_eq (hs : Shape K D Rm) (hK : 128 ≤ K) (hR : R ∈ Ioc 0 Rm) :
    rise K D (-landing K D R) = rise K D R := by
  obtain ⟨hl, he⟩ := hs.landing_spec hK hR
  exact (he _ hl).mpr rfl

theorem landing_mono (hs : Shape K D Rm) (hK : 128 ≤ K) :
    StrictMonoOn (landing K D) (Ioc 0 Rm) := by
  intro x hx y hy hxy
  have hx' := (hs.landing_spec hK hx).1
  have hy' := (hs.landing_spec hK hy).1
  have h := hs.rise_pos_mono hK (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) hxy
  rw [← hs.landing_eq hK hx, ← hs.landing_eq hK hy] at h
  by_contra! hn
  exact h.not_ge ((hs.rise_neg_anti hK).antitoneOn
    ⟨neg_le_neg hx'.2.le, neg_nonpos.mpr hx'.1.le⟩
    ⟨neg_le_neg hy'.2.le, neg_nonpos.mpr hy'.1.le⟩ (neg_le_neg hn))

/-- Compare the two heights without dividing by a small radius. -/
theorem doubled (hs : Shape K D Rm) (hK : 128 ≤ K) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1/2)) :
    rise K D r < rise K D (-2*r) := by
  let g := fun t => rise K D (-2*t) - rise K D t
  let g' := fun t => tangent K D (-2*t) * (-2) - tangent K D t
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    exact ((rise_deriv hK D _).comp t (hasDerivAt_const_mul (-2))).sub (rise_deriv hK D t)
  have hd' (t : ℝ) : HasDerivAt g'
      (bend K D (-2*t) * (-2) * (-2) - bend K D t) t := by
    exact (((tangent_deriv hK D _).comp t
      (hasDerivAt_const_mul (-2))).mul_const (-2)).sub (tangent_deriv hK D t)
  have hm : StrictMonoOn g' (Icc 0 (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hd' t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd' t).deriv]
    linarith [hs.comparison t (interior_subset ht)]
  have hmin : (0 : ℝ) ∈ Icc 0 (1/2) := by norm_num
  have hg : StrictMonoOn g (Icc 0 (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hd t).deriv]
    have h := hm hmin (Ioo_subset_Icc_self ht) ht.1
    simpa [g', hs.critical] using h
  have h := hg hmin (Ioc_subset_Icc_self hr) hr.1
  simpa [g, sub_pos] using h

theorem landing_lt (hs : Shape K D Rm) (hK : 128 ≤ K) (hR : R ∈ Ioc 0 Rm) :
    landing K D R < 2 * R := by
  have hl := (hs.landing_spec hK hR).1
  rcases le_total R (1/2) with h | h
  · have hp := hs.doubled hK ⟨hR.1,h⟩
    rw [← hs.landing_eq hK hR] at hp
    by_contra! hn
    exact hp.not_ge ((hs.rise_neg_anti hK).antitoneOn
      ⟨neg_le_neg hl.2.le, neg_nonpos.mpr hl.1.le⟩
      ⟨by linarith, by linarith [hR.1]⟩ (by linarith))
  · linarith [hl.2]

end Shape
end KineticCanards.Tilt
