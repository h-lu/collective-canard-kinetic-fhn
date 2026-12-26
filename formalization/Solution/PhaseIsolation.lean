module
public import Solution.RiseGrowth
import Mathlib.Tactic.Linarith

/-! Only a locally increasing segment of the phase is needed. A return
on the falling segment is excluded by forward uniqueness. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace KineticCanards.Cycle
variable {K b a ε R t : ℝ} {g : Geometry} {q : Cycle}
    (hq : q.periodic g K b a ε R)
include hq

theorem periodic.rise_isolated (hw : wellPosed K b a ε q.D) (ht : t ∈ Ioo 0 q.peak)
    (s : ℝ) (hs : s ∈ Icc 0 q.P) (he : q.μ s = q.μ t) : s = t := by
  have hr := hq.2.2.2.2.2.2.1
  have hf := hq.2.2.2.2.2.2.2
  have hp := hq.2.2.1
  have ht' := Ioo_subset_Icc_self ht
  rcases le_or_gt s q.peak with h | h
  · exact hr.injOn ⟨hs.1,h⟩ ht' (by rw [z,z,he])
  have hsp : s < q.P := lt_of_le_of_ne hs.2 (by
    rintro rfl
    have h₀ : q.μ q.P = q.μ 0 := by simpa using hp 0
    have hi := hr (left_mem_Icc.mpr hq.2.1.1.le) ht' ht.1
    rw [z,z,← he,h₀] at hi
    exact lt_irrefl _ hi)
  obtain ⟨ν,_,_,hu⟩ := hw (q.μ t)
  have h₁ := hu (fun r => q.μ (r+s)) (by simpa using he)
    (hq.2.2.2.1.restart TimeDomain.entire (subset_univ _))
  have h₂ := hu (fun r => q.μ (r+t)) (by simp)
    (hq.2.2.2.1.restart TimeDomain.entire (subset_univ _))
  let r := min (q.P-s) (q.peak-t)
  have h₀ : 0 < r := lt_min (sub_pos.mpr hsp) (sub_pos.mpr ht.2)
  have hs' : r+s ≤ q.P := le_sub_iff_add_le.mp (min_le_left _ _)
  have ht'' : r+t ≤ q.peak := le_sub_iff_add_le.mp (min_le_right _ _)
  have hz : q.μ (r+s) = q.μ (r+t) := (h₁ h₀.le).trans (h₂ h₀.le).symm
  have hx := hr ht' ⟨by linarith [ht.1],ht''⟩ (by linarith)
  have hy := hf ⟨h.le,hs.2⟩ ⟨by linarith,hs'⟩ (by linarith)
  rw [z,z,hz,he] at hy
  exact (not_lt_of_ge hy.le hx).elim

theorem periodic.localize (hw : wellPosed K b a ε q.D) (ht : t ∈ Ioo 0 q.peak)
    {H : ℝ → Prop} (h : ∀ᶠ s in 𝓝 t, H s) :
    ∃ δ > 0, ∀ ν : Law, W₂ ν (q.μ t) < δ → ∀ s ∈ Icc 0 q.P,
      q.distance ν = W₂ ν (q.μ s) → H s := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  let S := Icc 0 q.P \ ball t r
  have hc : IsCompact S := isCompact_Icc.diff isOpen_ball
  have hp : ∀ s ∈ S, 0 < W₂ (q.μ s) (q.μ t) := by
    intro s hs
    refine lt_of_le_of_ne (w₂_nonneg _ _) ?_
    intro he
    exact hs.2 (hq.rise_isolated hw ht s hs.1 (w₂_eq_zero.mp he.symm) ▸ mem_ball_self hr)
  have hcont : Continuous (fun s => W₂ (q.μ s) (q.μ t)) := by
    simp only [w₂_dist]
    exact hq.μ_continuous.dist continuous_const
  obtain ⟨d,hd,hmin⟩ := hc.exists_forall_le' hcont.continuousOn hp
  refine ⟨d/2,half_pos hd,fun ν hν s hs he => hh ?_⟩
  by_contra hn
  have h₁ := hmin s ⟨hs,hn⟩
  have h₂ := w₂_triangle (q.μ s) ν (q.μ t)
  rw [w₂_comm (q.μ s) ν,← he] at h₂
  linarith [q.distance_le ν ⟨ht.1.le,ht.2.le.trans hq.2.1.2.le⟩]

end KineticCanards.Cycle
