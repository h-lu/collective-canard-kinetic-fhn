module
public import Solution.Shift
import Mathlib.Tactic.Linarith

/-! Compact orbits and the phase convention in the challenge. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

theorem branchContinuous_of_joint {J : Set ℝ} {B : ℝ → Cycle}
    (hJ : IsCompact J) (hP : ContinuousOn (fun R => (B R).P) J)
    (hD : ContinuousOn (fun R => (B R).D) J)
    (hμ : ContinuousOn (fun p : ℝ × ℝ => asP2 ((B p.1).μ (p.2 * (B p.1).P)))
      (J ×ˢ Icc (0:ℝ) 1)) : branchContinuous B J := by
  refine ⟨hP,hD,fun R hR d hd => ?_⟩
  obtain ⟨r,hr,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((hJ.prod isCompact_Icc).uniformContinuousOn_of_continuous hμ) d hd
  refine ⟨r,hr,fun S hS hdist θ hθ => ?_⟩
  rw [w₂_dist]
  exact H (S,θ) ⟨hS,hθ⟩ (R,θ) ⟨hR,hθ⟩ (by simpa [Prod.dist_eq, Real.dist_eq, hr] using hdist)

namespace Cycle

theorem distance_le (q : Cycle) (ν : Law) {t : ℝ} (ht : t ∈ Icc 0 q.P) :
    q.distance ν ≤ W₂ ν (q.μ t) := by
  apply csInf_le _ (mem_image_of_mem _ ht)
  exact ⟨0, forall_mem_image.mpr fun _ _ => w₂_nonneg _ _⟩

theorem distance_shift_le (q : Cycle) {t h : ℝ} (ht : t ∈ Icc 0 q.P) (hh : 0 ≤ h) :
    q.distance (shifted h (q.μ t)) ≤ h := by
  simpa [w₂_shifted, abs_of_nonneg hh] using q.distance_le (shifted h (q.μ t)) ht

/- A single choice of entry time used in all estimates on a rise. -/
open scoped Classical in
def entry (q : Cycle) (g : Geometry) (u : ℝ) :=
  if h : ∃ t ∈ Ioo 0 q.peak, q.z g t = u then h.choose else 0

namespace periodic

variable {q : Cycle} {g : Geometry} {K b a ε R : ℝ} (hq : q.periodic g K b a ε R)
include hq

theorem period_pos : 0 < q.P := hq.2.1.1.trans hq.2.1.2

theorem μ_continuous : Continuous (asP2 ∘ q.μ) :=
  continuousOn_univ.mp (lawContinuous_iff.mp hq.2.2.2.1.1)

theorem x_continuous : Continuous (fun t => x (q.μ t)) :=
  continuousOn_univ.mp hq.2.2.2.1.1.meanX

theorem y_continuous : Continuous (fun t => y (q.μ t)) :=
  continuousOn_univ.mp hq.2.2.2.1.1.meanY

theorem z_continuous : Continuous (q.z g) := hq.x_continuous.sub continuous_const

theorem min_phase (ν : Law) :
    ∃ t ∈ Icc 0 q.P, q.distance ν = W₂ ν (q.μ t) := by
  apply isCompact_Icc.exists_sInf_image_eq (nonempty_Icc.mpr hq.period_pos.le)
  simp only [w₂_dist]
  exact (continuous_const.dist hq.μ_continuous).continuousOn

theorem distance_nonneg (ν : Law) : 0 ≤ q.distance ν := by
  obtain ⟨_,_,he⟩ := hq.min_phase ν
  exact he.symm ▸ w₂_nonneg _ _

theorem distance_pos_iff (ν : Law) :
    0 < q.distance ν ↔ ∀ t ∈ Icc 0 q.P, ν ≠ q.μ t := by
  constructor
  · rintro h t ht rfl
    exact h.not_ge ((q.distance_le _ ht).trans_eq (w₂_self _))
  · intro h
    obtain ⟨t,ht,he⟩ := hq.min_phase ν
    rw [he]
    exact lt_of_le_of_ne (w₂_nonneg _ _) (Ne.symm (mt w₂_eq_zero.mp (h t ht)))

theorem distance_lipschitz (ν σ : Law) : |q.distance ν - q.distance σ| ≤ W₂ ν σ := by
  obtain ⟨s,hs,es⟩ := hq.min_phase ν
  obtain ⟨t,ht,et⟩ := hq.min_phase σ
  have H := (q.distance_le ν ht).trans (w₂_triangle _ σ _)
  have G := (q.distance_le σ hs).trans (w₂_triangle _ ν _)
  rw [w₂_comm σ ν] at G
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem z_zero : q.z g 0 = R - q.osc := by
  rw [← hq.2.2.2.2.2.1, z, z, osc]
  ring

theorem osc_pos : 0 < q.osc := by
  have ht := hq.2.1.1
  have h := hq.2.2.2.2.2.2.1 (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  rw [hq.z_zero, hq.2.2.2.2.2.1] at h
  linarith

theorem lower_diameter {c : ℝ} (h : c * R ≤ q.osc) :
    ∃ s ∈ Icc 0 q.P, ∃ t ∈ Icc 0 q.P, c * R ≤ W₂ (q.μ s) (q.μ t) :=
  ⟨q.peak, Ioo_subset_Icc_self hq.2.1, 0, left_mem_Icc.mpr hq.period_pos.le,
   h.trans ((le_abs_self _).trans (x_bound _ _))⟩

theorem entry_spec {u : ℝ} (hu : u ∈ Ioo (q.z g 0) R) :
    q.entry g u ∈ Ioo 0 q.peak ∧ q.z g (q.entry g u) = u := by
  have he : ∃ t ∈ Ioo 0 q.peak, q.z g t = u :=
    intermediate_value_Ioo hq.2.1.1.le hq.z_continuous.continuousOn
      (by rwa [hq.2.2.2.2.2.1])
  rw [entry, dite_eq_left he]
  exact he.choose_spec

theorem entry_unique {u t : ℝ} (hu : u ∈ Ioo (q.z g 0) R)
    (ht : t ∈ Icc 0 q.peak) (he : q.z g t = u) : t = q.entry g u :=
  hq.2.2.2.2.2.2.1.injOn ht (Ioo_subset_Icc_self (hq.entry_spec hu).1)
    (he.trans (hq.entry_spec hu).2.symm)

theorem entry_mono : StrictMonoOn (q.entry g) (Ioo (q.z g 0) R) := by
  intro u hu v hv huv
  obtain ⟨hut,he⟩ := hq.entry_spec hu
  obtain ⟨hvt,hf⟩ := hq.entry_spec hv
  exact (hq.2.2.2.2.2.2.1.lt_iff_lt (Ioo_subset_Icc_self hut) (Ioo_subset_Icc_self hvt)).mp
    (by rwa [he,hf])

theorem z_between {u v t : ℝ} (hu : u ∈ Ioo (q.z g 0) R)
    (hv : v ∈ Ioo (q.z g 0) R) (ht : t ∈ Icc (q.entry g u) (q.entry g v)) :
    q.z g t ∈ Icc u v := by
  obtain ⟨hut,he⟩ := hq.entry_spec hu
  obtain ⟨hvt,hf⟩ := hq.entry_spec hv
  have hi := hq.2.2.2.2.2.2.1.monotoneOn
  have h : t ∈ Icc 0 q.peak := ⟨hut.1.le.trans ht.1,ht.2.trans hvt.2.le⟩
  exact ⟨he.symm.trans_le (hi (Ioo_subset_Icc_self hut) h ht.1),
    (hi h (Ioo_subset_Icc_self hvt) ht.2).trans_eq hf⟩

end periodic
end Cycle
end KineticCanards
