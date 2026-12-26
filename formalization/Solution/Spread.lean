module
public import Solution.GibbsTransport
import Mathlib.Tactic.Linarith

/-! Root mean square errors in an almost optimal coupling of two joint laws. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace KineticCanards

theorem coupling_near (μ ν : Law) {r : ℝ} (hr : W₂ μ ν < r) :
    ∃ π ∈ couplings μ ν, rms π (fun p => p.1 - p.2) < r := by
  have he := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (w₂_nonneg _ _) hr)).mpr hr
  rw [w₂_enndist,wassersteinEDist,iInf_lt_iff] at he
  obtain ⟨⟨π,hπ⟩,hle⟩ := he
  change transportCost 2 π < _ at hle
  rw [transportCost] at hle
  simp only [eDist_eq_eNorm_sub] at hle
  have hm : AEStronglyMeasurable (fun p : Plane × Plane => p.1 - p.2) π :=
    (measurable_fst.sub measurable_snd).aestronglyMeasurable
  rw [eLpNorm_eNorm _ hm] at hle
  exact ⟨π,(coupling_iff _ _ _).mpr hπ,ENNReal.toReal_lt_of_lt_ofReal hle⟩

theorem recovery_map (μ : Law) : MeasurePreserving (fun p => p 1) μ.val (recovery μ) :=
  ⟨(coordinate_lipschitz 1).continuous.measurable,rfl⟩

theorem coupling_maps {μ ν : Law} {π : Measure (Plane × Plane)} (h : π ∈ couplings μ ν) :
    MeasurePreserving Prod.fst π μ.val ∧ MeasurePreserving Prod.snd π ν.val :=
  ⟨⟨measurable_fst,h.2.1⟩, ⟨measurable_snd,h.2.2⟩⟩

theorem spread_le {μ q : Law} {w : ℝ} (h : recovery q = Measure.dirac w) :
    spread (recovery μ) w ≤ W₂ μ q := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨π,hπ,hc⟩ := coupling_near μ q hr
  obtain ⟨hf,hg⟩ := coupling_maps hπ
  have hf' := (recovery_map μ).comp hf
  have hg' := (recovery_map q).comp hg
  have he : ∀ᵐ p ∂π, p.2 1 = w := by
    apply (ae_map_iff (p := fun x => x = w) hg'.aemeasurable
      (measurableSet_singleton w)).mp
    rw [hg'.map_eq,h]
    exact (ae_dirac_iff (measurableSet_singleton w)).mpr rfl
  have hX : MemLp (fun x => x - w) 2 (recovery μ) := by
    let : IsProbabilityMeasure _ := recovery_probability μ
    exact (recovery_memLp μ).sub (memLp_const w)
  have hY : MemLp (fun p => p.1 - p.2) 2 π :=
    (μ.property.2.comp_measurePreserving hf).sub (q.property.2.comp_measurePreserving hg)
  rw [spread,← rms_comp hX hf']
  apply le_trans _ hc.le
  apply ENNReal.toReal_mono hY.ne
  apply eLpNorm_mono_ae (hX.comp_measurePreserving hf').aestronglyMeasurable
  filter_upwards [he] with p hp
  change ‖p.1 1 - w‖ ≤ ‖p.1-p.2‖
  rw [← hp]
  exact (p.1-p.2).norm_apply_le 1

@[simp] theorem spread_dirac (v w : ℝ) : spread (Measure.dirac v) w = |v-w| := by
  rw [spread,rms,eLpNorm_dirac _ _ (by norm_num),← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs]

theorem spread_mean_le {μ q : Law} {w : ℝ} (h : recovery q = Measure.dirac w) :
    spread (Measure.dirac (y μ)) w ≤ W₂ μ q := by
  have he : y q = w := by rw [← recovery_mean,h,integral_dirac]
  rw [spread_dirac,← he]
  exact y_bound μ q

end KineticCanards
