module
public import Solution.SlowLimit
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform inclusion and the common hitting times for every allowed arc. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

theorem small_right {P : ℝ → Prop} {e : ℝ} (he : 0 < e) (h : ∀ᶠ ε in 𝓝[>] 0, P ε) :
    ∃ δ ∈ Ioc 0 e, ∀ ε ∈ Ioo 0 δ, P ε := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨min u e,⟨lt_min hu he,min_le_right _ _⟩,
    fun _ hx => hs (Ioo_subset_Ioo_right (min_le_left u e) hx)⟩

theorem radius_limit (M : ℝ) :
    Tendsto (fun ε : ℝ => M * ε ^ (1/6:ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/6)).continuousWithinAt
    (s := Ioi 0) (x := 0)
  simpa [Real.zero_rpow (by norm_num : (1/6:ℝ) ≠ 0)] using h.tendsto.const_mul M

theorem log_error_limit (C : ℝ) :
    Tendsto (fun ε : ℝ => C * ε * |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.abs.const_mul C
  simp only [zero_mul,abs_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [abs_mul,abs_of_pos (show 0 < ε from hε),mul_assoc]

namespace Family
variable {A : Family} {K b Rm Dmax a R ε d u v : ℝ} {side : Side}

theorem interiorArc.margin (h : A.interiorArc side a R u v d) (hd : 0 < d)
    (hl : 0 < A.g.L (A.g.star a) R) (hR : 0 < R) :
    -A.g.L (A.g.star a) R + d ≤ u ∧ v < R := by
  have h' := h.2
  cases side with
  | left =>
    change -A.g.L (A.g.star a) R + d ≤ u ∧ v ≤ -d at h'
    exact ⟨h'.1,by linarith⟩
  | middle =>
    change d ≤ u ∧ v ≤ R - d at h'
    exact ⟨by linarith,by linarith⟩

theorem main.all_arc_heights (hm : A.main K b Rm) (hw : Tilt.Window K b Dmax Rm)
    (hg : A.g = Tilt.geometry K b Dmax) (hK : 128 ≤ K) (hd : 0 < d) :
    ∀ᶠ ε in 𝓝[>] 0,
      ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), ∀ R ∈ Ioc 0 Rm, ∀ side : Side, ∀ u v : ℝ,
      A.interiorArc side a R u v d →
      R ∈ A.radii Rm ε ∧
      u ∈ Ioo ((A.cycle a ε R).z A.g 0) R ∧ v ∈ Ioo ((A.cycle a ε R).z A.g 0) R := by
  filter_upwards [Ioo_mem_nhdsGT hm.2.1,(radius_limit A.M₀).eventually (gt_mem_nhds hd),
    (log_error_limit A.C).eventually (gt_mem_nhds (sq_pos_of_pos hd))] with ε hε hr he
  intro a ha R hR side u v h
  obtain ⟨hs,_⟩ := hm.2.2.2.2.2.1.star_spec ha
  have hmax : A.g.dMax = Dmax := by rw [hg]; rfl
  rw [hmax] at hs
  have H := hw.shape _ hs
  have hl : A.g.L (A.g.star a) R = Tilt.landing K (A.g.star a) R := by rw [hg]; rfl
  have h₁ := (H.onSide_of_interiorArc hK hR hd hl h).2
  have h₂ : R ∈ A.radii Rm ε := ⟨(lt_trans hr h₁).le,hR.2⟩
  obtain ⟨hq,he'⟩ := hm.periodic_estimates ha hε h₂
  have h₃ := (h.margin hd (by rw [hl]; exact (H.landing_spec hK hR).1.1) hR.1)
  have hh : A.C * ε * |Real.log ε| / R < d := by
    apply (div_lt_iff₀ hR.1).mpr
    exact lt_trans he (by rw [sq]; exact mul_lt_mul_of_pos_left h₁ hd)
  have h₄ := abs_lt.mp (lt_of_le_of_lt he'.2.2 hh)
  have h₅ : (A.cycle a ε R).z A.g 0 < u := by
    rw [hq.z_zero]
    linarith [h₃.1,h₄.1]
  exact ⟨h₂,⟨h₅,h.1.trans h₃.2⟩,⟨h₅.trans h.1,h₃.2⟩⟩

end Family

theorem Cycle.periodic.passage_of_tracking {q : Cycle} {g : Geometry}
    {K b a ε R u v C : ℝ} {side : Side} (hq : q.periodic g K b a ε R) (huv : u < v)
    (hu : u ∈ Ioo (q.z g 0) R) (hv : v ∈ Ioo (q.z g 0) R) (hf : wellPosed K b a 0 q.D)
    (ht : ∀ t ∈ Icc 0 q.peak, q.z g t ∈ Icc u v →
      tracks side K b a ε q.D C (q.μ t) (recovery (q.μ t)) ∧
      tracks side K b a ε q.D C (q.μ t) (Measure.dirac (y (q.μ t)))) :
    q.passage g side K b a ε u v (q.entry g u) (q.entry g v) C := by
  obtain ⟨h₁,h₂⟩ := hq.entry_spec hu
  obtain ⟨h₃,h₄⟩ := hq.entry_spec hv
  refine ⟨h₁.1,hq.entry_mono hu hv huv,h₃.2,h₂,h₄,fastFlow_iff.mpr hf,fun t h => ?_⟩
  exact ht t ⟨h₁.1.le.trans h.1,h.2.trans h₃.2.le⟩ (hq.z_between hu hv h)

end KineticCanards
