module
public import Solution.FirstComparison
public import Solution.Recovery
import Mathlib.Tactic.Linarith

/-!
At a later start time one may couple exactly in recovery. No regularity
of conditional laws of the nonlinear evolution is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open Real (exp)
open scoped Topology
namespace KineticCanards.Fast
open Gibbs

theorem exponential_forget (u M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, exp (u-t) * M < δ := by
  have h : Tendsto (fun t => u-t) atTop atBot :=
    tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
  have he := (Real.tendsto_exp_atBot.comp h).mul_const M
  rw [zero_mul] at he
  exact he.eventually (gt_mem_nhds hδ)

variable {K D b a : ℝ} {hK : 128 ≤ K} {hd : 0 < D}
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)

theorem match_recovery (q : Law) (hq : recovery q = ζ) (n : ℝ) :
    ∃ Y : Plane × ℝ → Plane,
      MeasurePreserving Y (q.val.prod unit) (joint hK hd n hζ).val ∧
      ∀ z : Plane × ℝ, Y z 1 = z.1 1 := by
  let _ := q.property.1
  have hy : MeasurePreserving (fun p => p 1) q.val ζ := hq ▸ recovery_map q
  have hs : MeasurePreserving (sample K D n) (ζ.prod unit) (joint hK hd n hζ).val :=
    ⟨sample_measurable hK hd n,rfl⟩
  exact ⟨_,hs.comp (hy.prod (MeasurePreserving.id unit)),fun _ => rfl⟩

variable (H : Sync hK hd b a) {ν : ℝ → Law} (hν : FP K b a 0 D (Ici 0) ν)
    (hr : recovery (ν 0) = ζ)
include H hν hr hζ

theorem Sync.late_mean {σ n δ : ℝ} (hσ : |σ| = 1) (hδ : 0 < δ)
    (hm : ∀ᶠ v in atTop, σ * (x (ν v) - n) ≤ 0) :
    ∀ᶠ t in atTop, σ * (x (ν t) - average K D ζ n) < δ := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hm.and (eventually_ge_atTop 0))
  have h₀ := (hu u le_rfl).2
  have hq := (hν.recovery_eq (TimeDomain.forward 0) (mem_Ici.mpr le_rfl) (mem_Ici.mpr h₀)).trans hr
  let _ := (ν u).property.1
  obtain ⟨Y,hy,he⟩ := match_recovery (hK := hK) (hd := hd) hζ _ hq n
  let P := (ν u).val.prod unit
  have hx : MeasurePreserving Prod.fst P (ν u).val := measurePreserving_fst
  have hi : MemLp (fun z => z.1-Y z) 2 P :=
    ((ν u).property.2.comp_measurePreserving hx).sub
      ((joint hK hd n hζ).property.2.comp_measurePreserving hy)
  filter_upwards [eventually_ge_atTop u,
    exponential_forget u (rms P (fun z => ‖z.1-Y z‖)) hδ] with t ht ht'
  have hb (z : Plane × ℝ) : σ*(z.1 0-Y z 0) ≤ ‖z.1-Y z‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul]
    exact coordinate_dist _ _ _
  apply lt_of_le_of_lt (H.one_sided hν h₀ ht hx hy hi.norm
    (fun _ => norm_nonneg _) (c := 0) le_rfl (by intro z; simp [he]) hσ hb
    (fun v hv => (hu v hv.1).1))
  rwa [zero_add]

theorem Sync.late_dist {n A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hm : ∀ᶠ v in atTop, |x (ν v) - n| ≤ A) :
    ∀ᶠ t in atTop, W₂ (ν t) (joint hK hd n hζ) < 2*A + δ := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hm.and (eventually_ge_atTop 0))
  have h₀ := (hu u le_rfl).2
  have hq := (hν.recovery_eq (TimeDomain.forward 0) (mem_Ici.mpr le_rfl) (mem_Ici.mpr h₀)).trans hr
  let _ := (ν u).property.1
  obtain ⟨Y,hy,he⟩ := match_recovery (hK := hK) (hd := hd) hζ _ hq n
  let P := (ν u).val.prod unit
  have hx : MeasurePreserving Prod.fst P (ν u).val := measurePreserving_fst
  have hi : MemLp (fun z => z.1-Y z) 2 P :=
    ((ν u).property.2.comp_measurePreserving hx).sub
      ((joint hK hd n hζ).property.2.comp_measurePreserving hy)
  filter_upwards [eventually_ge_atTop u,
    exponential_forget u (rms P (fun z => ‖z.1-Y z‖)) hδ] with t ht ht'
  apply lt_of_le_of_lt (H.two_sided hν h₀ ht hx hy hi.norm
    (c := 0) le_rfl (by intro z; simp [he]) hA (fun z => coordinate_dist _ _ _)
    (fun v hv => (hu v hv.1).1))
  rw [mul_zero,zero_add]
  exact add_lt_add_right ht' _

end KineticCanards.Fast
