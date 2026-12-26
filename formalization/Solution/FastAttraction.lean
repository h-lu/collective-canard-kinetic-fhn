module
public import Solution.MeanTrap
import Mathlib.Tactic.Linarith

/-! Attraction on the left by nested constant-input comparison. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Fast
open Gibbs

variable {K D b a n c d R : ℝ} {hK : 128 ≤ K} {hd : 0 < D}
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)
    (H : Sync hK hd b a) (hf : Feedback .left K D ζ n c d)
    (hn : fixedMean K D n ζ) (hc : c ∈ Ioc 0 1)
include H hf hn hc

theorem Sync.converge {ν : ℝ → Law} (hν : FP K b a 0 D (Ici 0) ν)
    (hr : recovery (ν 0) = ζ) (hR : R ∈ Ioc 0 d)
    (hm : ∀ᶠ v in atTop, |x (ν v) - n| ≤ R) :
    Tendsto (fun t => W₂ (ν t) (joint hK hd n hζ)) atTop (𝓝 0) := by
  let y := 1-c/2
  have hy : 0 < y := by unfold y; linarith [hc.2]
  have hy' : y < 1 := by unfold y; linarith [hc.1]
  have hR' (k : ℕ) : y^k * R ∈ Ioc 0 d :=
    ⟨mul_pos (pow_pos hy _) hR.1,
      (mul_le_of_le_one_left hR.1.le (pow_le_one₀ hy.le hy'.le)).trans hR.2⟩
  have h (k : ℕ) : ∀ᶠ t in atTop, |x (ν t)-n| ≤ y^k * R := by
    induction k with
    | zero => simpa only [pow_zero,one_mul]
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact H.improve_left hζ hν hf hn hr hc.1 (hR' k) ih
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (div_pos hδ (show (0:ℝ) < 4 by norm_num)) hR.1) hy'
  have hk' := (lt_div_iff₀ hR.1).mp hk
  filter_upwards [H.late_dist hζ hν hr (hR' k).1.le (half_pos hδ) (h k)] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (w₂_nonneg _ _)]
  linarith

theorem Sync.attracting_left (hd' : 0 < d) :
    attracting K b a D (joint hK hd n hζ) := by
  intro δ hδ
  let R := min d (δ/6)
  have hR : R ∈ Ioc 0 d := ⟨lt_min hd' (by positivity),min_le_left _ _⟩
  have hr : 0 < min R (c*R/2) := lt_min hR.1 (half_pos (mul_pos hc.1 hR.1))
  refine ⟨_,hr,?_⟩
  intro ν hν hw h₀
  rw [joint_recovery] at hw
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h₀
  have hm := H.trap_mean hζ hν hf hn hR h₁ (by linarith)
  refine ⟨fun t ht => ?_, H.converge hζ hf hn hc hν hw hR
    (eventually_of_mem (Ici_mem_atTop (0:ℝ)) (fun t ht => (hm t ht).le))⟩
  have he := H.initial_dist hν hζ ht hR.1.le (m := n) (fun v hv => (hm v hv.1).le)
  have h₃ : R ≤ δ/6 := min_le_right _ _
  linarith

end KineticCanards.Fast
