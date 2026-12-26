module
public import Solution.FastSync
import Mathlib.Tactic.Linarith

/-! Uniform-in-time comparison with a nearby input, using an initial
coupling in the full plane. Equality of recovery marginals is unnecessary. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Fast
open Gibbs

theorem coordinate_dist (p q : Plane) (i : Fin 2) : |p i - q i| ≤ ‖p-q‖ := by
  rw [← Real.norm_eq_abs]
  exact (p-q).norm_apply_le i

theorem ordered_bound {K D m n σ : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
    (hσ : |σ| = 1) (ho : σ*(m-n) ≤ 0) (p q : Plane) :
    σ*(p 0 - recalibrate K D m n q 0) ≤ ‖p-q‖ := by
  have hb := abs_le.mp (coordinate_dist p q 0)
  rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
  · linarith [recalibrate_ge hK hd (by linarith : m ≤ n) q,hb.2]
  · linarith [recalibrate_le hK hd (by linarith : n ≤ m) q,hb.1]

theorem coupling_norm {μ ν : Law} {π : Measure (Plane × Plane)}
    (h : π ∈ couplings μ ν) : MemLp (fun z => z.1-z.2) 2 π :=
  (μ.property.2.comp_measurePreserving (coupling_maps h).1).sub
    (ν.property.2.comp_measurePreserving (coupling_maps h).2)

variable {K D b a t : ℝ} {hK : 128 ≤ K} {hd : 0 < D} (H : Sync hK hd b a)
    {ν : ℝ → Law} (hν : FP K b a 0 D (Ici 0) ν)
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)
include H hν

theorem Sync.initial_mean {m n σ : ℝ} (ht : 0 ≤ t) (hσ : |σ| = 1) (ho : σ*(m-n) ≤ 0)
    (hm : ∀ v ∈ Icc 0 t, σ * (x (ν v) - n) ≤ 0) :
    σ * (x (ν t) - average K D ζ n) ≤ 2 * W₂ (ν 0) (joint hK hd m hζ) := by
  by_contra! h
  obtain ⟨π,hπ,hr⟩ := coupling_near (ν 0) (joint hK hd m hζ)
    (show _ < σ * (x (ν t) - average K D ζ n) / 2 by linarith)
  let _ := hπ.1
  obtain ⟨hf,hg⟩ := coupling_maps hπ
  have hi := coupling_norm hπ
  have hy := (recalibrate_map hK hd hζ m n).comp hg
  have h₁ := H.one_sided hν le_rfl ht hf hy hi.norm (fun z => norm_nonneg _)
    (c := 1) (by norm_num)
    (fun z => by rw [one_mul]; exact coordinate_dist z.1 z.2 1)
    hσ (fun z => ordered_bound hK hd hσ ho z.1 z.2) hm
  rw [rms_norm hi] at h₁
  have h₂ : Real.exp (0-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (rms_nonneg π (fun z => z.1-z.2))
  linarith

theorem Sync.initial_dist {m A : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hm : ∀ v ∈ Icc 0 t, |x (ν v) - m| ≤ A) :
    W₂ (ν t) (joint hK hd m hζ) ≤ 2*A + 3 * W₂ (ν 0) (joint hK hd m hζ) := by
  by_contra! h
  obtain ⟨π,hπ,hr⟩ := coupling_near (ν 0) (joint hK hd m hζ)
    (show _ < (W₂ (ν t) (joint hK hd m hζ) - 2*A) / 3 by linarith)
  let _ := hπ.1
  obtain ⟨hf,hg⟩ := coupling_maps hπ
  have hi := coupling_norm hπ
  have h₁ := H.two_sided hν le_rfl ht hf hg hi.norm (c := 1) (by norm_num)
    (fun z => by rw [one_mul]; exact coordinate_dist z.1 z.2 1) hA
    (fun z => coordinate_dist z.1 z.2 0) hm
  rw [rms_norm hi] at h₁
  have h₂ : Real.exp (0-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (rms_nonneg π (fun z => z.1-z.2))
  linarith

end KineticCanards.Fast
