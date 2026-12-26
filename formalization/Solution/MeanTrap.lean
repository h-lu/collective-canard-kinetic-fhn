module
public import Solution.LateComparison
import Mathlib.Tactic.Linarith

/-!
The sign of the response gives barriers at constant inputs. The proof
uses the first contact and later improvement of a tail bound, so it
does not require a differentiable solution map on the space of laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Fast
open Gibbs

theorem trap {f : ℝ → ℝ} {R : ℝ} (hc : ContinuousOn f (Ici 0)) (h₀ : f 0 < R)
    (hb : ∀ t ≥ 0, (∀ v ∈ Icc 0 t, f v ≤ R) → f t < R) :
    ∀ t ≥ 0, f t < R := by
  intro t ht
  by_contra! h
  let S := Icc (0:ℝ) t ∩ f ⁻¹' Ici R
  have hs : IsClosed S := (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset hs inter_subset_left
  obtain ⟨s,hs,hmin⟩ := hk.exists_isMinOn
    (show S.Nonempty from ⟨t,⟨ht,le_rfl⟩,h⟩) continuousOn_id
  have h₁ : R ≤ f s := hs.2
  have h₂ : 0 < s := lt_of_le_of_ne hs.1.1 (by rintro rfl; exact h₀.not_ge h₁)
  have hlt (v : ℝ) (hv : v ∈ Ico 0 s) : f v < R := by
    by_contra! h'
    exact hv.2.not_ge (hmin (show v ∈ S from ⟨⟨hv.1,hv.2.le.trans hs.1.2⟩,h'⟩))
  have hle : f s ≤ R := by
    have hl : Tendsto f (𝓝[<] s) (𝓝 (f s)) :=
      (hc.continuousAt (Ici_mem_nhds h₂)).continuousWithinAt.tendsto
    exact le_of_tendsto hl (eventually_of_mem (Ico_mem_nhdsLT h₂) (fun v hv => (hlt v hv).le))
  apply h₁.not_gt (hb s hs.1.1 ?_)
  intro v hv
  rcases hv.2.eq_or_lt with rfl | hv'
  · exact hle
  exact (hlt v ⟨hv.1,hv'⟩).le

variable {K D b a n c d R : ℝ} {hK : 128 ≤ K} {hd : 0 < D}
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)
    (H : Sync hK hd b a) {ν : ℝ → Law} (hν : FP K b a 0 D (Ici 0) ν)
    (hf : Feedback .left K D ζ n c d) (hn : fixedMean K D n ζ)

omit [IsProbabilityMeasure ζ] in
theorem left_sign (hf : Feedback .left K D ζ n c d) (hn : fixedMean K D n ζ)
    (hR : R ∈ Ioc 0 d) :
    average K D ζ (n+R) ≤ n+R-c*R ∧ n-R+c*R ≤ average K D ζ (n-R) := by
  obtain ⟨h₁,h₂⟩ := hR
  have hu := hf n (n+R) (by linarith) (by linarith) (by linarith)
  have hl := hf (n-R) n (by linarith) (by linarith) (by linarith)
  change average K D ζ n = n at hn
  simp only [Side.orientation,hn] at hu hl
  constructor <;> linarith

include H hν hf hn

theorem Sync.trap_mean (hR : R ∈ Ioc 0 d)
    (h₀ : W₂ (ν 0) (joint hK hd n hζ) < R)
    (he : 2 * W₂ (ν 0) (joint hK hd n hζ) < c*R) :
    ∀ t ≥ 0, |x (ν t) - n| < R := by
  have hx := (x_bound _ _).trans_lt h₀
  rw [joint_fixed hK hd _ hζ hn] at hx
  apply trap (f := fun v => |x (ν v) - n|) (hν.1.meanX.sub continuousOn_const).abs hx
  intro t ht hm
  obtain ⟨hupper,hlower⟩ := left_sign hf hn hR
  have hu := H.initial_mean hν hζ (m := n) (n := n+R) ht (σ := 1)
    (by norm_num) (by linarith [hR.1]) (fun v hv => by linarith [(abs_le.mp (hm v hv)).2])
  have hl := H.initial_mean hν hζ (m := n) (n := n-R) ht (σ := -1)
    (by norm_num) (by linarith [hR.1]) (fun v hv => by linarith [(abs_le.mp (hm v hv)).1])
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

include hζ in
theorem Sync.improve_left (hr : recovery (ν 0) = ζ) (hc : 0 < c) (hR : R ∈ Ioc 0 d)
    (hm : ∀ᶠ v in atTop, |x (ν v) - n| ≤ R) :
    ∀ᶠ t in atTop, |x (ν t) - n| ≤ (1-c/2)*R := by
  obtain ⟨hupper,hlower⟩ := left_sign hf hn hR
  have hδ := half_pos (mul_pos hc hR.1)
  have hu := H.late_mean hζ hν hr (n := n+R) (σ := 1) (by norm_num) hδ
    (hm.mono fun v hv => by linarith [(abs_le.mp hv).2])
  have hl := H.late_mean hζ hν hr (n := n-R) (σ := -1) (by norm_num) hδ
    (hm.mono fun v hv => by linarith [(abs_le.mp hv).1])
  filter_upwards [hu,hl] with t ht ht'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end KineticCanards.Fast
