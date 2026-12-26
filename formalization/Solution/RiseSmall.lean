module
public import Solution.RiseControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For fixed positive ε the voltage shifts can be taken arbitrarily
small on a whole finite time interval. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace KineticCanards.Rise
open Driven

variable {S : ℝ → ℝ} {T g : ℝ}

theorem max_wave (hc : ContinuousOn S (Ici 0)) (hT : 0 ≤ T) (g : ℝ) :
    ∃ R, S 0 ≤ R ∧ (∀ r ∈ Icc 0 T, S r ≤ wave g R r) ∧
      ∃ u ∈ Icc 0 T, S u = wave g R u := by
  let F := fun t => S t / exp (g*t)
  have hf : ContinuousOn F (Icc 0 T) := (hc.mono Icc_subset_Ici_self).div
    (by fun_prop) (fun _ _ => (exp_pos _).ne')
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hT⟩ hf
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) := (div_le_iff₀ (exp_pos (g*t))).mp (hm ht)
  exact ⟨F u,by simpa using hi 0 (left_mem_Icc.mpr hT),hi,u,hu,
    (div_eq_iff (exp_pos _).ne').mp rfl⟩

def quick (K : ℝ) := 1 + 16*K^2
theorem quick_pos (K : ℝ) : 0 < quick K := by unfold quick; positivity

variable {K b ε h R t : ℝ} {ν μ : ℝ → Law} {X Y : ℝ → Space → Plane}

theorem map_bound {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {F G : α → Plane} {q r : Law}
    (hf : MeasurePreserving F P q.val) (hg : MeasurePreserving G P r.val)
    (hR : 0 ≤ R) (h : ∀ z, ‖F z - G z‖ ≤ R) : W₂ q r ≤ R := by
  have hh := q.property.2.comp_measurePreserving hf
  have hi := r.property.2.comp_measurePreserving hg
  apply (w₂_map_rms_le hh hi (μ := q) (ν := r) hf.map_eq.symm hg.map_eq.symm).trans
  apply (rms_mono_real (hh.sub hi) (memLp_const R) h).trans
  rw [rms_const,Real.norm_eq_abs,abs_of_nonneg hR]

namespace Pair

variable (H : Pair K b ε h ν μ X Y) (hK : 128 ≤ K) (hb : 0 ≤ b) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hh : 0 < h)
include H hK hb hε hh

theorem shrink (hR : 4*h ≤ R) (A : Under (delta ν μ) (quick K) R t) :
    W₂ (ν t) (μ t) ≤ wave (quick K) R t / 2 := by
  have hr : 0 < R := by linarith
  have hw := wave_pos hr (quick K) t
  apply map_bound (H.first t A.time) (H.second t A.time) (by positivity)
  intro z
  have he := (H.gap z).energy hK hb hε.1 hr (C := 1/16)
    (by unfold quick; nlinarith [sq_nonneg K])
    (by linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 4*h) hR 2]) A.time A.abs
  let d := X t z 0 - Y t z 0
  let j := X t z 1 - Y t z 1
  let W := wave (quick K) R t
  have hx : |d| ≤ W/4 := by
    apply le_of_sq_le_sq _ (show 0 ≤ wave (quick K) R t / 4 by positivity)
    rw [sq_abs]
    change d^2 + j^2/ε ≤ 1/16*W^2 at he
    linarith [div_nonneg (sq_nonneg j) hε.1.le]
  have hy : |j| ≤ W/4 := by
    apply le_of_sq_le_sq _ (show 0 ≤ wave (quick K) R t / 4 by positivity)
    rw [sq_abs]
    change d^2 + j^2/ε ≤ 1/16*W^2 at he
    linarith [(div_le_iff₀ hε.1).mp (by linarith [sq_nonneg d] : j^2/ε ≤ 1/16*W^2),
      mul_le_mul_of_nonneg_left hε.2 (sq_nonneg W)]
  have hi := point_norm_le d j
  simp only [d,j] at hi hx hy
  rw [← point_sub,point_eta,point_eta] at hi
  change _ ≤ W/2
  linarith

theorem small (ht : 0 ≤ t) : W₂ (ν t) (μ t) ≤ 2*h*exp (quick K*t) := by
  obtain ⟨R,hR,hb',u,hu,he⟩ := max_wave H.continuous.abs ht (quick K)
  have hr : 0 < R := by rw [H.init,abs_of_pos hh] at hR; exact hh.trans_le hR
  have hh' : R ≤ 4*h := by
    by_contra! hn
    have hi := (x_bound (ν u) (μ u)).trans (H.shrink hK hb hε hh hn.le
      ⟨hu.1,fun s hs => hb' s ⟨hs.1,hs.2.trans hu.2⟩⟩)
    change |delta ν μ u| ≤ _ at hi
    linarith [wave_pos hr (quick K) u]
  have h₀ := H.shrink hK hb hε hh (le_refl (4*h)) (t := t)
    ⟨ht,fun s hs => (hb' s hs).trans (mul_le_mul_of_nonneg_right hh' (exp_pos _).le)⟩
  unfold wave at h₀
  linarith

end Pair
end KineticCanards.Rise
