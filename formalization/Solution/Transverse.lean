module
public import Solution.Orbit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
An estimate allowing arbitrary changes of phase. The radius of the neighbourhood
can depend on the entire orbit. The multiplicative loss depends only on the
lower bound on the slope at the specified phase.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace KineticCanards.Cycle

/-- Local slope bound and separation from all other phases. -/
structure Transverse (q : Cycle) (t m : ℝ) : Prop where
  phase : t ∈ Icc 0 q.P
  positive : 0 < m
  isolated : ∀ s ∈ Icc 0 q.P, q.μ s = q.μ t → s = t
  slope : ∀ᶠ s in 𝓝 t, m * |x (q.μ s) - x (q.μ t)| ≤ |y (q.μ s) - y (q.μ t)|

variable {q : Cycle} {g : Geometry} {K b a ε R t m : ℝ}

theorem transverse_of_deriv {u v : ℝ} (ht : t ∈ Icc 0 q.P) (hm : 0 < m)
    (hi : ∀ s ∈ Icc 0 q.P, q.μ s = q.μ t → s = t)
    (hx : HasDerivAt (fun s => x (q.μ s)) u t)
    (hy : HasDerivAt (fun s => y (q.μ s)) v t)
    (h : m * |u| < |v|) : q.Transverse t m := by
  refine ⟨ht,hm,hi,?_⟩
  have e := (hx.tendsto_slope.abs.const_mul m).eventually_lt hy.tendsto_slope.abs h
  filter_upwards [eventually_nhdsWithin_iff.mp e] with s hs
  by_cases he : s = t
  · simp [he]
  have hl := hs he
  simp only [slope_def_field,abs_div,← mul_div_assoc] at hl
  exact (div_lt_div_iff_of_pos_right (abs_pos.mpr (sub_ne_zero.mpr he))).mp hl |>.le

namespace Transverse
variable (hq : q.periodic g K b a ε R) (h : q.Transverse t m)
include hq h

/-- Every closest phase to a nearby measure is local. The proof uses compactness,
without assuming a continuous choice of minimisers. -/
theorem nearest_local :
    ∃ δ > 0, ∀ ν : Law, W₂ ν (q.μ t) < δ → ∀ s ∈ Icc 0 q.P,
      q.distance ν = W₂ ν (q.μ s) →
      m * |x (q.μ s) - x (q.μ t)| ≤ |y (q.μ s) - y (q.μ t)| := by
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp h.slope
  let S := Icc 0 q.P \ ball t r
  have hc : IsCompact S := isCompact_Icc.diff isOpen_ball
  have hp : ∀ s ∈ S, 0 < W₂ (q.μ s) (q.μ t) := by
    intro s hs
    refine lt_of_le_of_ne (w₂_nonneg _ _) ?_
    intro he
    exact hs.2 (h.isolated s hs.1 (w₂_eq_zero.mp he.symm) ▸ mem_ball_self hr)
  have hcont : Continuous (fun s => W₂ (q.μ s) (q.μ t)) := by
    simp only [w₂_dist]
    exact hq.μ_continuous.dist continuous_const
  obtain ⟨d,hd,hmin⟩ := hc.exists_forall_le' hcont.continuousOn hp
  refine ⟨d/2, half_pos hd, fun ν hν s hs he => H ?_⟩
  by_contra hn
  have h₁ := hmin s ⟨hs,hn⟩
  have h₂ := w₂_triangle (q.μ s) ν (q.μ t)
  rw [w₂_comm (q.μ s) ν, ← he] at h₂
  linarith [q.distance_le ν h.phase]

/-- Quantitative distance to the full orbit from a mean voltage separation
and a smaller recovery separation. -/
theorem distance_lower :
    ∃ δ > 0, ∀ ν : Law, W₂ ν (q.μ t) < δ →
      |y ν - y (q.μ t)| ≤ m/2 * |x ν - x (q.μ t)| →
      m / (2 * (m + 1)) * |x ν - x (q.μ t)| ≤ q.distance ν := by
  obtain ⟨δ,hδ,H⟩ := h.nearest_local hq
  refine ⟨δ,hδ,fun ν hν hy => ?_⟩
  obtain ⟨s,hs,he⟩ := hq.min_phase ν
  have hl := H ν hν s hs he
  have hm := h.positive
  have hx := (abs_sub_le (x ν) (x (q.μ s)) (x (q.μ t))).trans
    (add_le_add_left (x_bound ν (q.μ s)) _)
  have hyy := (abs_sub_le (y (q.μ s)) (y ν) (y (q.μ t))).trans
    (add_le_add (y_bound (q.μ s) ν) hy)
  rw [w₂_comm (q.μ s)] at hyy
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), he]
  linarith [mul_le_mul_of_nonneg_left hx hm.le]

theorem shifted_off : ∀ᶠ h' in 𝓝[>] (0:ℝ), q.distance (shifted h' (q.μ t)) ∈ Ioc 0 h' := by
  obtain ⟨δ,hδ,H⟩ := h.distance_lower hq
  have hm := h.positive
  filter_upwards [Ioo_mem_nhdsGT hδ] with k hk
  refine ⟨?_, q.distance_shift_le h.phase hk.1.le⟩
  have hk' := hk.1
  have h₁ := H (shifted k (q.μ t)) (by rw [w₂_shifted, abs_of_pos hk']; exact hk.2)
    (by rw [y_shifted, sub_self,abs_zero]; positivity)
  rw [x_shifted, add_sub_cancel_left, abs_of_pos hk'] at h₁
  exact lt_of_lt_of_le (by positivity) h₁

end Transverse

/-- At fixed ε, the neighbourhood size is allowed to shrink arbitrarily.
Only the mean gain and the slope factor enter the growth exponent. -/
theorem expansion_of_gain (hq : q.periodic g K b a ε R) {t₁ t₂ m₁ m₂ c : ℝ}
    (hi : q.Transverse t₁ m₁) (ho : q.Transverse t₂ m₂)
    (ν : ℝ → ℝ → Law)
    (close : Tendsto (fun k => W₂ (ν k (t₂-t₁)) (q.μ t₂)) (𝓝[>] 0) (𝓝 0))
    (gain : ∀ᶠ k in 𝓝[>] 0, ν k 0 = shifted k (q.μ t₁) ∧ FP K b a ε q.D (Ici 0) (ν k) ∧
      |y (ν k (t₂-t₁)) - y (q.μ t₂)| ≤ m₂/2 * |x (ν k (t₂-t₁)) - x (q.μ t₂)| ∧
      Real.exp (c/ε) * k ≤ m₂ / (2 * (m₂ + 1)) * |x (ν k (t₂-t₁)) - x (q.μ t₂)|) :
    q.expansion K b a ε c t₁ t₂ := by
  intro hMax hMax'
  obtain ⟨δ,hδ,H⟩ := ho.distance_lower hq
  obtain ⟨k,hk,hd,hh,h₀,hfp,hy,hx⟩ :=
    ((show ∀ᶠ k in 𝓝[>] 0, k ∈ Ioo 0 hMax from Ioo_mem_nhdsGT hMax').and
      ((hi.shifted_off hq).and ((close.eventually (gt_mem_nhds hδ)).and gain))).exists
  refine ⟨k,hk,ν k, by rw [h₀, shifted_val], hfp, h₀.symm ▸ hd.1, h₀.symm ▸ hd.2, ?_⟩
  rw [h₀]
  exact (mul_le_mul_of_nonneg_left hd.2 (Real.exp_pos _).le).trans (hx.trans (H _ hh hy))

end KineticCanards.Cycle
