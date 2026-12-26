module
public import Solution.FrozenDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Gaussian domination on compact parameter sets. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

theorem poly_split {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : (1+r)^n ≤ 2^n*(1+r^n) := by
  rcases le_total r 1 with h|h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+r ≤ 2) n).trans
      (le_mul_of_one_le_right (by positivity) (by simp [pow_nonneg hr n]))
  · have hh := pow_le_pow_left₀ (by positivity) (by linarith : 1+r ≤ 2*r) n
    rw [mul_pow] at hh
    exact hh.trans (by gcongr; linarith)

theorem major (hK : 128 ≤ K) {M : ℝ} {p : Base} (hp : Tilt.center K p ^ 2 ≤ M)
    (n : ℕ) (u : ℝ) : |u|^n*ρ K (p,u) ≤ Tilt.majorant n M u := by
  have he : |u|^n * ρ K (p,u) = ‖Tilt.term K n (p,Tilt.center K p) u‖ := by
    rw [Tilt.term,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Tilt.density_pos _ _ _)]
    rfl
  rw [he]
  exact Tilt.term_le hK _ hp _

theorem major_all (hK : 128 ≤ K) (h : Growth F) {s : Set Base} (hs : IsCompact s) :
    ∃ m : ℝ → ℝ, Integrable m ∧ ∀ p ∈ s, ∀ u, ‖weight K F p u‖ ≤ m u := by
  obtain ⟨n,C,hc,hh⟩ := h s hs
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn
    ((Tilt.center_smooth hK).continuous.pow 2).continuousOn
  refine ⟨_,((Tilt.integrable_majorant 0 M).add
    (Tilt.integrable_majorant n M)).const_mul (C*2^n),fun p hp u => ?_⟩
  have hl : Tilt.center K p ^ 2 ≤ M := (le_abs_self _).trans (hm p hp)
  have h₀ := major hK hl 0 u
  rw [pow_zero,one_mul] at h₀
  rw [weight,Real.norm_eq_abs,abs_mul,abs_of_pos (ρ_pos _ _),Pi.add_apply]
  calc
    _ ≤ C*(2^n*(1+|u|^n))*ρ K (p,u) := mul_le_mul_of_nonneg_right
      ((hh p hp u).trans (mul_le_mul_of_nonneg_left (poly_split (abs_nonneg _) n) hc.le))
      (ρ_pos _ _).le
    _ = C*2^n*(ρ K (p,u)+|u|^n*ρ K (p,u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₀ (major hK hl n u)) (by positivity)

theorem integrable (hK : 128 ≤ K) (h : Regular F) (p : Base) :
    Integrable (weight K F p) := by
  obtain ⟨m,hi,hm⟩ := major_all hK h.growth (isCompact_singleton (x := p))
  exact hi.mono' (weight_cont hK h p).aestronglyMeasurable
    (ae_of_all _ (hm p (mem_singleton _)))

def raw (K : ℝ) (s : Set ℝ) (F : TestFn) (p : Base) := ∫ t in s, weight K F p t

theorem raw_deriv (hK : 128 ≤ K) (h : Regular F) (s : Set ℝ)
    {p : ℝ → Base} {v : Base} (hp : ∀ r, HasDerivAt p v r) (x : ℝ) :
    HasDerivAt (fun t => raw K s F (p t)) (raw K s (adjust K v F) (p x)) x := by
  have hg := regular_adjust hK h v
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  obtain ⟨m,hi,hm⟩ := major_all hK hg.growth ((isCompact_Icc (a := x-1) (b := x+1)).image hc)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict s) (F := fun r => weight K F (p r))
    (F' := fun r => weight K (adjust K v F) (p r))
    (Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1))
    (Eventually.of_forall fun _ => (weight_cont hK h _).aestronglyMeasurable)
    (integrable hK h _).integrableOn
    (weight_cont hK hg _).aestronglyMeasurable
    (ae_of_all _ fun t r hr => hm _ (mem_image_of_mem p hr) t) hi.integrableOn
    (ae_of_all _ fun t r _ => weight_deriv hK h (hp r) t)).2

end KineticCanards.Poisson
