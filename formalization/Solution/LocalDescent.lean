module

public import Solution.EvenDescent
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Localization of the even descent lemma and uniform estimates on compact intervals. -/

public section
noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology ContDiff
namespace KineticCanards

/-- Pass a strict inequality from a compact slice to a common neighborhood. -/
theorem uniform_lt {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    {s : Set H} (hs : IsCompact s) {p : E} {F G : E × H → ℝ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ x ∈ s, F (p,x) < G (p,x)) :
    ∀ᶠ z in 𝓝 p, ∀ x ∈ s, F (z,x) < G (z,x) := by
  obtain ⟨u, v, hu, _, hpu, hsv, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) hs (isOpen_lt hF hG)
    (by rintro ⟨a,b⟩ ⟨ha,hb⟩; obtain rfl := mem_singleton_iff.mp ha; exact h _ hb)
  exact eventually_of_mem (hu.mem_nhds (hpu (mem_singleton _)))
    (fun _ hz _ hx => hsub ⟨hz, hsv hx⟩)

theorem closed_neighborhood {P : ℝ → Prop} (h : ∀ᶠ z in 𝓝[≥] (0 : ℝ), P z) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ Icc 0 a, P z := by
  obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨r / 2, half_pos hr, fun z hz => hp z ?_ hz.1⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.1]
  linarith [hz.2]

namespace EvenDescent

/-- Compress the parameter into a symmetric neighborhood, leaving it
unchanged on a smaller neighborhood. -/
theorem compress {r : ℝ} (hr : 0 < r) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ s, k (-s) = -k s) ∧
      (∀ s, k s ∈ ball (0 : ℝ) r) ∧ ∀ᶠ s in 𝓝 (0 : ℝ), k s = s := by
  let w := fun s : ℝ => (r^2 - s^2) / (r^2 / 2)
  let k := fun s => s * smoothTransition (w s)
  have hw : ContDiff ℝ ∞ w := by unfold w; fun_prop
  have h₁ : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨k, contDiff_id.mul (h₁.comp hw), ?_, ?_, ?_⟩
  · intro s
    simp [k, w]
  · intro s
    rw [mem_ball, Real.dist_eq, sub_zero]
    by_cases hs : |s| < r
    · unfold k
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg s) (smoothTransition.le_one _)).trans_lt hs
    · have hsq : r ^ 2 ≤ s ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hr.le (not_lt.mp hs) 2
      have hn : w s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by positivity)
      simpa [k, smoothTransition.zero_of_nonpos hn] using hr
  · have h₀ : 1 < w 0 := by
      unfold w
      rw [lt_div_iff₀ (by positivity : 0 < r ^ 2 / 2)]
      linarith [sq_pos_of_pos hr]
    filter_upwards [hw.continuous.continuousAt.eventually (lt_mem_nhds h₀)] with s hs
    simp [k, smoothTransition.one_of_one_le (le_of_lt (show 1 < w s from hs))]

/-- An even germ at zero descends to a smooth function up to the boundary. -/
theorem local_lift {g : ℝ → ℝ}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g s ∧ g (-s) = g s) :
    ∃ a : ℝ, 0 < a ∧ ContDiffOn ℝ ∞ (fun D => g (√D)) (Icc 0 a) := by
  obtain ⟨r, hr, h'⟩ := Metric.eventually_nhds_iff_ball.mp h
  obtain ⟨k, hk, hodd, hrk, hid⟩ := compress hr
  have hsm : ContDiff ℝ ∞ (g ∘ k) :=
    contDiff_iff_contDiffAt.mpr fun s => (h' _ (hrk s)).1.comp s hk.contDiffAt
  let F := fun p : Pair => g (k p.1)
  have hf : ContDiff ℝ ∞ F := hsm.comp contDiff_fst
  have he : EvenFirst F := by
    intro s x
    dsimp [F]
    rw [hodd, (h' _ (hrk s)).2]
  have hl := lift_smooth hf he
  have hid' := (continuous_sqrt.tendsto 0).eventually (by simpa using hid :
    ∀ᶠ s in 𝓝 (√(0 : ℝ)), k s = s)
  obtain ⟨a, ha, heq⟩ := closed_neighborhood (hid'.filter_mono nhdsWithin_le_nhds)
  have hcc : ContDiffOn ℝ ∞ (fun D => (D, (0 : ℝ))) (Icc 0 a) := by fun_prop
  refine ⟨a, ha, (hl.comp hcc (fun _ hD => ⟨hD.1, mem_univ _⟩)).congr ?_⟩
  intro D hD
  change g (√D) = g (k (√D))
  rw [heq _ hD]

end EvenDescent
end KineticCanards
