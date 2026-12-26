module
public import Solution.ExcursionOrbit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An arbitrarily small initial distance to a periodic orbit is realized
at a sufficiently early maximum of a single fitted history. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.History

variable {K b a ε R d A : ℝ} {q : Cycle} {g : Geometry}

def AtZero (d : ℝ) (P : Seq → Law) : Prop :=
  ∀ r > 0, ∃ δ > 0, ∀ y, Box d y → Box δ y → W₂ (P y) (P 0) < r

theorem escape (hq : q.periodic g K b a ε R) (hw : wellPosed K b a ε q.D)
    {m Q : Seq → ℝ} (h : Invertible m Q d A)
    {P : Seq → Law} (hp : P 0 = q.μ q.peak) (hc : AtZero d P)
    (hg : ∀ y, Box d y → y 0 = d → x (P 0) < x (P y))
    (hf : ∀ y, Box d y → m y = m 0 → Reaches K b a ε q.D (P (drop 1 y)) (P y)) :
    q.unstable K b a ε := by
  obtain ⟨y,hy,hb,hm,ht⟩ := h.solve
  apply hq.unstable_chain hw (fun n => P (drop n y))
  · intro i
    simpa only [drop_drop] using hf _ (hb.drop_any i) (hm i)
  · rw [← hp]
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)
    apply Metric.tendsto_nhds.mpr
    intro r hr
    obtain ⟨δ,hδ,hg⟩ := hc r hr
    have hl : Tendsto (fun n : ℕ => d*(1/2)^n) atTop (𝓝 0) := by simpa using hh.const_mul d
    filter_upwards [hl.eventually (gt_mem_nhds hδ)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (w₂_nonneg _ _)]
    exact hg _ (hb.drop_any n) (fun i => (ht n i).trans hn.le)
  · rw [← hp,drop_zero]
    exact hg _ hb hy

end KineticCanards.History
