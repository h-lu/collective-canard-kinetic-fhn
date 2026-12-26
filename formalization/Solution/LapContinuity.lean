module
public import Solution.LapDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Joint continuity at moving phases from the law comparison and the clock comparison. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}

variable {X Y : ι → Tape}

theorem Compared.nearby (H : Compared l P A L ρ R r h d q X Y) (hd : ∀ᶠ i in l, 0 ≤ d i) :
    ∃ C > 0, ∀ᶠ i in l, ∀ n, ((X i).lap P ρ (r i) n).Nearby
      ((Y i).lap P ρ (r i) n) (C*d i) := by
  have hn : ∀ᶠ p in zone l, 0 ≤ lift d p := (initial l).eventually hd
  have hp := H.right.good.pos
  obtain ⟨a,ha,he⟩ := (H.times.toTwin.trans H.times.right).diff.positive_bound
    ((hp.and hn).mono fun _ h => mul_nonneg h.1.le h.2)
  obtain ⟨b,hb,hf⟩ := H.laws.positive_bound hn
  refine ⟨a+b,add_pos ha hb,?_⟩
  filter_upwards [hd,zone_iff.mp (he.and hp),zone_iff.mp hf] with i hi hj hk
  intro n
  refine ⟨mul_nonneg (add_pos ha hb).le hi,?_,?_⟩
  · intro j s hs
    obtain ⟨h₁,h₂⟩ := hj (idx j n) s hs
    refine h₁.trans ?_
    rw [mul_comm (Response.clock _ _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) hi) h₂.le
  intro j s hs
  exact (le_abs_self _).trans ((hk (idx j n) s hs).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) hi))

namespace Lap
variable {Z : ι → Lap} {W : Lap}

theorem period_limit (G : W.Valid) (hd : Tendsto d l (𝓝 0))
    (H : ∀ᶠ i in l, (Z i).Valid ∧ (Z i).Nearby W (d i)) :
    Tendsto (fun i => (Z i).period) l (𝓝 W.period) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hv : Tendsto (fun i => d i*W.period) l (𝓝 0) := by simpa using hd.mul_const W.period
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => dist_nonneg) (H.mono fun _ h => h.2.period h.1 G)

theorem phase_limit (G : W.Closed) (hd : Tendsto d l (𝓝 0))
    (H : ∀ᶠ i in l, (Z i).Closed ∧ (Z i).Nearby W (d i))
    (hw : Tendsto w l (𝓝 t)) (hs : ∀ᶠ i in l, w i ∈ seg) :
    Tendsto (fun i => asP2 ((Z i).cycle.μ (w i*(Z i).period))) l
      (𝓝 (asP2 (W.cycle.μ (t*W.period)))) := by
  have hp := period_limit G.toValid hd
    (Z := Z) (H.mono fun i h => ⟨h.1.toValid,h.2⟩)
  have hc : ContinuousAt (asP2 ∘ W.cycle.μ) (t*W.period) :=
    (continuousOn_univ.mp (lawContinuous_iff.mp G.spec.2.2.1)).continuousAt
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hε)
  have hv : Tendsto (fun i => d i*W.period) l (𝓝 0) := by simpa using hd.mul_const W.period
  filter_upwards [H,hs,hd.eventually (gt_mem_nhds (half_pos hε)),
    hv.eventually (gt_mem_nhds (half_pos hδ)),
    Metric.tendsto_nhds.mp (hw.mul hp) _ (half_pos hδ)] with i hi hw' he h₁ h₂
  have hn := hi.1.period_pos
  obtain ⟨j,s,hs',heq⟩ := hi.1.all_cover (t := w i*(Z i).period)
    ⟨mul_nonneg hw'.1 hn.le,mul_le_of_le_one_left hn.le hw'.2⟩
  have h₃ := hi.2.phase hi.1.toValid G.toValid j hs'
  rw [heq,dist_comm] at h₃
  have h₄ := (dist_triangle (W.atTime j s) (w i*(Z i).period) (t*W.period)).trans_lt
    (by linarith only [h₁,h₂,h₃] : _ < δ)
  refine (dist_triangle _ (asP2 (W.cycle.μ (W.atTime j s))) _).trans_lt ?_
  rw [← heq,hi.1.trace j hs',G.trace j hs',← w₂_dist]
  have h₅ := hc' h₄
  simp only [Function.comp_apply,G.trace j hs'] at h₅
  linarith only [hi.2.laws j s hs',he,h₅]

end Lap
end KineticCanards.Circuit
