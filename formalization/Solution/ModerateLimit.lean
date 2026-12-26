module
public import Solution.Moderate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integration on a segment and passage to the limit with varying coefficients. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]


namespace Moderate
theorem sections {f : F × E → G} (hf : Moderate f) (a : F) :
    Moderate (fun p => f (a,p)) := ((const a).pair identity).comp hf

theorem local_bound {f : F × E → G} (hf : Moderate f) {M : ℝ} (hM : 0 ≤ M) :
    ∃ n : ℕ, ∃ C ≥ 0, ∀ a, ‖a‖ ≤ M → ∀ p, ‖f (a,p)‖ ≤ C*growth p^n := by
  obtain ⟨n,C,hc,h⟩ := hf.bound
  refine ⟨n,C*(1+M)^n,by positivity,fun a ha p => (h _).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ (growth_pos _).le
  unfold growth
  rw [Prod.norm_def,add_max, max_le_iff]
  constructor <;> nlinarith [norm_nonneg p]

theorem total {f : E × ℝ → ℝ} (hf : Moderate f) :
    Moderate (fun p => total (fun s => f (p,s))) := by
  have hs : Moderate (fun p : ℝ × E => (p.2,p.1)) := identity.snd.pair identity.fst
  obtain ⟨n,C,hc,h⟩ := (hs.comp hf).local_bound zero_le_one
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p s => f (p,s)) hf.cont _ _,n,C,hc,fun p => ?_⟩
  apply (Passage.total.abs _).trans
  suffices ∀ s ∈ seg, |f (p,s)| ≤ C*growth p^n from
    (Passage.total.mono (hf.cont.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
      continuousOn_const this).trans_eq (Passage.total.const _)
  exact fun s hs => h s ((Real.norm_of_nonneg hs.1).trans_le hs.2) p

end Moderate

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
variable {X : ι → Cloud E} {μ : ProbabilityMeasure E} {a : ι → F} {b₀ : F} {f : F × E → ℝ}

theorem Controlled.vary [l.NeBot] (h : Controlled l X)
    (hX : Tendsto (fun i => (X i).law) l (𝓝 μ)) (ha : Tendsto a l (𝓝 b₀)) (hf : Moderate f) :
    Tendsto (fun i => (X i).avg (fun p => f (a i,p))) l (𝓝 (mean μ (fun p => f (b₀,p)))) := by
  have hv := h.test hX (hf.sections b₀).cont (hf.sections b₀).poly
  obtain ⟨n,C,hc,hB⟩ := hf.local_bound (show 0 ≤ ‖b₀‖+1 by positivity)
  obtain ⟨M,hm,hh⟩ := h (n+1)
  have hu := ha.norm.eventually (ge_mem_nhds (show ‖b₀‖ < ‖b₀‖+1 by linarith))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let η := ε/(4*(M+1))
  have hp : 0 < η := by unfold η; positivity
  let R := 2*C/η
  have hw := uniform_lt (isCompact_closedBall (0:E) R) (p := b₀)
    (F := fun p : F × E => |f p-f (b₀,p.2)|)
    (hf.cont.sub (hf.cont.comp (continuous_const.prodMk continuous_snd))).abs
    (continuous_const (y := ε/4)) (by intros; simp; positivity)
  filter_upwards [hh,ha.eventually hw,hu,Metric.tendsto_nhds.mp hv (ε/2) (by positivity)]
    with i hi hs ht hd
  have he' (p : E) : |f (a i,p)-f (b₀,p)| ≤ ε/4+η*growth p^(n+1) := by
    have hg := growth_pos p
    by_cases hx : p ∈ Metric.closedBall (0:E) R
    · exact (hs p hx).le.trans (le_add_of_nonneg_right (by positivity))
    simp only [Metric.mem_closedBall,dist_zero_right,not_le,R] at hx
    have hr := (div_lt_iff₀ hp).mp hx
    refine (abs_sub _ _).trans ((add_le_add (hB _ ht p)
      (hB b₀ (le_add_of_nonneg_right zero_le_one) p)).trans ?_)
    have hb : 2*C ≤ η*growth p := by unfold growth; linarith
    rw [pow_succ]
    linarith only [he,mul_le_mul_of_nonneg_right hb (pow_nonneg hg.le n)]
  have hv' := ((X i).abs _).trans ((X i).mono he')
  rw [Cloud.sub,Cloud.add,Cloud.const,Cloud.mul] at hv'
  have ha' : η*(M+1) = ε/4 := by unfold η; field_simp
  apply lt_of_le_of_lt (dist_triangle _ _ _)
  refine lt_of_lt_of_le (add_lt_add_of_le_of_lt (b := ε/2) ?_ hd) (by linarith)
  rw [Real.dist_eq]
  linarith [mul_le_mul_of_nonneg_left hi hp.le]

end KineticCanards.Response
