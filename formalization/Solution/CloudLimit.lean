module
public import Solution.WeakBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Tightness, ultrafilter extraction and polynomial test convergence for finite ensembles. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open scoped ENNReal
variable [NormedAddCommGroup E]

def growth (p : E) := 1+‖p‖
@[fun_prop] theorem growth_cont : Continuous (growth (E := E)) := continuous_const.add continuous_norm
theorem growth_ge (p : E) : 1 ≤ growth p := le_add_of_nonneg_right (norm_nonneg _)
theorem growth_pos (p : E) : 0 < growth p := zero_lt_one.trans_le (growth_ge p)

def Poly (f : E → ℝ) := ∃ n : ℕ, ∃ C ≥ 0, ∀ p, |f p| ≤ C*growth p^n

variable [MeasurableSpace E] [BorelSpace E]
variable {μ : ProbabilityMeasure E} {ν : ι → ProbabilityMeasure E} {f g : E → ℝ} {B : ℝ}

scoped instance : Nonempty (ProbabilityMeasure E) := ⟨(Cloud.pure (0:E)).law⟩

def Full (μ : ProbabilityMeasure E) := ∀ n : ℕ, Integrable (fun p => growth p^n) μ.toMeasure

theorem Full.int (h : Full μ) (hf : Continuous f) (hg : Poly f) : Integrable f μ.toMeasure := by
  obtain ⟨n,C,_,hC⟩ := hg
  exact ((h n).const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

variable {X : ι → Cloud E}
def Controlled (l : Filter ι) (X : ι → Cloud E) :=
  ∀ n : ℕ, ∃ C ≥ 0, ∀ᶠ i in l, (X i).avg (fun p => growth p^n) ≤ C

theorem compact_moment [ProperSpace E] (B : ℝ) :
    IsCompact (closure {μ : ProbabilityMeasure E | Integrable growth μ.toMeasure ∧ mean μ growth ≤ B}) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε he
  by_cases he' : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => he' ▸ le_top⟩
  have hp := ENNReal.toReal_pos he.ne' he'
  let M := (|B|+1)/ε.toReal
  have hm : 0 < M := by unfold M; positivity
  refine ⟨Metric.closedBall (0:E) M,isCompact_closedBall ..,?_⟩
  rintro _ ⟨μ,⟨hi,hb⟩,rfl⟩
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) he']
  have hi' := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => (growth_pos p).le) hi M
  have hsub : (Metric.closedBall (0:E) M)ᶜ ⊆ {p | M ≤ growth p} := by
    intro p hy
    simp only [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le] at hy
    exact hy.le.trans (le_add_of_nonneg_left zero_le_one)
  apply le_trans (measureReal_mono (μ := μ.toMeasure) hsub)
  rw [← mul_le_mul_iff_right₀ hm]
  exact hi'.trans (hb.trans ((le_abs_self _).trans (by
    unfold M; rw [div_mul_cancel₀ _ hp.ne']; linarith)))

namespace Controlled
variable (H : Controlled l X)
include H

theorem full [l.NeBot] (ht : Tendsto (fun i => (X i).law) l (𝓝 μ)) : Full μ := by
  intro n
  obtain ⟨C,hc,h⟩ := H n
  refine (weak_lower (B := C) ht (growth_cont.pow n) (fun p => pow_nonneg (growth_pos p).le _) ?_).1
  filter_upwards [h] with i hi
  exact ⟨(X i).integrable _,((X i).expect _).trans_le hi⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem order (hp : Poly f) :
    (fun i => (X i).avg f) =O[l] fun _ => (1:ℝ) := by
  obtain ⟨n,C,hc,h⟩ := hp
  obtain ⟨M,hm,hu⟩ := H n
  refine IsBigO.by_const (C := C*M) ?_
  filter_upwards [hu] with i hi
  refine ((X i).abs f).trans (((X i).mono h).trans ?_)
  rw [Cloud.mul]
  exact mul_le_mul_of_nonneg_left hi hc

theorem test [l.NeBot] (ht : Tendsto (fun i => (X i).law) l (𝓝 μ))
    (hf : Continuous f) (hp : Poly f) :
    Tendsto (fun i => (X i).avg f) l (𝓝 (mean μ f)) := by
  have hh : Poly (fun p => f p^2) := by
    obtain ⟨n,C,hc,h⟩ := hp
    refine ⟨n*2,C^2,by positivity,fun p => ?_⟩
    rw [abs_pow,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h p) _
  obtain ⟨C,hc,h⟩ := (H.order hh).fixed_bound
  have he : ∀ᶠ i in l, Integrable f (X i).law.toMeasure ∧
      Integrable (fun p => f p^2) (X i).law.toMeasure ∧ mean (X i).law (fun p => f p^2) ≤ C := by
    filter_upwards [h] with i hi
    exact ⟨(X i).integrable _,(X i).integrable _,((X i).expect _).trans_le ((le_abs_self _).trans hi)⟩
  exact (weak_test₂ ht hf he).congr' (Eventually.of_forall fun i => (X i).expect f)

omit H in
theorem limit [ProperSpace E] (U : Ultrafilter ι) (h : Controlled U X) :
    Tendsto (fun i => (X i).law) U (𝓝 (limUnder U (fun i => (X i).law))) := by
  obtain ⟨C,hc,he⟩ := h 1
  simp only [pow_one] at he
  obtain ⟨μ,_,hm⟩ := (compact_moment (E := E) C).ultrafilter_le_nhds
    (U.map (fun i => (X i).law)) (by
      rw [Ultrafilter.coe_map]
      apply tendsto_principal.mpr
      filter_upwards [he] with i hi
      exact subset_closure ⟨(X i).integrable _,((X i).expect _).trans_le hi⟩)
  exact tendsto_nhds_limUnder ⟨μ,hm⟩

end Controlled
end KineticCanards.Response
