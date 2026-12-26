module
public import Solution.EvolutionContinuity
public import Solution.CausalFixedPoint
import Mathlib.Tactic.Positivity

/-! Existence and uniqueness of the self-consistent signal and its law,
before identifying this law with distributional solutions. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace KineticCanards.Driven
open Wiener

variable {K b ε D : ℝ} (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (q : Law)

theorem input_bound {m n : Signal} {R t : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hm : ∀ s ∈ Icc 0 t, |m s - n s| ≤ R * exp (rate K*s)) :
    W₂ (evolution h a hD m q t) (evolution h a hD n q t) ≤ R/2 * exp (rate K*t) := by
  have h₁ := random_mem h a hD m q ht
  have h₂ := random_mem h a hD n q ht
  have hp : 0 ≤ R/2 * exp (rate K*t) := by positivity
  apply (w₂_map_rms_le h₁ h₂ (evolution_map h a hD m q ht).map_eq.symm
    (evolution_map h a hD n q ht).map_eq.symm).trans
  apply (rms_mono_real (h₁.sub h₂) (memLp_const (R/2 * exp (rate K*t)))
    (fun z => state_contract h a z.1 (noise D z.2) ht hR hm)).trans
  rw [rms_const,Real.norm_of_nonneg hp]

def meanMap (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (q : Law) (m : Signal) : Signal :=
  ⟨fun t => x (evolution h a hD m q (max t 0)),
    (evolution_continuous h a hD m q).meanX.comp_continuous
      (continuous_id'.max continuous_const) (fun _ => le_max_right _ _)⟩

theorem meanMap_eq (m : Signal) {t : ℝ} (ht : 0 ≤ t) :
    meanMap h a hD q m t = x (evolution h a hD m q t) := by
  simp only [meanMap,ContinuousMap.coe_mk,max_eq_left ht]

theorem mean_contractive : Contractive (rate K) (meanMap h a hD q) := by
  intro m n t R ht hR hm
  rw [meanMap_eq _ _ _ _ _ ht,meanMap_eq _ _ _ _ _ ht]
  exact (x_bound _ _).trans (input_bound h a hD q ht hR hm)

theorem self_consistency :
    ∃ m : Signal,
      (∀ t ≥ 0, x (evolution h a hD m q t) = m t) ∧
      ∀ n : Signal, (∀ t ≥ 0, x (evolution h a hD n q t) = n t) → EqOn n m (Ici 0) := by
  obtain ⟨m,hm,hu⟩ := (mean_contractive h a hD q).fixed
  refine ⟨m,fun t ht => (meanMap_eq h a hD q m ht).symm.trans (hm ht),?_⟩
  intro n hn
  exact hu n (fun t ht => (meanMap_eq h a hD q n ht).trans (hn t ht))

def signal (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (q : Law) : Signal :=
  (self_consistency h a hD q).choose

def processLaw (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (q : Law) : ℝ → Law :=
  evolution h a hD (signal h a hD q) q

theorem process_mean (t : ℝ) (ht : 0 ≤ t) : x (processLaw h a hD q t) = signal h a hD q t :=
  (self_consistency h a hD q).choose_spec.1 t ht

@[simp] theorem process_zero : processLaw h a hD q 0 = q := evolution_zero _ _ _ _ _

theorem process_continuous : lawContinuous (Ici 0) (processLaw h a hD q) :=
  evolution_continuous _ _ _ _ _

theorem evolution_congr {m n : Signal} (hm : EqOn m n (Ici 0)) :
    EqOn (evolution h a hD m q) (evolution h a hD n q) (Ici 0) := by
  intro t ht
  have he : random h a D m t = random h a D n t := funext (fun _ =>
    state_causal h a m ht (hm.mono Icc_subset_Ici_self) (fun _ _ => rfl))
  apply Subtype.ext
  rw [← (evolution_map h a hD m q ht).map_eq,← (evolution_map h a hD n q ht).map_eq,he]

theorem assignment_unique {ν : ℝ → Law} {m : Signal}
    (hm : ∀ t ≥ 0, x (ν t) = m t) (hv : EqOn ν (evolution h a hD m q) (Ici 0)) :
    EqOn ν (processLaw h a hD q) (Ici 0) := by
  have hf : EqOn m (signal h a hD q) (Ici 0) :=
    (self_consistency h a hD q).choose_spec.2 m (fun t ht =>
      (congrArg x (hv ht)).symm.trans (hm t ht))
  exact hv.trans (evolution_congr h a hD q hf)

end KineticCanards.Driven
