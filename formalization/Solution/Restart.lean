module
public import Solution.CompactLift
public import Solution.FastSync
public import Solution.GibbsStationary
import Mathlib.Tactic.Linarith

/-! Restarting a weak solution at an arbitrary nonnegative time, and
the stationary law for an arbitrary constant input in the fast equation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards
variable {K b a ε D u t : ℝ} {μ : ℝ → Law} {I : Set ℝ}

theorem FP.restart (hf : FP K b a ε D I μ) (hI : TimeDomain I) (hu : Ici u ⊆ I) :
    FP K b a ε D (Ici 0) (fun r => μ (r+u)) := by
  have hsub (r : ℝ) (hr : 0 ≤ r) : r+u ∈ I := hu (le_add_of_nonneg_left hr)
  apply LinearFP.fp
  constructor
  · apply lawContinuous_iff.mpr
    exact (lawContinuous_iff.mp hf.1).comp (continuous_id'.add continuous_const).continuousOn
      (fun r hr => hsub r hr)
  intro V hv r hr s hs
  have he := hf.evolves hI hv (r+u) (hsub _ hr) (s+u) (hsub _ hs)
  rw [← intervalIntegral.integral_comp_add_right (a := r) (b := s) _ u] at he
  exact he

theorem Gibbs.joint_static (hK : 128 ≤ K) (hd : 0 < D) (b a m : ℝ)
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ) :
    LinearFP K b a 0 D (fun _ => m) (Ici 0) (fun _ => joint hK hd m hζ) := by
  refine ⟨lawContinuous_iff.mpr continuousOn_const,?_⟩
  intro V hv r _ s _
  have hs := hv.spatial_test K b a 0 D m
  have hi : (∫ p, spatial K b a 0 D m V p ∂(joint hK hd m hζ).val) = 0 := by
    rw [joint_integral hK hd m hζ hs.cont.measurable (hs.integrable _)]
    simp only [spatial_integral hK hd _ _ _ _ hv, integral_zero]
  simp only [applied,observable,hi,intervalIntegral.integral_zero,sub_self]

namespace Driven
open Wiener

theorem restart_representation (h : Range K b ε) (hd : 0 ≤ D) (hf : FP K b a ε D I μ)
    (hI : TimeDomain I) (hu : Ici u ⊆ I) :
    ∃ m : Signal, (∀ v ≥ u, m (v-u) = x (μ v)) ∧
      ∀ v ≥ u, μ v = evolution h a hd m (μ u) (v-u) := by
  have hr := hf.restart hI hu
  obtain ⟨g,hg,he⟩ := (TimeDomain.forward 0).extend hr.1.meanX
  let m : Signal := ⟨g,hg⟩
  have hlin := hr.linear (TimeDomain.forward 0) (m := m) (fun _ hv => (he hv).symm)
  have hrep := represented h hd m hlin (μ u) (by simp)
  refine ⟨m,?_,?_⟩
  · intro v hv
    exact (he (sub_nonneg.mpr hv)).trans (by simp only [sub_add_cancel])
  intro v hv
  simpa only [sub_add_cancel] using hrep (show v-u ∈ Ici 0 from sub_nonneg.mpr hv)

theorem endpoint_map (h : Range K b ε) (a : ℝ) (hd : 0 ≤ D) (m : Signal)
    {q q' : Law} {α : Type*} [MeasurableSpace α] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {X : α → Plane} (hX : MeasurePreserving X P₀ q.val) (ht : 0 ≤ t)
    (he : q' = evolution h a hd m q t) :
    MeasurePreserving (fun z : α × Ω => state h a m (X z.1) (noise D z.2) t)
      (P₀.prod P) q'.val := by
  rw [he]
  have hh := (evolution_map h a hd m q ht).comp (hX.prod (MeasurePreserving.id P))
  simp only [Function.comp_def,Prod.map,random,id_eq] at hh
  exact hh

theorem stationary_endpoint (h : Range K b 0) (hK : 128 ≤ K) (hd : 0 < D)
    (a n : ℝ) {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ) (ht : 0 ≤ t) :
    Gibbs.joint hK hd n hζ = evolution h a hd.le (ContinuousMap.const ℝ n)
      (Gibbs.joint hK hd n hζ) t :=
  represented h hd.le (ContinuousMap.const ℝ n) (Gibbs.joint_static hK hd b a n hζ) _ rfl ht

end Driven
end KineticCanards
