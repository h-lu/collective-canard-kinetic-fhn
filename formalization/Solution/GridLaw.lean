module
public import Solution.GridSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! From controlled ensembles with local generator increments to exact evolution of limiting laws. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
variable {f g : E → ℝ}

namespace Mesh
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]


def read (X : Index → Cloud E) (s : ℝ) := limUnder fine (fun n => (X (node n s)).law)

structure ArrayLaw (X : Index → Cloud E) (a : Index → F)
    (op : (E → ℝ) → F × E → ℝ) : Prop where
  bounds : Controlled whole X
  param : ∃ M ≥ 0, ∀ᶠ p in whole, ‖a p‖ ≤ M
  regular : ∀ f, Probe f → Moderate (op f)
  inc : ∀ f, Probe f → Increment (fun p => (X p).avg f)
    (fun p => (X p).avg (fun z => op f (a p,z)))

variable {X : Index → Cloud E} {a : Index → F} {op : (E → ℝ) → F × E → ℝ}
namespace ArrayLaw
variable (H : ArrayLaw X a op)
include H

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reindex {y : ι → Index} (hy : Tendsto y l whole) :
    Controlled l (fun i => X (y i)) := by
  intro n
  obtain ⟨C,hc,hh⟩ := H.bounds n
  exact ⟨C,hc,hy.eventually hh⟩

theorem node_control {s : ℝ} (hs : s ∈ seg) :
    Controlled fine (fun n => X (node n s)) :=
  H.reindex ((node_along hs).mono_right (along_whole s))

theorem fixed {s : ℝ} (hs : s ∈ seg) :
    Tendsto (fun n => (X (node n s)).law) fine (𝓝 (read X s)) :=
  Controlled.limit ultra (H.node_control hs)

theorem full {s : ℝ} (hs : s ∈ seg) : Full (read X s) :=
  (H.node_control hs).full (H.fixed hs)

theorem curve_of (hf : Probe f) :
    curve (fun p => (X p).avg f) (fun s => mean (read X s) f) :=
  fun _ hs => (H.node_control hs).test (H.fixed hs) hf.basic.cont hf.basic.poly

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem op_bound (hf : Probe f) :
    (fun p => (X p).avg (fun z => op f (a p,z))) =O[whole] fun _ => (1:ℝ) := by
  obtain ⟨M,hM,hm⟩ := H.param
  obtain ⟨n,C,hc,hh⟩ := (H.regular f hf).local_bound hM
  obtain ⟨B,hb,h⟩ := H.bounds n
  refine IsBigO.by_const (C := C*B) ?_
  filter_upwards [hm,h] with i hi h'
  refine ((X i).abs _).trans (((X i).mono (hh _ hi)).trans ?_)
  rw [Cloud.mul]
  exact mul_le_mul_of_nonneg_left h' hc

theorem cont (hf : Probe f) : ContinuousOn (fun s => mean (read X s) f) seg :=
  (H.inc _ hf).continuous (H.op_bound hf) (H.curve_of hf)

theorem moving {s : ℝ} (hs : s ∈ seg) :
    Tendsto (fun p => (X p).law) (along s) (𝓝 (read X s)) := by
  refine (tendsto_iff_ultrafilter ..).mpr ?_
  intro U hu
  have hh : Controlled U X := H.reindex (y := id) (hu.trans (along_whole s))
  have ht := Controlled.limit U hh
  have he : limUnder U (fun i => (X i).law) = read X s := by
    apply ProbabilityMeasure.toMeasure_injective
    apply measure_ext_smooth
    intro f hf
    have hg := Probe.test hf
    exact tendsto_nhds_unique (hh.test ht hf.cont hg.basic.poly)
      (((H.inc f hg).moving (H.op_bound hg) (H.curve_of hg) hs).mono_left hu)
  rw [← he]
  exact ht

theorem deriv {s : ℝ} {z : F} (hs : s ∈ middle)
    (ha : Tendsto a (along s) (𝓝 z)) (hf : Probe f) :
    HasDerivAt (fun s => mean (read X s) f) (mean (read X s) (fun p => op f (z,p))) s := by
  have ht := Ioo_subset_Icc_self hs
  have : NeBot (along s) := (node_along ht).neBot
  have hc : Controlled (along s) X := H.reindex (y := id) (along_whole s)
  exact (H.inc _ hf).derivative (H.curve_of hf) hs
    (hc.vary (H.moving ht) ha (H.regular _ hf))

end ArrayLaw
end Mesh
end KineticCanards.Response
