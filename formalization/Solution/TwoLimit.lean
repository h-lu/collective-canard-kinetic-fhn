module
public import Solution.TwoIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Couplings at two times for one segment of the limiting evolution. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Mesh
namespace Two
variable {u : Slice} {i n j k : ℕ} {s : ℝ}

def betweenCloud (K b : ℝ) (u : Slice) (i : ℕ) (s t : ℝ) (n : ℕ) :=
  chain K b u i n (node n s).2 (node n t).2

def coupling (K b : ℝ) (u : Slice) (i : ℕ) (s t : ℝ) :=
  limUnder fine (fun n => (betweenCloud K b u i s t n).law)

theorem bound (P : Params K b) (H : u.path.Valid) (i : ℕ) (s : ℝ) (ht : t ∈ seg) :
    Controlled fine (betweenCloud K b u i s t) := by
  intro a
  obtain ⟨C,hc,h⟩ := control P H i a
  refine ⟨C,hc,?_⟩
  filter_upwards [across_iff.mp (across_iff.mp h)] with n hn
  exact hn _ (node_good n ht) _ trivial

theorem fixed (P : Params K b) (H : u.path.Valid) (i : ℕ) (s : ℝ) (ht : t ∈ seg) :
    Tendsto (fun n => (betweenCloud K b u i s t n).law) fine (𝓝 (coupling K b u i s t)) :=
  Controlled.limit ultra (bound P H i s ht)

theorem full (P : Params K b) (H : u.path.Valid) (i : ℕ) (s : ℝ) (ht : t ∈ seg) :
    Full (coupling K b u i s t) := (bound P H i s ht).full (fixed P H i s ht)

theorem marginal {T : Duo → Plane} {a : ℝ} (P : Params K b) (H : u.path.Valid)
    (ha : a ∈ seg) (ht : t ∈ seg) (hT : Moderate T)
    (he : ∀ n f, (betweenCloud K b u i s t n).avg (fun p => f (T p)) =
      (u.cloud K b i (node n a)).avg f) :
    MeasurePreserving T (coupling K b u i s t).toMeasure (u.law K b i a).toMeasure := by
  have hh := hT.cont.measurable
  refine ⟨hh,?_⟩
  apply measure_ext_smooth
  intro f hf
  rw [integral_map hh.aemeasurable hf.cont.aestronglyMeasurable]
  have hg := hT.comp (Probe.test hf).basic
  have h₁ := (bound P H i s ht).test (fixed P H i s ht) hg.cont hg.poly
  have hw := (node_along ha).mono_right (along_whole a)
  have hv := Safe.control H.small.1 (hw.eventually (u.safe P H i))
  have h₂ := hv.test (u.fixed P H i ha) hf.cont (Probe.test hf).basic.poly
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n => he n f)) h₂

theorem ordered (n : ℕ) (hst : s ≤ t) : (node n s).2 ≤ (node n t).2 :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ (n:ℝ)+1))

theorem first (P : Params K b) (H : u.path.Valid) (i : ℕ) (hs : s ∈ seg) (ht : t ∈ seg)
    (hst : s ≤ t) :
    MeasurePreserving Prod.fst (coupling K b u i s t).toMeasure (u.law K b i s).toMeasure := by
  refine marginal P H hs ht Moderate.identity.fst ?_
  intro n f
  rw [betweenCloud,(marginals ..).1 f,min_eq_right (ordered n hst)]
  rfl

theorem second (P : Params K b) (H : u.path.Valid) (i : ℕ) (s : ℝ) (ht : t ∈ seg) :
    MeasurePreserving Prod.snd (coupling K b u i s t).toMeasure (u.law K b i t).toMeasure :=
  marginal P H ht ht Moderate.identity.snd fun n f =>
    (marginals K b u i n (node n s).2 (node n t).2).2 f

theorem increment (P : Params K b) (H : u.path.Valid) (i : ℕ) (a : Fin 2) :
    ∃ B > 0, ∀ s ∈ seg, ∀ t ∈ seg, s ≤ t →
      mean (coupling K b u i s t) (gap a) ≤ (t-s)*B := by
  obtain ⟨B,hb,he⟩ := estimate P H i (probe a) (fun p => by simp [gap])
  refine ⟨B,hb,fun s hs t ht hst => ?_⟩
  have h := (probe a).basic
  refine le_of_tendsto_of_tendsto
    ((bound P H i s ht).test (fixed P H i s ht) h.cont h.poly)
    (((node_time ht).sub (node_time hs)).mul_const B) ?_
  filter_upwards [he] with n hn
  exact hn _ _ (ordered n hst) (node_good n ht)

end Two
end KineticCanards.Response
