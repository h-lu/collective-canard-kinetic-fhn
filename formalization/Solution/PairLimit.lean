module
public import Solution.PairAgreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The synchronized limit has the prescribed marginals. Marginalization commutes with taking the limit. -/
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
namespace Pair
variable {u v : Slice} {i : ℕ}


theorem glued_joint (P : Params K b) (H : u.path.Valid) (G : v.path.Valid) :
    glued (law K b u v) := by
  intro i
  have ha := (array P H G (i+1)).fixed (by simp : (1:ℝ) ∈ seg)
  have hb := (array P H G i).fixed (by simp : (0:ℝ) ∈ seg)
  refine tendsto_nhds_unique (ha.congr' ?_) hb
  filter_upwards [reaches u v (i+1)] with n hn
  rw [node_zero,node_one]
  unfold joint
  rw [Mesh.join _ (origin u v) _ (show i < origin u v n from hn)]

theorem marginal {w : Slice} {T : Duo → Plane} (P : Params K b) (H : u.path.Valid)
    (G : v.path.Valid) (U : w.path.Valid) (hT : Moderate T)
    (he : ∀ᶠ m in whole, ∀ f, (joint K b u v i m).avg (fun p => f (T p)) =
      (w.cloud K b i m).avg f) (ht : t ∈ seg) :
    MeasurePreserving T (law K b u v i t).toMeasure (w.law K b i t).toMeasure := by
  have hh := hT.cont.measurable
  refine ⟨hh,?_⟩
  apply measure_ext_smooth
  intro f hf
  rw [integral_map hh.aemeasurable hf.cont.aestronglyMeasurable]
  have h₁ := array P H G i
  have h₂ := hT.comp (Probe.test hf).basic
  have h₃ := (h₁.node_control ht).test (h₁.fixed ht) h₂.cont h₂.poly
  have hw := (node_along ht).mono_right (along_whole t)
  have hv := Safe.control U.small.1 (hw.eventually (w.safe P U i))
  have h₄ := hv.test (w.fixed P U i ht) hf.cont (Probe.test hf).basic.poly
  exact tendsto_nhds_unique (h₃.congr' ((hw.eventually he).mono fun _ hi => hi f)) h₄

theorem first (P : Params K b) (H : u.path.Valid) (G : v.path.Valid) (i : ℕ) (ht : t ∈ seg) :
    MeasurePreserving Prod.fst (law K b u v i t).toMeasure (u.law K b i t).toMeasure :=
  marginal P H G H Moderate.identity.fst
    ((eventually_agree K b u v i).mono fun _ hm => hm.left) ht

theorem second (P : Params K b) (H : u.path.Valid) (G : v.path.Valid) (i : ℕ) (ht : t ∈ seg) :
    MeasurePreserving Prod.snd (law K b u v i t).toMeasure (v.law K b i t).toMeasure :=
  marginal P H G G Moderate.identity.snd
    ((eventually_agree K b u v i).mono fun _ hm => hm.right) ht

end Pair

theorem mean_preserved [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] {μ : ProbabilityMeasure E}
    {ν : ProbabilityMeasure F} {T : E → F} (h : MeasurePreserving T μ.toMeasure ν.toMeasure)
    {f : F → ℝ} (hf : Continuous f) : mean μ (fun p => f (T p)) = mean ν f := by
  unfold mean
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

theorem cubic_bound [NormedAddCommGroup E] {p : E → Plane} {y : E → ℝ}
    (hp : Moderate p) (hy : Moderate y) (σ : ℝ) : Moderate (fun z => cubic σ (y z) (p z)) :=
  (hy.neg.mul ((hp.coord 0).pow 2)).sub ((Moderate.const (σ/3)).mul ((hp.coord 0).pow 3))

def feedbackLaw (σ x : ℝ) (μ : ProbabilityMeasure Plane) := sat (σ*mean μ (cubic σ x))
def Slice.actual (w : Slice) (K b : ℝ) (i : ℕ) (t : ℝ) : Env :=
  (w.input.c i t,w.input.x i t,feedbackLaw w.input.σ (w.input.x i t) (w.law K b i t))

namespace Pair
variable {u v : Slice} {i : ℕ}

theorem env_limit {w : Slice} {T : Duo → Plane} (P : Params K b) (H : u.path.Valid)
    (G : v.path.Valid) (U : w.path.Valid) (hT : Moderate T)
    (he : ∀ᶠ m in whole, ∀ f, (joint K b u v i m).avg (fun p => f (T p)) =
      (w.cloud K b i m).avg f) (ht : t ∈ seg) :
    Tendsto (w.env K b i) (along t) (𝓝 (w.actual K b i t)) := by
  have : NeBot (along t) := (node_along ht).neBot
  have hm := marginal P H G U hT he ht
  have ha := array P H G i
  have hc : Controlled (along t) (joint K b u v i) := ha.reindex (y := id) (along_whole t)
  have hs : Tendsto time (along t) (𝓝[seg] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨mesh_time t,whole_mem.filter_mono (along_whole t)⟩
  have hu := U.offset w.skip
  have hx := (hu.mean i t ht).tendsto.comp hs
  have hf : Moderate (fun p : ℝ × Duo => cubic w.input.σ p.1 (T p.2)) :=
    cubic_bound (Moderate.identity.snd.comp hT) Moderate.identity.fst _
  have hv := hc.vary (ha.moving ht) hx hf
  have hw : Tendsto (fun m => (w.cloud K b i m).avg (cubic w.input.σ (w.input.x i (time m))))
      (along t) (𝓝 (mean (w.law K b i t) (cubic w.input.σ (w.input.x i t)))) := by
    have hg : Continuous (cubic w.input.σ (w.input.x i t)) :=
      (cubic_bound Moderate.identity (Moderate.const _) _).cont
    rw [← mean_preserved hm hg]
    exact hv.congr' ((he.filter_mono (along_whole t)).mono fun _ hh => hh _)
  exact ((hu.clock i t ht).tendsto.comp hs).prodMk_nhds
    (hx.prodMk_nhds (sat_cont.continuousAt.tendsto.comp (hw.const_mul w.input.σ)))

theorem setting_limit (P : Params K b) (H : u.path.Valid) (G : v.path.Valid) (i : ℕ) (ht : t ∈ seg) :
    Tendsto (setting K b u v i) (along t) (𝓝 (0,u.actual K b i t,v.actual K b i t)) := by
  have hh := eventually_agree K b u v i
  have h₁ := env_limit P H G H Moderate.identity.fst (hh.mono fun _ hi => hi.left) ht
  have h₂ := env_limit P H G G Moderate.identity.snd (hh.mono fun _ hi => hi.right) ht
  have he := (Mesh.zero.comp (mesh_fst t)).sqrt
  rw [sqrt_zero] at he
  exact he.prodMk_nhds (h₁.prodMk_nhds h₂)

end Pair
end KineticCanards.Response
