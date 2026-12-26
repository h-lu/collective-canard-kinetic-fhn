module
public import Solution.TapeEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Static voltage equation on a past of arbitrary time changes. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
namespace Static
variable {c : Signal ℝ} {μ : Track} {i : ℕ} {B C : ℝ}
variable {f g : ℝ → ℝ} {D : Frame}

def path (σ x : ℝ) (c : Signal ℝ) : Path := ⟨0,σ,c,fun _ _ => x⟩

def read (μ : Track) (i : ℕ) (t : ℝ) (f : ℝ → ℝ) :=
  mean (μ i t) (fun p => f (U p))

def deviation (K σ x : ℝ) (μ : Track) (i : ℕ) (t : ℝ) (f : ℝ → ℝ) :=
  read μ i t f - Reference.law K (σ,x) f
def force (K σ x : ℝ) (μ : Track) (i : ℕ) (t : ℝ) :=
  feedbackLaw σ x (μ i t)+Tilt.center K (σ,x)
def flux (K σ x : ℝ) (μ : Track) (i : ℕ) (t : ℝ) (f : ℝ → ℝ) :=
  -(force K σ x μ i t)*read μ i t (deriv f)

def field (K σ x : ℝ) := fun z => Poisson.A K ((σ,x),z)

structure StaticPath (K b σ x : ℝ) (c : Signal ℝ) (μ : Track) : Prop where
  evolves : Evolves K b (path σ x c) μ
  long : Long c
  field : Tests.Field (Static.field K σ x) K x σ

theorem uniform {s : Set (ℝ → ℝ)} (hs : Box s) :
    ∃ M > 0, ∀ ν : ProbabilityMeasure Plane, Costs 0 ν → ∀ f ∈ s,
      |mean ν (fun p => f (U p))| ≤ M := by
  let I := {ν : ProbabilityMeasure Plane // Costs 0 ν} × s
  have h : Scale (⊤ : Filter I) (fun i => i.1.val) (fun _ => U) (fun _ => 1) := by
    refine ⟨Eventually.of_forall fun i => i.1.property.full,
      Eventually.of_forall fun _ => probeU.basic,fun n => ?_⟩
    simp only [one_pow]
    exact IsBigO.by_const (C := ceiling n) (Eventually.of_forall fun i =>
      (abs_of_nonneg (mean_rpow_nonneg ..)).trans_le (i.1.property.voltage n))
  obtain ⟨M,hm,he⟩ := (h.bundled (Bundle.reindex hs Prod.snd)).avg.fixed_bound
  refine ⟨M,hm,fun ν hv f hf => ?_⟩
  exact eventually_top.mp he (⟨ν,hv⟩,⟨f,hf⟩)

namespace StaticPath
variable (H : StaticPath K b σ x c μ)
include H

theorem strong : 128 ≤ K := H.evolves.params.strong

theorem nice : Nice (Static.field K σ x) := nice_regular (Poisson.regular_A H.strong) _

theorem zero (i : ℕ) (ht : t ∈ seg) : ZeroMass (deviation K σ x μ i t) := by
  have hm := (H.evolves.cost i t ht).full
  have hi : Acts (read μ i t) :=
    ⟨fun hf hg => hm.add (probeU.basic.comp hf.moderate) (probeU.basic.comp hg.moderate),
      fun r _ _ => mean_mul _ _ _⟩
  refine ⟨hi.minus (Reference.law_acts H.strong _),fun a => ?_⟩
  simp [deviation,read,Reference.law_const H.strong]

theorem bounded {s : Set (ℝ → ℝ)} (hs : Box s) :
    ∃ M ≥ 0, ∀ i, ∀ t ∈ seg, ∀ f ∈ s, |deviation K σ x μ i t f| ≤ M := by
  obtain ⟨C,hc,hg⟩ := uniform hs
  obtain ⟨M,hm,he⟩ := Reference.uniform H.strong (Poisson.constant 1) hs
    (isCompact_singleton (x := (σ,x)))
  refine ⟨C+M,by positivity,fun i t ht f hf => ?_⟩
  rw [deviation,Reference.law_eq]
  exact (abs_sub _ _).trans (add_le_add (hg _ (H.evolves.cost i _ ht) f hf)
    (he _ (mem_singleton _) f hf))

theorem flow (hf : Nice f) (i : ℕ) :
    Runs (c i) (fun t => deviation K σ x μ i t f)
      (fun t => deviation K σ x μ i t (oper (Static.field K σ x) f)+flux K σ x μ i t f) := by
  have hv : Probe (fun z => f (U z)) := hf.probe.comp (axis 0)
  have he := H.evolves.eqn i _ hv
  refine ⟨he.cont.sub continuousOn_const,fun t ht => ?_⟩
  have hm := (H.evolves.cost i t (Ioo_subset_Icc_self ht)).full
  refine ((he.deriv t ht).sub_const (Reference.law K (σ,x) f)).congr_deriv ?_
  have h₁ := probeU.basic.comp (H.nice.oper hf).moderate
  have h₂ := (Moderate.const (force K σ x μ i t)).mul (probeU.basic.comp hf.slope.moderate)
  have hq : Reference.law K (σ,x) (oper (Static.field K σ x) f) = 0 :=
    Reference.law_generator H.strong _ hf
  simp only [deviation,hq,sub_zero,read,flux,neg_mul,← sub_eq_add_neg]
  rw [← mean_mul _ (force K σ x μ i t)]
  rw [← hm.sub h₁ h₂]
  apply congrArg (c i t * ·)
  apply mean_congr
  intro p
  have hz : test 0 f = fun p => f (U p) := by ext p; simp [test]
  simpa [hz,test,generator,input,path,force] using!
    mixed_generator 0 hf K b 0 σ x (feedbackLaw σ x (μ i t)) p

end StaticPath
end Static
end KineticCanards.Response
