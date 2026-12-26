module
public import Solution.FrozenPast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Loss of the homogeneous past in the static problem and the small nonlinear feedback. -/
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

theorem slope_bound (D : Frame) :
    ∃ M > 0, ∀ ν : ProbabilityMeasure Plane, Costs 0 ν → ∀ f ∈ D.ball,
      |mean ν (fun p => deriv f (U p))| ≤ M := by
  obtain ⟨M,hm,he⟩ := uniform (Bundle.slope D.box).range
  exact ⟨M,hm,fun ν hv f hf => he ν hv _ ⟨⟨_,hf⟩,rfl⟩⟩

namespace StaticPath
variable (H : StaticPath K b σ x c μ)
include H

theorem estimate (hf : Nice f) (hg : Fits D f) (ha : 0 ≤ B)
    (hp : ∀ i, ∀ t ∈ seg, ∀ f ∈ D.ball, flux K σ x μ i t f ≤ B) (i : ℕ) (ht : t ∈ seg) :
    |deviation K σ x μ i t f| ≤ B := by
  let I := {h // Short h} × D.ball
  have he : Bundle (fun p : I => error p.1.val (Static.field K σ x) p.2.val) :=
    error_bundle (Bundle.reindex H.nice (fun _ : I => ())) (fun _ => H.field)
      (fun p => p.1.property) (D.box.bundle (fun p => p.2.property))
  obtain ⟨R,hr,hR⟩ := H.bounded he.range
  obtain ⟨M,_,hM⟩ := H.bounded D.box
  have hw : Weight c (fun _ _ => 1) := by
    refine ⟨⟨1,zero_lt_one,fun _ _ _ => le_rfl⟩,fun _ => rfl,
      fun _ => continuousOn_const,fun j s hs => ⟨0,hasDerivAt_const _ _,?_⟩⟩
    have := Tests.Long.pos H.long j (Ioo_subset_Icc_self hs)
    rw [abs_zero]; positivity
  have H₀ : Propagation D c (fun _ _ => 1) (fun _ _ => Static.field K σ x)
      (deviation K σ x μ) (flux K σ x μ) B R := by
    refine ⟨H.long,hw,fun j _ hs => H.zero j hs,fun _ _ _ => ⟨H.nice,K,x,σ,H.field⟩,?_,
      fun _ hh => H.flow (D.box.nice hh),⟨M,fun j s hs g hh =>
        (le_abs_self _).trans (hM j s hs g hh)⟩,?_,?_,ha,hr⟩
    · intro g _ j
      simp only [deviation,read,H.evolves.glue j]
    · intro j s hs g hh
      rw [mul_one]; exact hp j s hs g hh
    intro j s hs g hh k hk
    rw [mul_one]
    exact hR _ _ hs _ ⟨(⟨k,hk⟩,⟨_,hh⟩),rfl⟩
  simpa using H₀.estimate i ht hf hg

theorem cancel (hu : Uncut (path σ x c) μ)
    (hfit : Fits D (fun z => Poisson.H ((σ,x),z))) (hC : 0 < C)
    (hd : ∀ ν : ProbabilityMeasure Plane, Costs 0 ν → ∀ f ∈ D.ball,
      |mean ν (fun p => deriv f (U p))| ≤ C)
    (hs : |σ| * C < 1) : ∀ i, ∀ t ∈ seg, force K σ x μ i t = 0 := by
  let F := fun i t => |force K σ x μ i t|
  have hb : BoundedAbove F :=
    ⟨1+|Tilt.center K (σ,x)|,fun i t _ =>
      (abs_add_le ..).trans (add_le_add (sat_bound _) le_rfl)⟩
  have hn := (abs_nonneg _).trans (hb.le 0 (by simp : (0:ℝ) ∈ seg))
  change 0 ≤ high F at hn
  have hp : ∀ i, ∀ t ∈ seg, ∀ f ∈ D.ball, flux K σ x μ i t f ≤ high F*C := by
    intro i t ht g hg
    refine (le_abs_self _).trans ?_
    rw [flux,abs_mul,abs_neg]
    exact mul_le_mul (hb.le i ht) (hd _ (H.evolves.cost _ _ ht) _ hg) (abs_nonneg _) hn
  have he : high F ≤ |σ| * C * high F := by
    refine high_le fun i t ht => ?_
    have ha := H.estimate (nice_regular Poisson.regular_H _) hfit (mul_nonneg hn hC.le) hp i ht
    have hq : Reference.law K (σ,x) (fun z => Poisson.H ((σ,x),z)) = Tilt.correction K (σ,x) :=
      (Poisson.E_congr K (fun _ => rfl)).trans (Poisson.H_mean H.strong _)
    have hj : force K σ x μ i t = σ*deviation K σ x μ i t (fun z => Poisson.H ((σ,x),z)) := by
      have hy : feedbackLaw σ x (μ i t) = σ*mean (μ i t) (cubic σ x) := hu i t ht
      rw [force,hy,Tilt.center_correction H.strong,deviation,hq]
      unfold read cubic U
      ring
    unfold F
    rw [hj,abs_mul,mul_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have hz : high F ≤ 0 := le_of_not_gt fun h => (mul_lt_of_lt_one_left h hs).not_ge he
  exact fun i t ht => abs_nonpos_iff.mp ((hb.le i ht).trans hz)

theorem identify (he : ∀ i, ∀ t ∈ seg, force K σ x μ i t = 0)
    (i : ℕ) (ht : t ∈ seg) (hf : Nice f) :
    read μ i t f = Reference.law K (σ,x) f := by
  obtain ⟨D,hD⟩ := Bundle.frame hf
  apply sub_eq_zero.mp
  exact abs_nonpos_iff.mp (H.estimate hf (hD ()) le_rfl (by
    intro j s hs g _
    simp [flux,he j s hs]) i ht)

end StaticPath
end Static
end KineticCanards.Response
