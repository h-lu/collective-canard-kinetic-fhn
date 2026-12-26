module
public import Solution.MomentControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Limits in all moment orders and time-dependent tests for weak equations. -/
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
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {μ : ProbabilityMeasure E} {ν : ι → ProbabilityMeasure E} {f g : E → ℝ} {B : ℝ}

variable {Y : ι → ProbabilityMeasure E} {X Z : ι → E → ℝ} {d e a w : ι → ℝ}

variable [NormedSpace ℝ E] {P : ℝ → ProbabilityMeasure E}
variable {A B : ℝ → E → ℝ} {L : E →L[ℝ] ℝ} {s : ℝ}


structure Vanish (l : Filter ι) (Y : ι → ProbabilityMeasure E) (X : ι → E → ℝ) : Prop where
  small : ∃ d, Tendsto d l (𝓝 (0:ℝ)) ∧ Scale l Y X d

structure Near (l : Filter ι) (Y : ι → ProbabilityMeasure E) (X : ι → E → ℝ) (f : E → ℝ) : Prop where
  bound : Scale l Y X (fun _ => 1)
  diff : Vanish l Y (fun i z => X i z-f z)

namespace Vanish
omit [NormedSpace ℝ E]

omit [BorelSpace E] in
theorem zero (h : ∀ᶠ i in l, Full (Y i)) : Vanish l Y (fun _ _ => 0) :=
  ⟨fun _ => 0,tendsto_const_nhds,Scale.scalar h (isBigO_refl ..)⟩

omit [BorelSpace E] in
theorem bound (H : Vanish l Y X) : Scale l Y X (fun _ => 1) := by
  obtain ⟨d,hd,h⟩ := H.small
  exact h.trans (hd.isBigO_one _)

omit [BorelSpace E] in
theorem neg (H : Vanish l Y X) : Vanish l Y (fun i z => -X i z) := by
  obtain ⟨d,hd,h⟩ := H.small
  exact ⟨d,hd,h.neg⟩

theorem add (H : Vanish l Y X) (G : Vanish l Y Z) :
    Vanish l Y (fun i z => X i z+Z i z) := by
  obtain ⟨d,hd,h⟩ := H.small
  obtain ⟨e,he,g⟩ := G.small
  refine ⟨fun i => |d i|+|e i|,by simpa using hd.abs.add he.abs,?_⟩
  exact (h.trans (IsBigO.by_abs (Eventually.of_forall fun _ => le_add_of_nonneg_right (abs_nonneg _)))).add
    (g.trans (IsBigO.by_abs (Eventually.of_forall fun _ => le_add_of_nonneg_left (abs_nonneg _))))

theorem mul (H : Vanish l Y X) (G : Scale l Y Z (fun _ => 1)) :
    Vanish l Y (fun i z => X i z*Z i z) := by
  obtain ⟨d,hd,h⟩ := H.small
  exact ⟨d,hd,h.times G⟩

omit [BorelSpace E] in
theorem congr (H : Vanish l Y X) (he : ∀ᶠ i in l, ∀ z, X i z = Z i z) : Vanish l Y Z := by
  obtain ⟨d,hd,h⟩ := H.small
  exact ⟨d,hd,h.congr he⟩

theorem avg (H : Vanish l Y X) : Tendsto (fun i => mean (Y i) (X i)) l (𝓝 0) := by
  obtain ⟨d,hd,h⟩ := H.small
  exact h.avg.trans_tendsto hd

end Vanish

namespace Near
omit [NormedSpace ℝ E]
theorem stable (H : Scale l Y (fun _ => f) (fun _ => 1)) : Near l Y (fun _ => f) f :=
  ⟨H,by simpa only [sub_self] using Vanish.zero H.full⟩
theorem base (H : Near l Y X f) : Scale l Y (fun _ => f) (fun _ => 1) :=
  (H.bound.sub H.diff.bound).congr (Eventually.of_forall fun _ _ => sub_sub_cancel ..)

theorem add (H : Near l Y X f) (G : Near l Y Z g) : Near l Y (fun i z => X i z+Z i z)
    (fun z => f z+g z) :=
  ⟨H.bound.add G.bound,(H.diff.add G.diff).congr (Eventually.of_forall fun _ _ => by ring)⟩
theorem sub (H : Near l Y X f) (G : Near l Y Z g) : Near l Y (fun i z => X i z-Z i z)
    (fun z => f z-g z) :=
  ⟨H.bound.sub G.bound,(H.diff.add G.diff.neg).congr (Eventually.of_forall fun _ _ => by ring)⟩
theorem mul (H : Near l Y X f) (G : Near l Y Z g) : Near l Y (fun i z => X i z*Z i z)
    (fun z => f z*g z) :=
  ⟨H.bound.times G.bound,((H.diff.mul G.bound).add (G.diff.mul H.base)).congr
    (Eventually.of_forall fun _ _ => by ring)⟩

omit [BorelSpace E] in
theorem scalar (h : ∀ᶠ i in l, Full (Y i)) (hd : Tendsto d l (𝓝 x)) :
    Near l Y (fun i _ => d i) (fun _ => x) :=
  ⟨Scale.scalar h (hd.isBigO_one _),
    ⟨fun i => d i-x,by simpa using hd.sub_const x,Scale.scalar h (isBigO_refl ..)⟩⟩

theorem congr (H : Near l Y X f) (he : ∀ᶠ i in l, ∀ z, X i z = Z i z)
    (hg : ∀ z, f z = g z) : Near l Y Z g :=
  ⟨H.bound.congr he,H.diff.congr (he.mono fun _ h z => by rw [h,hg])⟩

theorem avg (H : Near l Y X f) (h : Tendsto (fun i => mean (Y i) f) l (𝓝 x)) :
    Tendsto (fun i => mean (Y i) (X i)) l (𝓝 x) := by
  apply tendsto_of_sub_tendsto_zero _ h
  apply H.diff.avg.congr'
  filter_upwards [H.bound.full,H.bound.regular,H.base.regular] with i hi hi' hf
  exact hi.sub hi' hf

end Near
end KineticCanards.Response
