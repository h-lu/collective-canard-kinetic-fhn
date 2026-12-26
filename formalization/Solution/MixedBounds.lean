module
public import Solution.SampleTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounding a mixed functional requires only the second moment of its prefactor. -/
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

open Tests

def Mixed (μ : ProbabilityMeasure E) (X R : E → ℝ) (f : ℝ → ℝ) :=
  mean μ (fun p => R p*f (X p))

theorem Scale.mixed (H : Scale l Y X (fun _ => 1))
    (hz : ∀ᶠ i in l, Moderate (Z i)) (hg : (fun i => mean (Y i) (fun p => Z i p^2)) =O[l]
      fun i => d i^2) :
    OnTests l (fun i => Mixed (Y i) (X i) (Z i)) d := by
  apply OnTests.of_eval
  intro s hs
  let h := across_fst l (fun _ => (univ : Set s))
  have hu := (H.comp h).bundled (Bundle.reindex hs Prod.snd)
  have hv := hg.comp_tendsto h
  have hi : (fun i => mean (Y i.1) (fun p => ((i.2 : s).val (X i.1 p))^2))
      =O[across l (fun _ => (univ : Set s))] fun _ => (1:ℝ) := by simpa using hu.sq
  apply order_of_square
  refine IsBigO.trans (IsBigO.by_pos ?_) (hv.right_order hi)
  filter_upwards [hu.full,h.eventually hz,hu.regular] with i hi hg hu
  exact ⟨sq_nonneg _,hi.cauchy hg hu⟩

theorem Scale.mixed_test (H : Scale l Y X (fun _ => 1)) (G : Scale l Y Z d) :
    OnTests l (fun i => Mixed (Y i) (X i) (Z i)) d :=
  H.mixed G.regular G.sq

theorem Scale.mixed_change {R : ι → E → ℝ} (H : Scale l Y X (fun _ => 1))
    (G : Scale l Y Z (fun _ => 1)) (hd : Scale l Y (fun i p => X i p-Z i p) d)
    (hr : Scale l Y R w) :
    OnTests l (fun i f => Mixed (Y i) (X i) (R i) f-Mixed (Y i) (Z i) (R i) f)
      (fun i => w i*d i) := by
  apply OnTests.of_eval
  intro s hs
  let h := across_fst l (fun _ => (univ : Set s))
  have he := (H.comp h).change (G.comp h) (hd.comp h)
    (φ := fun p => p.2.val) ⟨s,hs,Eventually.of_forall fun p => p.2.property⟩
  refine ((hr.comp h).mul he).avg.congr' ?_ .rfl
  filter_upwards [he.full,(hr.comp h).regular,(H.comp h).regular,(G.comp h).regular]
    with p hp hr hx hz
  have hf := (hs.nice p.2.property).moderate
  unfold Mixed
  rw [← hp.sub (hr.mul (hx.comp hf)) (hr.mul (hz.comp hf))]
  exact mean_congr _ fun _ => mul_sub .. 

theorem Scale.mixed_diff {R S : ι → E → ℝ} (H : Scale l Y X (fun _ => 1))
    (G : Scale l Y Z (fun _ => 1)) (hd : Scale l Y (fun i p => X i p-Z i p) d)
    (hr : ∀ᶠ i in l, Moderate (R i)) (hs : Scale l Y S (fun _ => 1))
    (he : (fun i => mean (Y i) (fun p => (R i p-S i p)^2)) =O[l] fun i => e i^2)
    (hh : d =O[l] e) :
    OnTests l (fun i f => Mixed (Y i) (X i) (R i) f-Mixed (Y i) (Z i) (S i) f) e := by
  have hi := H.mixed_change G hd hs
  simp only [one_mul] at hi
  have hx := H.mixed (Z := fun i p => R i p-S i p)
    ((hr.and hs.regular).mono fun _ h => h.1.sub h.2) he
  refine (hx.add (hi.trans hh)).congr ?_
  filter_upwards [H.full,H.regular,hr,hs.regular] with i hf hx hu hv
  intro f hh
  have ha := hx.comp hh.moderate
  have hz : Mixed (Y i) (X i) (fun p => R i p-S i p) f =
      Mixed (Y i) (X i) (R i) f-Mixed (Y i) (X i) (S i) f := by
    unfold Mixed
    rw [← hf.sub (hu.mul ha) (hv.mul ha)]
    exact mean_congr _ fun _ => sub_mul ..
  rw [hz]; ring

end KineticCanards.Response
