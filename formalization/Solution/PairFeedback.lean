module
public import Solution.PairLoads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Second-order voltage control suffices to estimate the feedback difference. -/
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
variable {X Y : ι → Slice} {d e : ι → ℝ} {i : ℕ}


theorem square_test [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : ι → ProbabilityMeasure E} {f g : ι → E → ℝ}
    (hf : Scale l μ f (fun _ => 1)) (hg : Scale l μ g (fun _ => 1))
    (hs : (fun i => mean (μ i) (fun p => f i p^2)) =O[l] fun i => d i^2) :
    (fun i => mean (μ i) (fun p => f i p*g i p)) =O[l] d := by
  apply order_of_square
  have he : (fun i => mean (μ i) (fun p => g i p^2)) =O[l] fun _ => (1:ℝ) := by simpa using hg.sq
  refine IsBigO.trans (IsBigO.by_pos ?_) (hs.right_order he)
  filter_upwards [hf.full,hf.regular,hg.regular] with i hi hu hv
  exact ⟨sq_nonneg _,hi.cauchy hu hv⟩

theorem Good.input_eq (H : Good l K b X) : ∀ᶠ p in zone l,
    forceIn K b X p = mean (marginal K b X p) (fun z =>
      lift (sigma X) p * cubic (lift (sigma X) p) (stateX X p) z) := by
  refine zone_iff.mpr (H.uncut.mono ?_)
  intro y h i s hs
  rw [mean_mul]
  exact h i s hs

theorem Close.feedback (H : Close l K b X Y d)
    (hs : (fun p => mean (joint K b X Y p) (fun z => gapU z^2)) =O[zone l]
      fun p => (lift d p)^2) :
    disturbance K b X Y =O[zone l] lift d := by
  have ha := H.amplitudes.times H.heights
  have hb := H.amplitudes.times H.amplitudes
  have h₁ := (((Scale.scalar H.full ha.gap).times (H.leftU.bpow 2)).add
    (((Scale.scalar H.full hb.gap).times (H.leftU.bpow 3)).mul_const (1/3))).neg
  have h₂ := (((Scale.scalar H.full ha.snd).times (H.leftU.add H.rightU)).add
    (((Scale.scalar H.full hb.snd).times (((H.leftU.bpow 2).add (H.leftU.times H.rightU)).add
      (H.rightU.bpow 2))).mul_const (1/3))).neg
  refine (h₁.avg.add (square_test H.boundU h₂ hs)).congr' ?_ .rfl
  filter_upwards [H.first,H.second,H.fst.input_eq,H.snd.input_eq,H.full,h₁.regular,h₂.regular]
    with p h₃ h₄ h₅ h₆ hp hx hy
  have hm (x σ : ℝ) : Moderate (fun z : Plane => σ*cubic σ x z) :=
    (Moderate.const _).mul (cubic_bound Moderate.identity (Moderate.const _) _)
  rw [disturbance,h₅,h₆,← mean_preserved h₃ (hm _ _).cont,← mean_preserved h₄ (hm _ _).cont,
    ← hp.sub ((show Moderate (Prod.fst : Duo → Plane) from Probe.linear_bound fstL).comp (hm _ _))
      ((show Moderate (Prod.snd : Duo → Plane) from Probe.linear_bound sndL).comp (hm _ _)),
    ← hp.add hx ((Probe.linear_bound gapU).mul hy)]
  apply mean_congr
  intro z
  simp only [gapU_apply,cubic,Poisson.H,U]
  ring

end KineticCanards.Response
