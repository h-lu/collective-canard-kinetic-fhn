module
public import Solution.WeightedFeedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Closing a feedback loop driven by the centered cubic, for either lag or derivative of lag. -/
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
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}


def response (X : ι → Slice) (M : Zone ι → Action) (p : Zone ι) :=
  M p (fun u => Poisson.H (env X p,u))

def remainderS (X : ι → Slice) (M : Zone ι → Action) (g : Zone ι → ℝ) (p : Zone ι) :=
  g p-response X M p

def sourceS (K b : ℝ) (X : ι → Slice) (M N : Zone ι → Action) (g : Zone ι → ℝ)
    (p : Zone ι) (f : ℝ → ℝ) :=
  forcing K X M N p f + lift (sigma X) p*g p*mix K b X 0 p (deriv f)

structure Loop (l : Filter ι) (K b : ℝ) (X : ι → Slice) (M N : Zone ι → Action)
    (g W : Zone ι → ℝ) : Prop where
  good : Good l K b X
  weight : Weighted l X W
  equation : Balanced l X M N
  finite : FinitePast l g
  error : remainderS X M g =O[zone l] W
  source : OnTests (zone l) (sourceS K b X M N g) W

variable {g₁ g₂ : Zone ι → ℝ}

namespace Loop
variable (H : Loop l K b X M N g₁ W)
include H

theorem estimate : g₁ =O[zone l] W := by
  have ht : g₁ =O[zone l] fun p => W p*lift (fun _ => 1) p := by
    apply H.weight.control H.finite H.good.small
    intro e he hd
    have hw : W =O[zone l] fun p => W p*lift e p := by
      simpa only [Function.comp_def,mul_one] using!
        (isBigO_refl W (zone l)).mul (he.comp_tendsto (initial l))
    have hf := (H.source.trans hw).sub (H.good.gamma.slope.mul hd)
    have hu : OnTests (zone l) M (fun p => W p*lift e p) := by
      apply propagate H.good H.weight H.equation.bounded H.equation.zero H.equation.along
      exact hf.congr (Eventually.of_forall fun _ _ _ => add_sub_cancel_right ..)
    exact ((H.error.trans hw).add (hu.on (inBox_regular Poisson.regular_H H.good.env_bound))).congr
      (fun _ => sub_add_cancel ..) (fun _ => rfl)
  simpa [lift] using ht

theorem forcing_bound : OnTests (zone l) (forcing K X M N) W :=
  (H.source.sub (H.good.gamma.slope.mul (H.good.size.mul_const_order H.estimate))).congr
    (Eventually.of_forall fun _ _ _ => add_sub_cancel_right ..)

theorem pair_bound : OnTests (zone l) M W ∧ OnTests (zone l) N W :=
  H.equation.single H.good H.weight H.forcing_bound

end Loop

theorem Close.enlarge (H : Close l K b X Y d) (hd : d =O[l] e) : Close l K b X Y e :=
  ⟨H.fst,H.snd,H.same,H.deviation.trans hd,
    H.near.trans (hd.comp_tendsto (initial l)),H.change.trans (hd.comp_tendsto (initial l))⟩

structure LoopPair (l : Filter ι) (K b : ℝ) (X Y : ι → Slice) (d : ι → ℝ)
    (M N P Q : Zone ι → Action) (g₁ g₂ W : Zone ι → ℝ) : Prop where
  close : Close l K b X Y d
  left : Loop l K b X M N g₁ W
  right : Loop l K b Y P Q g₂ W
  error : (fun p => remainderS X M g₁ p-remainderS Y P g₂ p) =O[zone l] fun p => W p*lift d p
  source : OnTests (zone l) (fun p f => sourceS K b X M N g₁ p f-sourceS K b Y P Q g₂ p f)
    (fun p => W p*lift d p)

namespace LoopPair
variable (H : LoopPair l K b X Y d M N P Q g₁ g₂ W)
include H

theorem forcing_change (he : d =O[l] e) (hg :
    (fun p => lift (sigma X) p*(g₁ p-g₂ p)) =O[zone l] fun p => W p*lift e p) :
    OnTests (zone l) (fun p f => forcing K X M N p f-forcing K Y P Q p f)
      (fun p => W p*lift e p) := by
  have hc := H.close.enlarge he
  have ht := H.source.trans ((isBigO_refl W _).mul (he.comp_tendsto (initial l)))
  have hv := H.right.estimate.mul hc.amplitudes.gap
  have hr := hc.gamma.slope.gap.left (hc.snd.size.mul_const_order H.right.estimate)
  have hu := hc.fst.gamma.slope.mul (hg.add hv)
  exact ((ht.sub hu).sub hr).congr (Eventually.of_forall fun _ _ _ => by unfold sourceS; ring)

theorem estimate : Twin (zone l) (lift d) g₁ g₂ W := by
  refine ⟨H.left.estimate,H.right.estimate,?_⟩
  apply H.left.weight.control (H.left.finite.sub H.right.finite) H.close.fst.small
  intro e he hd
  have hc := H.close.enlarge he
  obtain ⟨hy,hq⟩ := H.right.pair_bound
  have ht : Similar (zone l) (lift e) M P W :=
    ⟨H.left.pair_bound.1,hy,H.left.equation.change H.right.equation H.close H.left.weight hy hq he
      (H.forcing_change he hd)⟩
  have hv := ht.regular (H.right.equation.zero.mono fun _ hi => hi.toActs) Poisson.regular_H hc.env
  have hr := H.error.trans ((isBigO_refl W _).mul (he.comp_tendsto (initial l)))
  exact (hr.add hv.diff).congr (fun i => by unfold remainderS response; ring) (fun _ => rfl)

theorem bounds :
    Similar (zone l) (lift d) M P W ∧ Similar (zone l) (lift d) N Q W :=
  H.left.equation.pair H.right.equation H.close H.left.weight H.right.weight
    ⟨H.left.forcing_bound,H.right.forcing_bound,H.forcing_change (isBigO_refl ..)
      (H.close.fst.size.mul_const_order H.estimate.diff)⟩

end LoopPair
end KineticCanards.Response
