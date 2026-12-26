module
public import Solution.OperatorChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Propagation in a shared time weight for individual paths and differences. -/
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


structure Balanced (l : Filter ι) (X : ι → Slice) (M N : Zone ι → Action) : Prop where
  bounded : Local l M
  zero : ∀ᶠ p in zone l, ZeroMass (M p)
  along : Along l X M N

def forcing (K : ℝ) (X : ι → Slice) (M N : Zone ι → Action) (p : Zone ι) (f : ℝ → ℝ) :=
  N p f - L K X M p f

theorem Balanced.single (H : Balanced l X M N) (G : Good l K b X) (hw : Weighted l X W)
    (hf : OnTests (zone l) (forcing K X M N) W) :
    OnTests (zone l) M W ∧ OnTests (zone l) N W := by
  have he : OnTests (zone l) M W := by
    have he' := propagate (d := fun _ => 1) G hw H.bounded H.zero H.along (by simpa [lift] using! hf)
    simpa [lift] using he'
  exact ⟨he,(hf.add (he.oper G.field_box)).congr
    (Eventually.of_forall fun _ _ _ => sub_add_cancel ..)⟩

theorem Balanced.change (H : Balanced l X M N) (G : Balanced l Y P Q)
    (hc : Close l K b X Y d) (hw : Weighted l X W)
    (hy : OnTests (zone l) P W) (hq : OnTests (zone l) Q W) (hd : d =O[l] e)
    (hf : OnTests (zone l) (fun p f => forcing K X M N p f-forcing K Y P Q p f)
      (fun p => W p*lift e p)) :
    OnTests (zone l) (fun p f => M p f-P p f) (fun p => W p*lift e p) := by
  have hl := hc.L_change hy (G.zero.mono fun _ hi => hi.toActs)
  have ht := hq.left hc.change
  have hr : OnTests (zone l) (fun p f => (ratio X Y p-1)*Q p f)
      (fun p => W p*lift d p) := by simpa only [mul_comm (lift d _)] using ht
  have hm := (hl.sub hr).trans ((isBigO_refl W (zone l)).mul (hd.comp_tendsto (initial l)))
  refine propagate hc.fst hw (H.bounded.diff G.bounded)
    ((H.zero.and G.zero).mono fun _ h => ZeroMass.diff h.1 h.2)
    (H.along.difference G.along hc.fst.pos) ?_
  exact (hf.add hm).congr (Eventually.of_forall fun p f _ => by unfold forcing L; ring)

theorem Balanced.pair (H : Balanced l X M N) (G : Balanced l Y P Q)
    (hc : Close l K b X Y d) (hw : Weighted l X W) (hw' : Weighted l Y W)
    (hf : Similar (zone l) (lift d) (forcing K X M N) (forcing K Y P Q) W) :
    Similar (zone l) (lift d) M P W ∧ Similar (zone l) (lift d) N Q W := by
  obtain ⟨hx,_⟩ := H.single hc.fst hw hf.fst
  obtain ⟨hy,hq⟩ := G.single hc.snd hw' hf.snd
  have he : Similar (zone l) (lift d) M P W :=
    ⟨hx,hy,H.change G hc hw hy hq (isBigO_refl ..) hf.diff⟩
  have hg := hf.add (hc.generator he (G.zero.mono fun _ h => h.toActs))
  exact ⟨he,by simpa only [forcing,sub_add_cancel] using hg⟩

end KineticCanards.Response
