module
public import Solution.LagSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reduction of the voltage lag to the mean speed and the first mixed moment. -/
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


def radial (X : ι → Slice) := lift (root X)
variable {v₁ v₂ : Zone ι → ℝ}

def start (K b : ℝ) (X : ι → Slice) (v : Zone ι → ℝ) (p : Zone ι) (f : ℝ → ℝ) :=
  radial X p*mix K b X 1 p (deriv f) + v p*ref₁ K X p f

theorem Good.lag_initial (H : Good l K b X) :
    lag K b X =O[zone l] fun _ => (1:ℝ) := (H.self (d := fun _ => 0)).lag_bdd.fst

theorem L_eta (hK : 128 ≤ K) (b : ℝ) (X : ι → Slice) (p : Zone ι) (n : ℕ) (hf : Nice f) :
    L K X (eta K b X n) p f = L K X (mix K b X n) p f := by
  unfold L eta
  have he : ref K X p (oper (field K X p) f) = 0 := Reference.law_generator hK _ hf
  rw [he,mul_zero,sub_zero]

theorem Good.start (G : Good l K b X) (v : Zone ι → ℝ) :
    ∀ᶠ p in zone l, ∀ f, Nice f →
      sourceS K b X (eta K b X 0) (dotEta K b X v 0) (lag K b X) p f = -Response.start K b X v p f := by
  filter_upwards [G.dot_mass 0] with p hp
  intro f hf
  rw [sourceS,forcing,L_eta G.params.strong _ _ _ _ hf,dotEta,hp,mass_zero]
  simp only [Response.start,radial,L,dotMix,lagForce,Nat.cast_zero]
  ring

theorem Good.lag_loop (G : Good l K b X) (hx : Moving l X (stateX X) v₁)
    (hw : Weighted l X W) (hv : v₁ =O[zone l] W)
    (hn : OnTests (zone l) (fun p f => radial X p*mix K b X 1 p f) W) :
    Loop l K b X (eta K b X 0) (dotEta K b X v₁ 0) (lag K b X) W := by
  refine ⟨G,hw,G.balanced hx 0,FinitePast.of_bound G.lag_initial,?_,?_⟩
  · unfold remainderS
    simp only [lag,response,sub_self]
    exact isBigO_zero ..
  exact (hn.slope.add (G.reference₁.mul hv)).neg.congr
    ((G.start v₁).mono fun _ h f hf => (h f hf).symm)

theorem Close.radii (H : Close l K b X Y d) :
    Twin (zone l) (lift d) (radial X) (radial Y) (radial X) :=
  (Twin.self _).congr .rfl ((initial l).eventually H.same)

theorem Close.lag_loop (H : Close l K b X Y d)
    (hx : Moving l X (stateX X) v₁) (hy : Moving l Y (stateX Y) v₂)
    (hw : Weighted l X W) (hw' : Weighted l Y W)
    (hv : Twin (zone l) (lift d) v₁ v₂ W)
    (hn : Similar (zone l) (lift d) (fun p f => radial X p*mix K b X 1 p f)
      (fun p f => radial Y p*mix K b Y 1 p f) W) :
    LoopPair l K b X Y d (eta K b X 0) (dotEta K b X v₁ 0)
      (eta K b Y 0) (dotEta K b Y v₂ 0) (lag K b X) (lag K b Y) W := by
  refine ⟨H,H.fst.lag_loop hx hw hv.fst hn.fst,H.snd.lag_loop hy hw' hv.snd hn.snd,?_,?_⟩
  · unfold remainderS
    simp only [lag,response,sub_self]
    exact isBigO_zero ..
  refine (hn.slope.add (H.reference₁.mul hv)).diff.neg.congr ?_
  filter_upwards [H.fst.start v₁,H.snd.start v₂] with p hp hq
  intro f hf
  rw [hp _ hf,hq _ hf,neg_sub]
  unfold start
  ring

end KineticCanards.Response
