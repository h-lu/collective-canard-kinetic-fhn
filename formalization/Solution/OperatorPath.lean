module
public import Solution.FiniteTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Time differentiation of the voltage generator and the measured lag. -/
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

variable {v₀ v₁ W₀ : Zone ι → ℝ} {R : ι → ℝ}

variable {v₂ a₀ a₁ W₁ W₂ : Zone ι → ℝ}


open Poisson
variable {F₀ G₀ : TestFn}

theorem Along.congr (H : Along l X M N)
    (he : ∀ᶠ p in zone l, ∀ f, Nice f → M p f = P p f)
    (hg : ∀ᶠ p in zone l, ∀ f, Nice f → N p f = Q p f) : Along l X P Q := by
  filter_upwards [H,zone_iff.mp he,zone_iff.mp hg] with y hy hm hn
  intro f hf
  have hh : Moving (pure y) X (fun p => M p f) (fun p => N p f) :=
    eventually_pure.mpr (hy f hf)
  exact eventually_pure.mp (hh.congr (H₀ := fun p => P p f) (I₀ := fun p => Q p f)
    (zone_iff.mpr (eventually_pure.mpr fun i t ht => hm i t ht _ hf))
    (zone_iff.mpr (eventually_pure.mpr fun i t ht => hn i t ht _ hf)))

theorem Along.chain (H : Along l X M N) (hx : Moving l X (stateX X) v₀)
    (hm : ∀ᶠ p in zone l, Acts (M p)) (hn : ∀ᶠ p in zone l, Acts (N p))
    (hf : SeparableTest F₀) :
    Moving l X (fun p => M p fun u => F₀ (env X p,u))
      (fun p => N p (fun u => F₀ (env X p,u))+v₀ p*M p (fun u => shiftDir F₀ (env X p,u))) := by
  induction hf with
  | @term a f ha hf =>
    rw [SeparableTest.shift_term ha hf]
    refine ((hx.scalar ha).mul (H.eval hf)).congr
      (hm.mono fun _ h => (h.cmul _ hf).symm) ?_
    filter_upwards [hm,hn] with p hp hq
    rw [hq.cmul _ hf,hp.cmul _ hf]
    unfold env; dsimp; ring
  | @add F G h g ih ij =>
    rw [SeparableTest.shift_add h.regular g.regular]
    refine (ih.add ij).congr ?_ ?_
    · exact hm.mono fun _ hp => (hp.add (nice_regular h.regular _) (nice_regular g.regular _)).symm
    filter_upwards [hm,hn] with p hp hq
    rw [hq.add (nice_regular h.regular _) (nice_regular g.regular _),
      hp.add (nice_regular h.regular.shift _) (nice_regular g.regular.shift _)]
    ring

def L₁ (K : ℝ) (X : ι → Slice) (M : Zone ι → Action) (p : Zone ι) (f : ℝ → ℝ) :=
  M p (fun u => shiftDir (Poisson.A K) (env X p,u)*deriv f u)

theorem Along.generator (H : Along l X M N) (hx : Moving l X (stateX X) v₀)
    (hm : ∀ᶠ p in zone l, Acts (M p)) (hn : ∀ᶠ p in zone l, Acts (N p)) (hK : 128 ≤ K) :
    Along l X (L K X M) (fun p f => L K X N p f+v₀ p*L₁ K X M p f) := by
  filter_upwards [H,hx,zone_iff.mp hm,zone_iff.mp hn] with y hy hh hp hq
  intro f hf
  have ha : Along (pure y) X M N := eventually_pure.mpr hy
  have ht : Moving (pure y) X (stateX X) v₀ := eventually_pure.mpr hh
  have hg := ((SeparableTest.field hK).test hf.slope)
  have he := ha.chain ht (zone_iff.mpr (eventually_pure.mpr hp))
    (zone_iff.mpr (eventually_pure.mpr hq)) ((SeparableTest.fixed hf.slope.slope).add hg)
  rw [SeparableTest.shift_add hf.slope.slope.regular hg.regular,
    SeparableTest.shift_test (regular_A hK) hf.slope,
    show shiftDir (static (deriv (deriv f))) = _ from hf.slope.slope.static_par (0,1)] at he
  simp only [zero_add] at he
  exact eventually_pure.mp he

def dotLag (K b : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (p : Zone ι) :=
  dotEta K b X v₀ 0 p (fun u => Poisson.H (env X p,u))+
    v₀ p*eta K b X 0 p (fun u => shiftDir Poisson.H (env X p,u))
def dotForce (K b : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (p : Zone ι) :=
  lift (sigma X) p*dotLag K b X v₀ p

theorem Good.lag_flow (G : Good l K b X) (hx : Moving l X (stateX X) v₀) :
    Moving l X (lag K b X) (dotLag K b X v₀) :=
  (G.balanced hx 0).along.chain hx ((G.eta_mass 0).mono fun _ h => h.toActs)
    ((G.dot_zero 0 v₀).mono fun _ h => h.toActs) SeparableTest.cubic
end KineticCanards.Response
