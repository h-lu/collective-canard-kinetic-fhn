module
public import Solution.ActionOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! From locally uniform polynomial bounds to families along the centered path. -/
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


def InBox (l : Filter ι) (φ : ι → ℝ → ℝ) :=
  ∃ s : Set (ℝ → ℝ), Box s ∧ ∀ᶠ i in l, φ i ∈ s

theorem InBox.comp {p : κ → ι} (H : InBox l φ) (hp : Tendsto p k l) :
    InBox k (fun j => φ (p j)) :=
  let ⟨s,hs,hh⟩ := H
  ⟨s,hs,hp.eventually hh⟩

theorem OnTests.on (H : OnTests l A w) (hf : InBox l φ) :
    (fun i => A i (φ i)) =O[l] w := by
  obtain ⟨s,hs,he⟩ := hf
  obtain ⟨M,hM,hh⟩ := H s hs
  exact isBigO_iff.mpr ⟨M,(hh.and he).mono fun i hi => hi.1 _ hi.2⟩

theorem OnTests.oper (H : OnTests l A w) (hf : InBox l φ) :
    OnTests l (fun i f => A i (Tests.oper (φ i) f)) w := by
  obtain ⟨s,hs,he⟩ := hf
  intro u hu
  have hg : Bundle (fun p : s × u => Tests.oper p.1.val p.2.val) :=
    (Bundle.reindex hs Prod.fst).oper (Bundle.reindex hu Prod.snd)
  obtain ⟨M,hM,hh⟩ := H _ hg.range
  exact ⟨M,hM,(hh.and he).mono fun i hi f hf => hi.1 _ ⟨(⟨φ i,hi.2⟩,⟨f,hf⟩),rfl⟩⟩

def env (X : ι → Slice) (p : Zone ι) := (lift (sigma X) p,stateX X p)
def field (K : ℝ) (X : ι → Slice) (p : Zone ι) := fun u => Poisson.A K (env X p,u)

theorem Good.env_bound (H : Good l K b X) : env X =O[zone l] fun _ => (1:ℝ) :=
  H.size.pair H.height

theorem Close.env (H : Close l K b X Y d) :
    Twin (zone l) (lift d) (Response.env X) (Response.env Y) (fun _ => 1) :=
  H.amplitudes.pair H.heights

variable {F₀ : ((ℝ × ℝ) × ℝ) → ℝ} {p : ι → ℝ × ℝ}

theorem bundle_regular (H : Poisson.Regular F₀) {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (hp : ∀ i, p i ∈ s) : Bundle (fun i u => F₀ (p i,u)) := by
  refine ⟨fun i => H.smooth.comp (contDiff_const.prodMk contDiff_id),?_⟩
  intro n
  induction n generalizing F₀ with
  | zero =>
    obtain ⟨m,C,hc,hh⟩ := H.growth s hs
    exact ⟨m,C,hc,fun i u => by simpa [jet] using hh (p i) (hp i) u⟩
  | succ n ih =>
    have he (i : ι) : deriv (fun u => F₀ (p i,u)) = fun u => Poisson.voltage F₀ (p i,u) :=
      funext fun u => (Poisson.voltage_deriv H _ _).deriv
    simp only [jet,iteratedDeriv_succ',he]
    exact ih (H.dir (0,1))

theorem nice_regular (H : Poisson.Regular F₀) (x : ℝ × ℝ) : Nice (fun u => F₀ (x,u)) :=
  bundle_regular (p := fun _ => x) H isCompact_singleton (fun _ => mem_singleton _)

theorem inBox_regular (H : Poisson.Regular F₀) (hp : p =O[l] fun _ => (1:ℝ)) :
    InBox l (fun i u => F₀ (p i,u)) := by
  obtain ⟨M,_,hm⟩ := hp.exists_pos
  let s := Metric.closedBall (0:ℝ × ℝ) M
  have hb := bundle_regular (p := fun i : s => i.val) H (isCompact_closedBall 0 M) fun i => i.property
  exact ⟨_,hb.range,hm.bound.mono fun i hi =>
    ⟨⟨p i,by simpa [s,Metric.mem_closedBall] using hi⟩,rfl⟩⟩

theorem Good.field_box (H : Good l K b X) : InBox (zone l) (field K X) :=
  inBox_regular (Poisson.regular_A H.params.strong) H.env_bound

theorem frozen_field (hK : 128 ≤ K) (hs : |σ| ≤ 1) (hx : |Tilt.center K (σ,x)| ≤ 1) :
    Tests.Field (fun u => Poisson.A K ((σ,x),u)) K x σ := by
  refine ⟨(nice_regular (Poisson.regular_A hK) _).smooth,hK,hs,by simpa [Poisson.A],?_⟩
  intro u
  have hd := hasDerivAt_id' u
  refine (((((hd.const_mul (K-1+x^2)).const_sub (Tilt.center K (σ,x))).sub
    ((hd.pow 2).const_mul (σ*x))).sub ((hd.pow 3).const_mul (σ^2/3))).congr_deriv ?_)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem Good.field (H : Good l K b X) :
    ∀ᶠ p in zone l, Tests.Field (Response.field K X p) K (stateX X p) (lift (sigma X) p) := by
  obtain ⟨M,_,hm⟩ := H.height.fixed_bound
  have hk := H.params.strong
  have h₁ := uniform_lt (p := 0) (F := fun y => |Tilt.center K y|) (G := fun _ => 1)
    (isCompact_Icc (a := -M) (b := M)) (Tilt.center_smooth hk).continuous.abs continuous_const
    (fun x _ => by simp [Tilt.center_zero hk])
  have ht := H.small.comp (Response.initial l)
  filter_upwards [hm,ht.eventually h₁,ht.abs.eventually (ge_mem_nhds
    (by simp : |(0:ℝ)| < 1))] with p hp hh hq
  exact frozen_field hk hq (hh _ (abs_le.mp hp)).le

end KineticCanards.Response
