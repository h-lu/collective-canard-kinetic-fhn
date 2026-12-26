module
public import Solution.LagDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Continuity and uniform control of the load induced by the centered law. -/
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


def regularLoad (K b : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (p : Zone ι) :=
  dotLag K b X v₀ p + radial X p^2*b*lag K b X p
def induced (K b : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (p : Zone ι) :=
  lift (sigma X) p^2*regularLoad K b X v₀ p

theorem Acts.cubic (h : Acts (M p)) :
    M p (fun u => Poisson.H (env X p,u)) =
      -stateX X p*M p (fun u => u^2)-lift (sigma X) p/3*M p (fun u => u^3) := by
  have hf := Nice.coord.pow 2
  have hg := Nice.coord.pow 3
  exact (h.sub (hf.cmul (-stateX X p)) (hg.cmul (lift (sigma X) p/3))).trans
    (congrArg₂ (· - ·) (h.cmul _ hf) (h.cmul _ hg))

theorem H_shift (p : ℝ × ℝ) (u : ℝ) :
    Poisson.shiftDir Poisson.H (p,u) = -(u^2) := by
  have hh := ((hasDerivAt_id' p.2).neg.mul_const (u^2)).sub_const (p.1/3*u^3)
  simpa only [neg_mul,one_mul] using! (Poisson.shift_deriv Poisson.regular_H p.1 p.2 u).unique hh

theorem Good.load_cont (G : Good l K b X)
    (hx : Moving l X (stateX X) v₀) (hv : Moving l X v₀ a₀) :
    ∀ᶠ y in l, Piecewise (series (induced K b X v₀) y) := by
  have hg := G.dd_eta hx hv 0
  have he := G.balanced hx 0
  filter_upwards [hx,hv,G.lag_flow hx,hg,he.along,zone_iff.mp (G.dot_zero 0 v₀),
    zone_iff.mp he.zero] with y hm hn hl ht hq hu hw
  intro i
  have hf := Nice.coord.pow 2
  have hj := Nice.coord.pow 3
  have h₁ := (hm.2 i).cont.neg.mul (((ht _ hf).2 i).cont)
  have h₂ := (continuousOn_const (c := lift (sigma X) (y,i,0)/3)).mul (((ht _ hj).2 i).cont)
  have h₃ := (hn.2 i).cont.mul (((hq _ hf).2 i).cont.neg)
  have h₄ := (continuousOn_const (c := root X y^2*b)).mul ((hl.2 i).cont)
  apply ((continuousOn_const (c := sigma X y^2)).mul (((h₁.sub h₂).add h₃).add h₄)).congr
  intro t hs
  have hr := Acts.cubic (X := X) (M := dotEta K b X v₀ 0) (p := (y,i,t)) (hu i t hs).toActs
  simp only [series,induced,regularLoad,dotLag,hr,H_shift,(hw i t hs).neg hf]
  rfl

theorem Accelerating.load (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R) :
    Twin (zone l) (lift d) (regularLoad K b X v₀) (regularLoad K b Y v₁) W₀ :=
  H.lag_rate.add (((H.eps.mul_const b).mul H.loop.estimate).trans H.square)

theorem Accelerating.induced_fixed (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R)
    (he : sigma X =ᶠ[l] sigma Y) :
    Twin (zone l) (lift d) (induced K b X v₀) (induced K b Y v₁)
      (fun p => lift (sigma X) p^2*W₀ p) :=
  ((((Twin.self (lift (sigma X))).congr .rfl ((initial l).eventually he)).pow 2).mul H.load)
end KineticCanards.Response
