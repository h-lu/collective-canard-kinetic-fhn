module
public import Solution.FrozenExpectations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Score identity for a family of mean-zero observables. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

open EvenDescent (right right_deriv)
def shiftDir (F : TestFn) := paramDir (0,1) F
def stiffness (K : ℝ) (p : Base) := K-Tilt.slope K p

theorem Regular.shift (h : Regular F) : Regular (shiftDir F) := h.par _

theorem shift_deriv (h : Regular F) (σ x u : ℝ) :
    HasDerivAt (fun t => F ((σ,t),u)) (shiftDir F ((σ,x),u)) x :=
  param_deriv h ((hasDerivAt_const x σ).prodMk (hasDerivAt_id' x)) u

theorem score (hK : 128 ≤ K) (p : Base) (u : ℝ) :
    p.1*shiftDir (potential K) (p,u) =
      stiffness K p*u + A K (p,u)-Tilt.center K p := by
  obtain ⟨σ,x⟩ := p
  have hd := shift_deriv (regular_potential hK) σ x u
  simp only [potential,Tilt.logDensity_eq] at hd
  have hc := right_deriv (Tilt.center_smooth hK) σ x
  have hi := hasDerivAt_id' x
  have he := hd.unique ((((hc.mul_const u).sub
    ((((hi.pow 2).const_add (K-1)).mul_const (u^2)).div_const 2)).sub
      (((hi.const_mul σ).mul_const (u^3)).div_const 3)).sub_const (σ^2*u^4/12))
  have hs := (right_deriv (Tilt.signedGraph_smooth hK) σ x).unique
    ((f_deriv x).sub (hc.const_mul σ))
  change Tilt.slope K (σ,x) = _ at hs
  unfold stiffness A
  simp only [he,hs]
  ring

theorem shift_coord : shiftDir coord = fun _ => 0 := by
  ext ⟨⟨σ,x⟩,u⟩
  exact (shift_deriv regular_coord σ x u).unique (hasDerivAt_const x u)

theorem Vanishes.score (hz : Vanishes K F) (hK : 128 ≤ K) (h : Regular F) (p : Base) :
    p.1*E K (shiftDir F) p =
      E K (voltage F) p - stiffness K p * E K (fun y => coord y * F y) p := by
  have hg := regular_coord.mul h
  have ha := (regular_A hK).mul h
  have ht := regular_adjust hK h (0,1)
  have he : E K (fun y => p.1*adjust K (0,1) F y) p = E K
      (fun y => (p.1*shiftDir F y + stiffness K p*(coord y*F y)) +
        A K y*F y - Tilt.center K p*F y) p := by
    apply E_congr
    intro u
    have hh := Poisson.score hK p u
    change p.1*(shiftDir F (p,u)+F (p,u)*shiftDir (potential K) (p,u)) = _
    rw [mul_add,mul_left_comm p.1,hh]
    unfold coord
    ring
  have hm := ((constant p.1).mul h.shift).add ((constant (stiffness K p)).mul hg)
  rw [E_mul,(hz.adjusted hK h _).mean,E_sub hK (hm.add ha) ((constant _).mul h),
    E_add hK hm ha,E_add hK ((constant _).mul h.shift) ((constant _).mul hg),
    E_mul,E_mul,E_mul,hz.mean] at he
  linarith [ibp hK h p]

theorem coord_vanishes (hK : 128 ≤ K) : Vanishes K coord := by
  intro p
  have hm := coord_mean hK p
  rw [E,div_eq_zero_iff] at hm
  exact hm.resolve_right (Z_pos hK p).ne'

theorem stiffness_identity (hK : 128 ≤ K) (p : Base) :
    stiffness K p * variance K p = 1 := by
  have hh := (coord_vanishes hK).score hK regular_coord p
  rw [shift_coord,voltage_coord,const_mean hK,const_mean hK] at hh
  simp only [variance,sq]
  linarith

theorem variance_eq (hK : 128 ≤ K) (p : Base) : variance K p = 1/stiffness K p := by
  have he := stiffness_identity hK p
  have hh : stiffness K p ≠ 0 := left_ne_zero_of_mul_eq_one he
  rw [eq_div_iff hh,mul_comm,he]

end KineticCanards.Poisson
