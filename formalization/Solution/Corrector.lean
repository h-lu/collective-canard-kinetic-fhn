module
public import Solution.MovingMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The scalar Poisson corrector, its sign, and the transformed recovery drift. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}


open Poisson
theorem grad_nonpos (hK : 128 ≤ K) (p : Base) (u : ℝ) : grad K coord (p,u) ≤ 0 := by
  rw [grad,center_coord hK,Poisson.kernel]
  apply div_nonpos_of_nonpos_of_nonneg _ (ρ_pos ..).le
  rcases le_total u 0 with hu|hu
  · apply integral_nonpos_of_ae
    exact (ae_restrict_mem measurableSet_Iic).mono fun t ht =>
      mul_nonpos_of_nonpos_of_nonneg ((mem_Iic.mp ht).trans hu) (ρ_pos ..).le
  have he : lowerMass K coord (p,u) + raw K (Iic u)ᶜ coord p = 0 := by
    exact (integral_add_compl (measurableSet_Iic (a := u)) (integrable hK regular_coord p)).trans
      (by simpa only [raw,Measure.restrict_univ] using coord_vanishes hK p)
  rw [eq_neg_of_add_eq_zero_left he,compl_Iic,neg_nonpos]
  apply integral_nonneg_of_ae
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    mul_nonneg (hu.trans (mem_Ioi.mp ht).le) (ρ_pos ..).le

def corrector (K r : ℝ) (p : Base) (z : Plane) :=
  V z-r*solve K coord (p,U z)
def resistance (K b : ℝ) (p : Base) (z : Plane) := b-grad K coord (p,U z)
def temporal (K r : ℝ) (p : Base) (v : ℝ) (z : Plane) :=
  0-(0*solve K coord (p,U z)+r*(v*shiftDir (solve K coord) (p,U z)))
def amended (K b r : ℝ) (p : Base) (a v : ℝ) (z : Plane) :=
  -(r^2)*resistance K b p z*V z+r*a*grad K coord (p,U z)-
    r*v*shiftDir (solve K coord) (p,U z)
def amplitude (K r : ℝ) (p : Base) (z : Plane) := -√2*r*grad K coord (p,U z)

theorem probe_corrector (hK : 128 ≤ K) (r : ℝ) (p : Base) : Probe (corrector K r p) :=
  probeV.sub ((Probe.const _).mul ((nice_regular (regular_solve hK regular_coord) p).probe.comp (axis 0)))

theorem corrector_one (hK : 128 ≤ K) (r : ℝ) (p : Base) (z v : Plane) :
    D₁ (corrector K r p) z v = V v-r*(grad K coord (p,U z)*U v) := by
  apply once (probe_corrector hK r p).smooth
  have hv := (hasDerivAt_id' (0:ℝ)).mul_const (U v) |>.const_add (U z)
  have hh := (voltage_deriv (regular_solve hK regular_coord) p _).comp 0 hv
  rw [solve_deriv hK regular_coord] at hh
  have hg := (hasDerivAt_id' (0:ℝ)).mul_const (V v) |>.const_add (V z)
  simpa [Function.comp_def,corrector,V,U] using! hg.sub (hh.const_mul r)

theorem corrector_two (hK : 128 ≤ K) (r : ℝ) (p : Base) (z : Plane) :
    D₂ (corrector K r p) z (point 1 0) = -r*voltage (grad K coord) (p,U z) := by
  apply twice (probe_corrector hK r p).smooth
  simp only [corrector_one hK,V,U,point_zero,point_one,mul_one,zero_sub,neg_mul]
  simpa using! ((voltage_deriv (regular_grad hK regular_coord) p _).comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add (z 0))).const_mul (-r)

theorem corrector_gen (hK : 128 ≤ K) (b r σ x j v : ℝ) (z : Plane) :
    infinitesimal K b r σ x j (corrector K r (σ,x)) z+temporal K r (σ,x) v z =
      amended K b r (σ,x) (j+Tilt.center K (σ,x)) v z := by
  have he := congrFun ((equation hK regular_coord).trans (center_coord hK)) ((σ,x),U z)
  rw [Poisson.generator,solve_deriv hK regular_coord,coord] at he
  dsimp only at he
  rw [infinitesimal,corrector_one hK,corrector_two hK,
    show V (drift K b r σ x j z) = r*U z-r^2*b*V z from rfl,
    show U (drift K b r σ x j z) = _ from centered_field K σ x j r z]
  unfold temporal amended resistance
  rw [show voltage (grad K coord) ((σ,x),U z) = _ from eq_sub_of_add_eq he]
  ring
end KineticCanards.Response
