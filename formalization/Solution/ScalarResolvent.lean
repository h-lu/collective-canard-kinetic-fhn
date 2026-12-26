module
public import Solution.RegularPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Centered inverse of the frozen one-dimensional generator. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

def grad (K : ℝ) (F : TestFn) := kernel K (center K F)
def solve (K : ℝ) (F : TestFn) := center K (prim (grad K F))
def generator (K : ℝ) (G : TestFn) (y : Point) := voltage (voltage G) y + A K y * voltage G y
def covariance (K : ℝ) := E K (fun y => grad K coord y ^ 2)
def variance (K : ℝ) := E K (fun y => coord y ^ 2)

theorem regular_grad (hK : 128 ≤ K) (h : Regular F) : Regular (grad K F) :=
  kernel_regular hK (regular_center hK h) (center_zero hK h)

theorem regular_solve (hK : 128 ≤ K) (h : Regular F) : Regular (solve K F) :=
  regular_center hK (prim_regular (regular_grad hK h))

theorem solve_zero (hK : 128 ≤ K) (h : Regular F) : Vanishes K (solve K F) :=
  center_zero hK (prim_regular (regular_grad hK h))

theorem solve_deriv (hK : 128 ≤ K) (h : Regular F) : voltage (solve K F) = grad K F := by
  ext ⟨p,u⟩
  exact (voltage_deriv (regular_solve hK h) p u).unique
    ((prim_deriv (regular_grad hK h).smooth p u).sub_const (E K (prim (grad K F)) p))

theorem equation (hK : 128 ≤ K) (h : Regular F) :
    generator K (solve K F) = center K F := by
  funext ⟨p,u⟩
  rw [generator,solve_deriv hK h]
  have he := (voltage_deriv (regular_grad hK h) p u).unique
    (kernel_volt hK (regular_center hK h) p u)
  rw [he]
  exact sub_add_cancel _ _

theorem coord_mean (hK : 128 ≤ K) (p : Base) : E K coord p = 0 := by
  have he : raw K univ coord p = Tilt.moment K 1 (p,Tilt.center K p) := by
    simp only [raw,Measure.restrict_univ,Tilt.moment,Tilt.term,pow_one]
    rfl
  rw [E,he,Tilt.center_eq hK,zero_div]

theorem center_coord (hK : 128 ≤ K) : center K coord = coord := by
  ext p
  rw [center,coord_mean hK,sub_zero]

theorem cov_smooth (hK : 128 ≤ K) : ContDiff ℝ ∞ (covariance K) :=
  E_smooth hK ((regular_grad hK regular_coord).pow 2)

theorem var_smooth (hK : 128 ≤ K) : ContDiff ℝ ∞ (variance K) :=
  E_smooth hK (regular_coord.pow 2)

theorem const_mean (hK : 128 ≤ K) (p : Base) (c : ℝ) : E K (fun _ => c) p = c := by
  rw [E,raw,Measure.restrict_univ]
  simp only [weight,integral_const_mul,← Z_eq]
  exact mul_div_cancel_right₀ _ (Z_pos hK p).ne'

theorem grad_zero (hK : 128 ≤ K) (x u : ℝ) : grad K coord ((0,x),u) = -1/(K-1+x^2) := by
  let p : Base := (0,x)
  let a := K-1+x^2
  have ha : 0 < a := by unfold a; nlinarith
  have hd (v : ℝ) : HasDerivAt (fun t => (-1/a)*ρ K (p,t)) (weight K coord p v) v := by
    convert! (ρ_deriv K p v).const_mul (-1/a) using 1
    simp only [weight,coord,A,p,Tilt.center_zero hK,zero_mul,zero_pow (by decide : 2 ≠ 0),
      zero_div,zero_sub,sub_zero]
    change v * ρ K ((0,x),v) = (-1/a)*(-(a*v)*ρ K ((0,x),v))
    field_simp
  have hi := (integrable hK regular_coord p).integrableOn (s := Iic u)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (fun t _ => hd t) hi ((ρ_integrable hK p).const_mul (-1/a)).integrableOn
  rw [grad,center_coord hK,kernel,lowerMass,raw,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi ht,sub_zero]
  exact mul_div_cancel_right₀ _ (ρ_pos _ _).ne'

theorem covariance_zero (hK : 128 ≤ K) (x : ℝ) :
    covariance K (0,x) = (1/(K-1+x^2))^2 := by
  have hh := const_mean hK (0,x) ((1/(K-1+x^2))^2)
  rw [← hh,covariance,E,E,raw,raw]
  simp [weight,grad_zero hK,neg_div]

end KineticCanards.Poisson
