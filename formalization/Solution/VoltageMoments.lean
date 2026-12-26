module
public import Solution.CubicObservable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The third voltage moment determines both the derivative of the variance and the mixed-response coefficient. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

open EvenDescent (right right_deriv right_smooth)
def third (K : ℝ) := E K (fun y => coord y ^ 3)
def kH (K : ℝ) := grad K H

theorem regular_kH (hK : 128 ≤ K) : Regular (kH K) := regular_grad hK regular_H

theorem voltage_two :
    voltage (fun y => coord y^2) = fun y => 2*coord y := by
  simp_rw [sq,voltage_mul regular_coord regular_coord,voltage_coord]
  ext y
  ring

theorem A_second (hK : 128 ≤ K) (p : Base) : E K (fun y => A K y*coord y^2) p = 0 := by
  have hi := ibp hK (regular_coord.pow 2) p
  rw [voltage_two,E_mul,coord_mean hK] at hi
  linarith

theorem third_variance (hK : 128 ≤ K) (p : Base) :
    p.1 * right (variance K) p = stiffness K p * third K p := by
  let T := fun y : Point => coord y^2
  have ht : Regular T := regular_coord.pow 2
  have h := (center_zero hK ht).score hK (regular_center hK ht) p
  have hs : shiftDir (center K T) = fun y => -right (variance K) y.1 := by
    ext ⟨⟨σ,x⟩,u⟩
    exact (shift_deriv (regular_center hK ht) σ x u).unique
      ((right_deriv (var_smooth hK) σ x).const_sub (u^2))
  have hu : voltage (center K T) = fun y => 2*coord y := by
    ext ⟨q,u⟩
    have hd := (voltage_deriv ht q u).sub_const (variance K q)
    have he := (voltage_deriv (regular_center hK ht) q u).unique hd
    exact he.trans (congrFun voltage_two _)
  have hp : E K (shiftDir (center K T)) p = -right (variance K) p :=
    (E_congr K (G := fun _ => -right (variance K) p)
      (fun u => by rw [hs])).trans (const_mean hK p _)
  rw [hp,hu,E_mul,coord_mean hK,test_center hK regular_coord ht (coord_vanishes hK)] at h
  have he : E K (fun y => coord y*T y) p = third K p := by
    apply E_congr
    intro t
    unfold T
    ring
  rw [he] at h
  linarith

theorem kH_second (hK : 128 ≤ K) (p : Base) :
    2*M K (kH K) p = E K (fun y => coord y^2 * center K H y) p := by
  have hh := symm hK (regular_coord.pow 2) (regular_solve hK regular_H) p
  rw [voltage_two,solve_deriv hK regular_H,equation hK regular_H] at hh
  have he : E K (fun y => 2*coord y *grad K H y) p =
      2*E K (fun y => coord y * kH K y) p := by
    simp only [mul_assoc,kH,E_mul]
  rw [he] at hh
  rw [M_eq hK (regular_kH hK),hh]
  ring

theorem third_kH (hK : 128 ≤ K) (p : Base) :
    p.1*(2*M K (kH K) p) = α K p * third K p := by
  rw [kH_second hK,← E_mul,third]
  have he : E K (fun y => p.1*(coord y^2*center K H y)) p =
      E K (fun y => A K y*coord y^2 + α K p*coord y^3) p := by
    apply E_congr
    intro u
    rw [A_eq hK]
    dsimp only
    ring
  rw [he,E_add hK ((regular_A hK).mul (regular_coord.pow 2))
    ((constant _).mul (regular_coord.pow 3)),A_second hK,E_mul,zero_add]

theorem kH_variance (hK : 128 ≤ K) (p : Base) :
    2*M K (kH K) p = dH K p * right (variance K) p := by
  have he (σ : ℝ) (hσ : σ ≠ 0) :
      2*M K (kH K) (σ,p.2) = dH K (σ,p.2)*right (variance K) (σ,p.2) := by
    apply mul_left_cancel₀ hσ
    have ht := third_variance hK (σ,p.2)
    have hm := third_kH hK (σ,p.2)
    have hv := stiffness_identity hK (σ,p.2)
    dsimp only at hm ht
    rw [hm,dH_eq hK,mul_left_comm,ht]
    linear_combination -α K (σ,p.2) * third K (σ,p.2) * hv
  have hl : Continuous (fun t => 2*M K (kH K) (t,p.2)) :=
    continuous_const.mul ((M_smooth hK (regular_kH hK)).continuous.comp
      (continuous_id.prodMk continuous_const))
  have hr : Continuous (fun t => dH K (t,p.2)*right (variance K) (t,p.2)) :=
    ((dH_smooth hK).continuous.mul (right_smooth (var_smooth hK)).continuous).comp
      (continuous_id.prodMk continuous_const)
  rcases p with ⟨σ,x⟩
  by_cases hσ : σ = 0
  · subst σ
    exact tendsto_nhds_unique_of_eventuallyEq ((hl.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((hr.tendsto 0).mono_left nhdsWithin_le_nhds) (show ∀ᶠ t in 𝓝[>] (0:ℝ), _ from
        eventually_mem_nhdsWithin.mono (fun _ ht => he _ (mem_Ioi.mp ht).ne'))
  exact he σ hσ

end KineticCanards.Poisson
