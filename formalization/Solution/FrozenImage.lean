module
public import Solution.TapeEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact normalization of the affine image of the centered voltage density. -/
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
namespace Static
variable {c : Signal ℝ} {μ : Track} {i : ℕ} {B C : ℝ}
variable {f g : ℝ → ℝ} {D : Frame}

theorem nice_test (hf : Test f) : Nice f := by
  have ht (n : ℕ) : Test (jet n f) := by
    induction n with
    | zero => simpa [jet]
    | succ n ih =>
      rw [jet,iteratedDeriv_succ]
      exact ih.deriv_test
  refine ⟨fun _ => hf.smooth,fun n => ?_⟩
  obtain ⟨M,hm,he⟩ := (ht n).sup_bound
  exact ⟨0,M+1,by positivity,fun _ u => by
    rw [pow_zero,mul_one]
    exact (he u).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem affine_test (hf : Test f) (hσ : 0 < σ) (x : ℝ) :
    Nice (fun u => f (x+σ*u)) := by
  refine nice_test (hf.slice (g := fun u => x+σ*u) (r := fun z => (z-x)/σ)
    (by fun_prop) (by fun_prop) ?_)
  intro u
  field_simp
  ring

theorem substitute (hσ : 0 < σ) (K x : ℝ) (g : ℝ → ℝ) :
    let w := Tilt.signedGraph K (σ,x)
    (∫ v, g v * weight K (σ^2) x w v) =
      (σ * weight K (σ^2) x w x) * ∫ u, g (x+σ*u) * Poisson.ρ K ((σ,x),u) := by
  intro w
  let F (v : ℝ) := g v * weight K (σ^2) x w v
  have he := Measure.integral_comp_mul_left (fun v => F (x+v)) σ
  rw [integral_add_left_eq_self,smul_eq_mul,abs_of_pos (inv_pos.mpr hσ)] at he
  have h := congrArg (fun z => σ*z) he
  rw [mul_inv_cancel_left₀ hσ.ne'] at h
  change (∫ v, F v) = _
  rw [← h,mul_assoc,← integral_const_mul (weight K (σ^2) x w x)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have hj : (KineticCanards.f x-w)/σ = Tilt.center K (σ,x) := by
    simp only [w,Tilt.signedGraph,sub_sub_cancel]
    field_simp
  simp only [F,weight_centered hσ,hj,Poisson.ρ,Poisson.potential,Tilt.density]
  ring

theorem normalize (hK : 128 ≤ K) (hσ : 0 < σ) (x : ℝ) (g : ℝ → ℝ) :
    (∫ v, g v ∂Gibbs.voltage K (σ^2) x (Tilt.graph K (σ^2) x)) =
      Reference.law K (σ,x) (fun u => g (x+σ*u)) := by
  have hp := sq_pos_of_pos hσ
  have hz : Gibbs.Z K (σ^2) x (Tilt.signedGraph K (σ,x)) =
      σ*weight K (σ^2) x (Tilt.signedGraph K (σ,x)) x * Poisson.Z K (σ,x) := by
    simpa only [Gibbs.Z,one_mul,Poisson.Z_eq] using substitute hσ K x (fun _ => 1)
  rw [Gibbs.voltage_integral hK hp,Circuit.signed_graph hK,hz,substitute hσ,Reference.law,
    Poisson.E_eq,mul_div_mul_left _ _ (mul_pos hσ (weight_pos ..)).ne']
  rfl

theorem image {ν : ProbabilityMeasure Plane} (hK : 128 ≤ K) (hσ : 0 < σ) (hν : Full ν)
    (he : ∀ f, Nice f → mean ν (fun p => f (U p)) = Reference.law K (σ,x) f) :
    project ν σ 0 x (Tilt.graph K (σ^2) x) = Gibbs.base hK (sq_pos_of_pos hσ) x := by
  let w := Tilt.graph K (σ^2) x
  let hd := sq_pos_of_pos hσ
  let : IsProbabilityMeasure _ := (project ν σ 0 x w).property.1
  let : IsProbabilityMeasure _ := (Gibbs.base hK hd x).property.1
  apply Subtype.ext
  apply measure_ext_smooth
  intro φ hf
  rw [hν.project_mean _ _ _ _ hf.cont,Gibbs.base,Gibbs.joint_integral hK hd _ _
    hf.cont.measurable (hf.integrable _),integral_dirac]
  have hh := he _ (affine_test (hf.fixed_w w) hσ x)
  rw [normalize hK hσ x (fun v => φ (point v w))]
  simpa only [frame,mul_zero,zero_mul,add_zero] using! hh

end Static
end KineticCanards.Response
