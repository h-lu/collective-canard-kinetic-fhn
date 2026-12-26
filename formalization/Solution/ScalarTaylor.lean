module
public import Solution.BundleAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Taylor estimates used with a polynomial envelope around the base point. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

namespace Tests
variable {f g a : ℝ → ℝ} {n m : ℕ} {B C : ℝ}
variable {φ ψ ξ : ι → ℝ → ℝ} {d e : ι → ℝ}


theorem scalar_one (hf : Differentiable ℝ f)
    (hb : ∀ z, |z| ≤ |h| → |deriv f (u+z)| ≤ B) :
    |f (u+h)-f u| ≤ B*|h| := by
  have hd (s : ℝ) := (hf _).hasDerivAt.comp s (((hasDerivAt_id' s).mul_const h).const_add u)
  have he := scalar_error (L := B*|h|) (g := fun s => deriv f (u+s*h)*(1*h)) hd
    (fun s hs => by rw [one_mul,abs_mul]; exact mul_le_mul_of_nonneg_right (hb _ (abs_smul_unit hs _)) (abs_nonneg _))
  simpa using he

theorem scalar_two (hf : ContDiff ℝ ∞ f) (hp : 0 ≤ B)
    (hb : ∀ z, |z| ≤ |h| → |deriv (deriv f) (u+z)| ≤ B) :
    |f (u+h)-f u-h*deriv f u| ≤ B*|h|^2 := by
  let F (s : ℝ) := f (u+s*h)-s*h*deriv f u
  have hd (s : ℝ) : HasDerivAt F ((deriv f (u+s*h)-deriv f u)*h) s := by
    have hs := (hasDerivAt_id' s).mul_const h
    exact ((((hf.differentiable (by simp) _).hasDerivAt.comp s (hs.const_add u))).sub
      (hs.mul_const _)).congr_deriv (by ring)
  have hg (s : ℝ) (hs : s ∈ seg) : |(deriv f (u+s*h)-deriv f u)*h| ≤ B*|h|^2 := by
    rw [abs_mul,sq,← mul_assoc]
    have hm := abs_smul_unit hs h
    exact mul_le_mul_of_nonneg_right ((scalar_one
      ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)) (fun z hz => hb z (hz.trans hm))).trans
      (mul_le_mul_of_nonneg_left hm hp)) (abs_nonneg _)
  have he := scalar_error hd hg
  simp only [F,zero_mul,one_mul,add_zero,sub_zero] at he
  rwa [sub_right_comm]

theorem scalar_three (hf : ContDiff ℝ ∞ f) (hp : 0 ≤ B)
    (hb : ∀ z, |z| ≤ |h| → |deriv (deriv (deriv f)) (u+z)| ≤ B) :
    |f (u+h)-f u-h*deriv f u-h^2/2*deriv (deriv f) u| ≤ B*|h|^3 := by
  let F (s : ℝ) := f (u+s*h)-s*h*deriv f u-(s*h)^2/2*deriv (deriv f) u
  have hd (s : ℝ) : HasDerivAt F ((deriv f (u+s*h)-deriv f u-s*h*deriv (deriv f) u)*h) s := by
    have hs := (hasDerivAt_id' s).mul_const h
    refine (((((hf.differentiable (by simp) _).hasDerivAt.comp s (hs.const_add u))).sub
      (hs.mul_const _)).sub (((hs.pow 2).div_const 2).mul_const _)).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring
  have hg (s : ℝ) (hs : s ∈ seg) :
      |(deriv f (u+s*h)-deriv f u-s*h*deriv (deriv f) u)*h| ≤ B*|h|^3 := by
    rw [abs_mul,pow_succ,← mul_assoc]
    have hm := abs_smul_unit hs h
    exact mul_le_mul_of_nonneg_right ((scalar_two (contDiff_infty_iff_deriv.mp hf).2 hp
      (fun z hz => hb z (hz.trans hm))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hm _) hp)) (abs_nonneg _)
  have he := scalar_error hd hg
  simp only [F,zero_mul,one_mul,add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div] at he
  convert! he using 2
  ring

theorem Poly.around (hf : Poly φ) (hg : Poly ψ) :
    ∃ b : ι → ℝ → ℝ, Poly b ∧ ∀ i u, 0 ≤ b i u ∧
      ∀ z, |z| ≤ |ψ i u| → |φ i (u+z)| ≤ b i u := by
  obtain ⟨m,C,hc,h⟩ := hf
  have ha : Poly (fun i u => |ψ i u|) := hg.mono fun _ _ => by rw [abs_abs]
  have ht : Poly (fun (_ : ι) u => |u|) := Poly.coord.mono fun _ _ => by rw [abs_abs]
  refine ⟨_,(Poly.const C).mul (((Poly.const 1).add (ht.add ha)).pow m),fun i u =>
    ⟨by positivity,fun z hz => (h i _).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl ((abs_add_le ..).trans (add_le_add le_rfl hz))) _) hc.le

end Tests
end KineticCanards.Response
