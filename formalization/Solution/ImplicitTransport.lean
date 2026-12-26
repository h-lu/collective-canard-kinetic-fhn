module
public import Solution.WeightShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Global inverse of the cubic implicit step and the transport weight bound. -/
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


structure Field (a : ℝ → ℝ) (K x σ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  strong : 128 ≤ K
  small : |σ| ≤ 1
  center : |a 0| ≤ 1
  slope : ∀ u, HasDerivAt a (-(K-1+(x+σ*u)^2)) u

def jac (K x σ h u : ℝ) := 1+tick h*(K-1+(x+σ*u)^2)
def back (h : ℝ) (a : ℝ → ℝ) := Function.invFun (forward h a)
def step (h : ℝ) (a f : ℝ → ℝ) (x : ℝ) := noiseStep h f (back h a x)
def Short (h : ℝ) := 0 < h ∧ h ≤ 1/32

theorem tick_pos (hh : Short h) : 0 < tick h := by unfold tick; have := hh.1; positivity
theorem tick_le (hh : Short h) : tick h ≤ 1/2048 := by
  unfold tick; nlinarith [hh.1,hh.2]

namespace Field
variable (H : Field a K x σ)
include H

theorem direct (h : ℝ) : ContDiff ℝ ∞ (forward h a) :=
  contDiff_id.add (contDiff_const.mul H.smooth.neg)
theorem direct_deriv (h u : ℝ) : HasDerivAt (forward h a) (jac K x σ h u) u :=
  ((hasDerivAt_id' u).add ((H.slope u).neg.const_mul (tick h))).congr_deriv (by simp [jac])
theorem lower (h u : ℝ) : 1 ≤ jac K x σ h u := by
  have hi : 0 ≤ K-1+(x+σ*u)^2 := by linarith [H.strong,sq_nonneg (x+σ*u)]
  exact le_add_of_nonneg_right (mul_nonneg (by unfold tick; positivity) hi)
theorem pos (h u : ℝ) : 0 < jac K x σ h u := zero_lt_one.trans_le (H.lower ..)

theorem mono (h : ℝ) : StrictMono (forward h a) :=
  strictMono_of_deriv_pos fun u => (H.direct_deriv h u).deriv ▸ H.pos h u

theorem comparison (h : ℝ) : Monotone (fun u => forward h a u-u) := by
  have hd (u : ℝ) := (H.direct_deriv h u).sub (hasDerivAt_id' u)
  exact monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    (fun u => (sub_nonneg.mpr (H.lower h u)).trans_eq (hd u).deriv.symm)

theorem onto (h : ℝ) : Function.Surjective (forward h a) := by
  intro v
  let z := |v-forward h a 0|
  have hp : 0 ≤ z := abs_nonneg _
  have hl : -z ≤ v-forward h a 0 := neg_abs_le _
  have hu : v-forward h a 0 ≤ z := le_abs_self _
  obtain ⟨u,_,he⟩ := intermediate_value_Icc (show -z ≤ z by linarith)
    (H.direct h).continuous.continuousOn (show v ∈ Icc (forward h a (-z)) (forward h a z) from
      ⟨by linarith [H.comparison h (neg_nonpos.mpr hp)],by linarith [H.comparison h hp]⟩)
  exact ⟨_,he⟩

theorem right (h u : ℝ) : forward h a (back h a u) = u := Function.rightInverse_invFun (H.onto h) u
theorem left (h u : ℝ) : back h a (forward h a u) = u :=
  Function.leftInverse_invFun (H.mono h).injective u

theorem inverse (h : ℝ) : ContDiff ℝ ∞ (back h a) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  refine ScalarImplicit.root_smooth (F := fun p : ℝ × ℝ => forward h a p.2-p.1)
    ((H.direct h).comp contDiff_snd |>.sub contDiff_fst).contDiffAt
    ((H.direct_deriv h _).sub_const y) (H.pos ..).ne' univ_mem (Eventually.of_forall ?_)
  intro v t _
  change forward h a t-v = 0 ↔ _
  rw [sub_eq_zero]
  exact ⟨fun he => he ▸ (H.left h t).symm,fun he => he ▸ H.right h v⟩

theorem step_smooth (h : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (step h a f) :=
  (noise_smooth hf h).comp (H.inverse h)

theorem shift (h u : ℝ) : |u| ≤ |forward h a u|+tick h := by
  have hp : 0 ≤ tick h := by unfold tick; positivity
  have he : |forward h a 0| ≤ tick h := by
    simp only [forward,move,zero_add,abs_mul,abs_neg,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp H.center
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
    linarith [H.comparison h hu,le_abs_self (forward h a u),(abs_le.mp he).1]
  rw [abs_of_nonpos hu]
  linarith [H.comparison h hu,neg_le_abs (forward h a u),(abs_le.mp he).2]

theorem increment (hh : Short h) (m : ℕ) (u : ℝ) :
    noiseStep h (weight m) u ≤ (1+27*tick h)*weight m (forward h a u) := by
  have hp := tick_pos hh
  have hl := tick_le hh
  have hs := weight_comp m hp.le (by linarith) (H.shift h u)
  refine (noise_weight m u (by rw [abs_of_pos hh.1]; linarith [hh.2])).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+24*tick h)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (positive ..).le

end Field
end Tests
end KineticCanards.Response
