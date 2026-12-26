module

public import Solution.Separated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recovery observables in the kinetic equation, with no voltage cutoff. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace KineticCanards
open KineticCanards.Trunc

theorem separated_cut_bound {φ : ℝ → ℝ} {C A B : ℝ}
    (h : Bound C) (hφ : Test φ) (ha : ∀ w, |φ w| ≤ A) (hb : ∀ w, |deriv φ w| ≤ B)
    (K b a ε D m : ℝ) (p : Plane) (n : ℕ) :
    |spatial K b a ε D m (separated (cut n) φ) p| ≤
    ((((2 + |K| * (1 + |m|)) * C + C) * A + |ε| * (1 + |a| + |b|) * B) +
      |D| * (C*A)) * envelope p := by
  rw [separated_spatial (cut_test n) hφ,add_mul,add_mul]
  have H := voltageDrift_cut_bound h K m p n
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,mul_right_comm _ A]
      exact mul_le_mul H (ha _) (abs_nonneg _) ((abs_nonneg _).trans H)
    · rw [abs_mul,abs_mul,mul_right_comm _ B]
      have h₁ := recoveryDrift_bound b a ε p
      exact mul_le_mul h₁ ((mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _)).trans (hb _))
        (by positivity) ((abs_nonneg _).trans h₁)
  · rw [abs_mul,abs_mul]
    refine le_trans ?_ (le_mul_of_one_le_right ?_ (one_le_envelope _))
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h.second n _) (ha _) (abs_nonneg _) h.nonneg) (abs_nonneg _)
    · exact mul_nonneg (abs_nonneg _) (mul_nonneg h.nonneg ((abs_nonneg _).trans (ha 0)))

theorem FP.vertical {K b a ε D : ℝ} {I : Set ℝ} {μ : ℝ → Law}
    (hfp : FP K b a ε D I μ) (hI : TimeDomain I) {φ : ℝ → ℝ} (hφ : Test φ) :
    EvolvesOn I (fun t => ∫ p, φ (p 1) ∂(μ t).val)
      (fun t => ∫ p, recoveryDrift b a ε p * deriv φ (p 1) ∂(μ t).val) ∧
    AEStronglyMeasurable
      (fun t => ∫ p, recoveryDrift b a ε p * deriv φ (p 1) ∂(μ t).val) (volume.restrict I) := by
  obtain ⟨C,h⟩ := bound_exists
  obtain ⟨A,hA,ha⟩ := hφ.bound
  obtain ⟨B,_,hb⟩ := hφ.deriv_test.bound
  let V := fun n => separated (cut n) φ
  have hV : ∀ n, Test (V n) := fun n => (cut_test n).separated_test hφ
  let F := fun n t => spatial K b a ε D (x (μ t)) (V n)
  let W := fun t => (((2 + |K| * (1 + |x (μ t)|)) * C + C) * A + |ε| * (1 + |a| + |b|) * B) +
      |D| * (C*A)
  have hw : ContinuousOn W I := by
    have hx := hfp.1.meanX
    unfold W
    fun_prop
  apply EvolvesOn.expectation_limit hI hfp.1 (V := F)
    (v := fun _ p => recoveryDrift b a ε p * deriv φ (p 1))
    (A := fun n t => ∫ p, V n p ∂(μ t).val)
    (fun n => hfp.evolves hI (hV n)) _ _ _ hw
  · intro n t p
    exact separated_cut_bound h hφ ha hb _ _ _ _ _ _ p n
  · intro t p
    filter_upwards [eventually_cut (p 0)] with n hn
    unfold F V
    rw [separated_spatial (cut_test _) hφ,hn.1,hn.2.1,hn.2.2]
    simp
  · intro t _
    apply limit_expectation (μ t) (v := fun p => φ (p 1)) (C := A)
      (fun n => (hV n).cont)
    · intro n p
      rw [show V n p = cut n (p 0) * φ (p 1) from rfl,abs_mul]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _)).trans (ha _)).trans
        (le_mul_of_one_le_right hA (one_le_envelope _))
    · intro p
      filter_upwards [eventually_cut (p 0)] with n hn
      simp [V,separated,hn.1]
  · exact fun n => ((hV n).spatial_continuous hfp.1 K b a ε D).aestronglyMeasurable
      hI.closed.measurableSet
  · exact fun n t => ((hV n).spatial_test K b a ε D (x (μ t))).cont

end KineticCanards
