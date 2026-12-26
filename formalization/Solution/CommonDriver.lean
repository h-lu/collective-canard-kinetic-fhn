module
public import Solution.Restart
import Mathlib.Tactic.Linarith

/-! Subtracting paths driven by the same continuous input cancels the
noise. No classical time derivative of the physical voltages is used. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KineticCanards.Driven

variable {K b ε u t : ℝ} (h : Range K b ε) (h₀ : Range K b 0) (a : ℝ) (m : Signal) (p : Plane) (g : Signal)

theorem path_deriv (i : Fin 2) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => path h a m p g r i)
      (vector K b a ε m g t (path h a m p g t) i) (Ici t) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t ((solves h a m p g).right ht)

theorem centered_voltage (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => path h a m p g r 0)
      (Gibbs.force K (m t) (state h a m p g t 1) (state h a m p g t 0)) (Ici t) t :=
  path_deriv h a m p g 0 ht

theorem right_translate {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivWithinAt f d (Ici (t-u)) (t-u)) :
    HasDerivWithinAt (fun r => f (r-u)) d (Ici t) t := by
  have hm : MapsTo (fun r => r-u) (Ici t) (Ici (t-u)) := fun _ hr => sub_le_sub_right hr _
  simpa only [mul_one] using! hd.comp t ((hasDerivAt_id' t).sub_const u).hasDerivWithinAt hm


theorem recovery_const (ht : 0 ≤ t) : state h₀ a m p g t 1 = p 1 := by
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivWithinAt (fun r => path h₀ a m p g r 1) 0 (Ioi s) s := by
    simpa only [vector,drift_recovery,zero_mul] using
      (path_deriv h₀ a m p g 1 hs.1.le).mono Ioi_subset_Ici_self
  have hc : Continuous (fun r => path h₀ a m p g r 1) :=
    (coordinate_lipschitz 1).continuous.comp (path_continuous h₀ a m p g)
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hc.continuousOn hd
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero,path_zero] at he
  exact sub_eq_zero.mp he.symm

def gapValue (h : Range K b 0) (a : ℝ) (m l : Signal) (p q : Plane) (g : Signal) (r : ℝ) :=
  path h a m p g r 0 - path h a l q g r 0

theorem gap_eq (l : Signal) (q : Plane) (r : ℝ) :
    gapValue h₀ a m l p q g r = state h₀ a m p g r 0 - state h₀ a l q g r 0 := by
  rw [state_voltage,state_voltage,add_sub_add_right_eq_sub]
  rfl

theorem gap_deriv (l : Signal) (q : Plane) (ht : 0 ≤ t) :
    HasDerivWithinAt (gapValue h₀ a m l p q g)
      (K*(m t - l t) - (p 1-q 1) - friction K (state h₀ a m p g t 0) (state h₀ a l q g t 0) *
        gapValue h₀ a m l p q g t) (Ici t) t := by
  have he := (centered_voltage h₀ a m p g ht).sub (centered_voltage h₀ a l q g ht)
  rw [force_difference,recovery_const h₀ a m p g ht,recovery_const h₀ a l q g ht,
    ← gap_eq] at he
  exact he

theorem path_gap (q : Plane) (n : ℝ) (ht : u ≤ t) {M : ℝ → ℝ}
    (hm : ∀ v ≥ u, m (v-u) = M v) :
    Fast.Gap K M n u t p q (state h₀ a m p g (t-u))
      (state h₀ a (ContinuousMap.const ℝ n) q g (t-u)) := by
  let l := ContinuousMap.const ℝ n
  have hs := sub_nonneg.mpr ht
  refine ⟨recovery_const h₀ a m p g hs,recovery_const h₀ a l q g hs,
    fun r => gapValue h₀ a m l p q g (r-u),fun r =>
      friction K (state h₀ a m p g (r-u) 0) (state h₀ a l q g (r-u) 0),
      ?_,gap_eq h₀ a m p g l q _,?_,?_⟩
  · simp only [sub_self,gapValue,path_zero]
  · have h₁ : Continuous (fun r => path h₀ a m p g r 0) :=
      (coordinate_lipschitz 0).continuous.comp (path_continuous h₀ a m p g)
    have h₂ : Continuous (fun r => path h₀ a l q g r 0) :=
      (coordinate_lipschitz 0).continuous.comp (path_continuous h₀ a l q g)
    exact ((h₁.sub h₂).comp (continuous_id'.sub continuous_const)).continuousOn
  intro v hv
  refine ⟨friction_lower _ _ _,?_⟩
  have he := right_translate (gap_deriv h₀ a m p g l q (sub_nonneg.mpr hv.1))
  rw [hm v hv.1] at he
  exact he

end KineticCanards.Driven
