module
public import Solution.ExtendedTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The evolution of the Poisson observable under an arbitrary weak
solution. The mean in the generator is not required to be frozen. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Gibbs
open KineticCanards.Dual

def potential (K D m w : ℝ) (p : Plane) := Φ K D m w (p 0)

def rateAt (K D m w n : ℝ) (p : Plane) :=
  K*(m-p 0) + (K*(n-m) - (p 1-w))*U K D m w (p 0)

def level (K D m w : ℝ) (μ : Law) := ∫ p, potential K D m w p ∂μ.val

def flux (K D m w : ℝ) (μ : Law) := ∫ p, rateAt K D m w (x μ) p ∂μ.val

variable {K D m w : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
include hK hd

theorem potential_smooth (m w : ℝ) : ContDiff ℝ ∞ (potential K D m w) := by
  unfold potential
  have hh := Φ_smooth hK hd m w
  fun_prop

theorem potential_partials (m w : ℝ) (p : Plane) :
    dV (potential K D m w) p = U K D m w (p 0) ∧ dW (potential K D m w) p = 0 ∧
    dV (dV (potential K D m w)) p = deriv (U K D m w) (p 0) := by
  have hs := potential_smooth hK hd m w
  have he : ∀ v r, potential K D m w (point v r) = Φ K D m w v := fun _ _ => rfl
  have h := point_eta p
  have hh (v r : ℝ) : dV (potential K D m w) (point v r) = U K D m w v := by
    rw [← dV_slice hs]
    simp_rw [he,deriv_Φ hK hd]
  rw [← h]
  refine ⟨hh _ _,?_,?_⟩
  · rw [← dW_slice hs]
    simp [he]
  · rw [← dV_slice (partial_smooth hs _)]
    simp_rw [hh,point_zero]

theorem potential_spatial (m w b a ε n : ℝ) :
    spatial K b a ε D n (potential K D m w) = rateAt K D m w n := by
  ext p
  obtain ⟨h₁,h₂,h₃⟩ := potential_partials hK hd m w p
  rw [spatial,h₁,h₂,h₃,rateAt]
  have h := stein hK hd m w (p 0)
  rw [force_eq] at h
  linarith

variable (hw : w = Tilt.graph K D m)
include hw
theorem potential_jet : Jet 1 (2*K*π+2) (potential K D m w) := by
  have hs := potential_smooth hK hd m w
  have hp := mul_pos (show 0 < K by linarith) pi_pos
  apply Jet.build hs (fun p => (Φ_bound hK hd m w hw (p 0)).trans (by linarith))
  intro e he
  refine ⟨partial_smooth hs e,fun p => ?_⟩
  have hh := potential_partials hK hd m w p
  rcases he with rfl | rfl
  · change |dV _ _| ≤ _
    rw [hh.1]
    linarith [U_bound hK hd m w hw (p 0)]
  · change |dW _ _| ≤ _
    rw [hh.2.1,abs_zero]
    linarith

theorem rate_bound (n : ℝ) (p : Plane) :
    |rateAt K D m w n p| ≤
      (K*(|m|+1) + (|K*(n-m)|+1+|w|)*2)*envelope p := by
  have hk : 0 ≤ K := by linarith
  have ho := one_le_envelope p
  have h₁ := coord_le_envelope p 0
  have h₂ := coord_le_envelope p 1
  have he (r : ℝ) := le_mul_of_one_le_right (abs_nonneg r) ho
  unfold rateAt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hk,add_mul, mul_assoc, mul_right_comm _ 2]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hk
    linarith [abs_sub m (p 0),he m]
  · have hh : |K*(n-m) - (p 1-w)| ≤ (|K*(n-m)|+1+|w|)*envelope p := by
      linarith [abs_sub (K*(n-m)) (p 1-w), abs_sub (p 1) w, he (K*(n-m)),he w]
    exact mul_le_mul hh ((U_bound hK hd m w hw _).trans (by norm_num))
      (abs_nonneg _) ((abs_nonneg _).trans hh)

theorem rate_integrable (n : ℝ) (μ : Law) : Integrable (rateAt K D m w n) μ.val := by
  have hc : Continuous (rateAt K D m w n) := by
    have hh := (U_smooth hK hd m w).continuous
    unfold rateAt
    fun_prop
  exact ((envelope_integrable μ).const_mul _).mono' hc.aestronglyMeasurable
    (ae_of_all _ (rate_bound hK hd hw n))

theorem potential_integrable (μ : Law) : Integrable (potential K D m w) μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  exact Integrable.of_bound (potential_smooth hK hd m w).continuous.aestronglyMeasurable _
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (Φ_bound hK hd m w hw (p 0)))

theorem flux_evolution {b a ε : ℝ} {I : Set ℝ} {μ : ℝ → Law} (hI : TimeDomain I)
    (hf : FP K b a ε D I μ) :
    EvolvesOn I (fun t => level K D m w (μ t)) (fun t => flux K D m w (μ t)) ∧
    ∀ s ∈ I, ∀ t ∈ I, IntervalIntegrable (fun r => flux K D m w (μ r)) volume s t := by
  have hh := hf.extended hI (potential_jet hK hd hw)
    (L := K*(|m|+1) + (|K*(0-m)|+1+|w|)*2) (by
      rw [potential_spatial hK hd]; exact rate_bound hK hd hw 0)
  have he : applied K b a ε D (fun t => x (μ t)) μ (potential K D m w) =
      fun t => flux K D m w (μ t) := by
    ext t
    rw [applied,potential_spatial hK hd]
    rfl
  rw [he] at hh
  exact hh

end KineticCanards.Gibbs
