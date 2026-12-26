module
public import Solution.Quantile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The scalar zero-flux identity and comparison of translated densities. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.Gibbs

def force (K m w v : ℝ) := K*m - w - (K-1)*v - v^3 / 3

theorem force_eq (K m w v : ℝ) :
    force K m w v = f v - w - K * (v-m) := by unfold force f; ring

theorem logWeight_deriv (K D m w v : ℝ) :
    HasDerivAt (fun t => ((K*m-w) * t - (K-1) * t^2 / 2 - t^4 / 12) / D)
      (force K m w v / D) v := by
  have h := hasDerivAt_id' v
  convert! (((h.const_mul (K*m-w)).sub (((h.pow 2).const_mul (K-1)).div_const 2)).sub
    ((h.pow 4).div_const 12)).div_const D using 1
  unfold force
  ring

theorem weight_deriv (K D m w v : ℝ) :
    HasDerivAt (weight K D m w) (force K m w v / D * weight K D m w v) v := by
  rw [mul_comm]
  exact (logWeight_deriv K D m w v).exp

theorem density_deriv (K D m w v : ℝ) :
    HasDerivAt (ρ K D m w) (force K m w v / D * ρ K D m w v) v := by
  simpa only [ρ, mul_div_assoc] using! (weight_deriv K D m w v).div_const (Z K D m w)

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
include hK hd

theorem logDensity_deriv (m w v : ℝ) :
    HasDerivAt (fun s => log (ρ K D m w s)) (force K m w v / D) v := by
  simpa only [mul_div_cancel_right₀ _ (ρ_pos hK hd m w v).ne'] using
    (density_deriv K D m w v).log (ρ_pos hK hd m w v).ne'

/-- Comparing the two inputs after an additional voltage translation. -/
theorem logRatio_anti {m w n r h : ℝ} (hh : 0 ≤ h)
    (hin : (K*m-w) - (K*n-r) ≤ (K-1)*h) :
    Antitone (fun v => log (ρ K D m w (v+h)) - log (ρ K D n r v)) := by
  have hdiff (v : ℝ) :
      HasDerivAt (fun t => log (ρ K D m w (t+h)) - log (ρ K D n r t))
        (force K m w (v+h) / D - force K n r v / D) v := by
    simpa only [mul_one] using! ((logDensity_deriv hK hd m w (v+h)).comp v
      ((hasDerivAt_id' v).add_const h)).sub (logDensity_deriv hK hd n r v)
  apply antitone_of_deriv_nonpos (fun x => (hdiff x).differentiableAt)
  intro v
  rw [(hdiff v).deriv, sub_nonpos]
  apply div_le_div_of_nonneg_right _ hd.le
  have hc : v ^ 3 ≤ (v+h)^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone
    (le_add_of_nonneg_right hh)
  unfold force
  linarith

end KineticCanards.Gibbs
