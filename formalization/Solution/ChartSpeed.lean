module
public import Solution.InverseRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Matching the regularized rate to the slow speed and the reciprocal stiffness. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}
namespace Chart
variable (C : Chart K R)

theorem speed_eq (b σ z : ℝ) : z*C.speed b (σ,z) = z-b*C.F (σ,z)^2 := by
  rw [← C.v_eq,speed]
  ring

theorem speed_zero (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2) (hz : z ∈ Icc (-1:ℝ) R) :
    2*(1/4) < C.speed b (0,z) := by
  have h₀ : 0 < b := by linarith [hb.1]
  rcases le_or_gt z 0 with h|h
  · have ha : b*z*C.v (0,z)^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₀.le h) (sq_nonneg _)
    unfold speed
    dsimp only
    linarith
  · apply (mul_lt_mul_iff_right₀ h).mp
    rw [C.speed_eq,C.cubic hK hz]
    have h₁ : z^2-z^3/3 ≤ 3/4*z := by nlinarith [mul_nonneg h.le (sq_nonneg (z-3/2))]
    linarith [mul_le_mul_of_nonneg_left h₁ h₀.le,mul_le_mul_of_nonneg_right hb.2.le h.le]

theorem safe_eq (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R, C.safeSpeed b (σ,z) = C.speed b (σ,z) := by
  have hu := uniform_lt (s := Icc (-1:ℝ) R) isCompact_Icc continuous_const
    (C.speed_smooth b).continuous (fun _ hz => C.speed_zero hK hb hz)
  exact hu.mono fun _ h z hz => clip_eq (by norm_num) (h z hz).le

theorem stiffness (hK : 128 ≤ K) (hr : 1 < R) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R, C.G (σ,z) = g K (C.jv (σ,z)) := by
  have hu : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R, C.jv (σ,z) < K-2 := by
    apply uniform_lt isCompact_Icc C.js.continuous continuous_const
    intro z hz
    rw [C.j_eq hK hr hz,j]
    nlinarith [sq_nonneg (z-1)]
  filter_upwards [hu] with σ h
  intro z hz
  rw [G,g,clip_eq zero_lt_one (by linarith [h z hz] : 2*1 ≤ K-C.jv (σ,z))]

theorem agrees (hK : 128 ≤ K) (hr : 1 < R) (hb : 49/100 < b ∧ b < 1/2) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R,
      C.G (σ,z) = 1/(K-Tilt.tangent K (σ^2) z) ∧
      C.B b (σ,z)*Tilt.tangent K (σ^2) z = Tilt.drift K b (σ^2) z := by
  filter_upwards [C.safe_eq hK hb,C.stiffness hK hr,C.correct,C.tangent hK hr] with σ ha hg he hj
  intro z hz
  rw [← hj z hz,hg z hz]
  refine ⟨rfl,?_⟩
  rw [B,ha z hz,Tilt.drift,← he z hz,← C.speed_eq,jv,← C.v_eq]
  have h₀ := C.v_pos σ z
  have h₁ := C.deriv_pos σ z
  field_simp

def H (b : ℝ) (p : ℝ × ℝ) := 4*C.v p*(b+C.G p)/C.safeSpeed b p

theorem h_smooth (b : ℝ) : ContDiff ℝ ∞ (C.H b) :=
  ((contDiff_const.mul C.vs).mul (contDiff_const.add C.g_smooth)).div
    (C.safe_smooth b) fun p => (C.safe_pos b p).ne'

theorem h_pos (hb : 0 < b) (p : ℝ × ℝ) : 0 < C.H b p :=
  div_pos (mul_pos (mul_pos (by norm_num) (C.v_pos _ _)) (add_pos hb (C.g_pos _)))
    (C.safe_pos _ _)

theorem h_rate (b σ z : ℝ) :
    C.H b (σ,z)*right C.F (σ,z) = 2*(b+C.G (σ,z))/C.B b (σ,z) := by
  have ha := C.safe_pos b (σ,z)
  have hv := C.v_pos σ z
  have hd := C.deriv_pos σ z
  unfold H B
  field_simp
  ring

theorem h_zero (hK : 128 ≤ K) (hr : 1 < R) (hb : 49/100 < b ∧ b < 1/2)
    (hz : z ∈ Icc (-1:ℝ) R) (hn : z ≠ 0) : C.H b (0,z) = rate K b z (C.F (0,z)) := by
  rw [H,rate,(C.stiffness hK hr).self_of_nhds z hz,C.j_eq hK hr hz,
    (C.safe_eq hK hb).self_of_nhds z hz,← C.speed_eq,← C.v_eq]
  rw [show 4*(z*C.v (0,z))*(b+g K (j z)) = z*(4*C.v (0,z)*(b+g K (j z))) by ring,
    mul_div_mul_left _ _ hn]

end Chart
end KineticCanards.Variance
