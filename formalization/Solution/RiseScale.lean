module
public import Solution.SpeedWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Turn and fold estimates for the scaled rising equation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

def budget (L R N κ t : ℝ) := 4*L^2*R + margin L*N*layer κ N t
def allowance (L R N t : ℝ) := gain L R*kernel N t
def tilt (L R N t : ℝ) := gain L R*(N*kernel N t^2)

namespace Scales
variable (S : Scales L R N κ)
include S

theorem atten (ht : t ∈ seg) : budget L R N κ t ≤ 2*margin L*N := by
  have h₀ := mul_le_mul_of_nonneg_left (S.layer_bounds ht).2 S.mass.le
  have h₁ := S.g_le.trans (mul_le_mul_of_nonneg_left S.sq S.mg.le)
  unfold gain at h₁
  unfold budget
  linarith [S.mass]

theorem tilt_pos (ht : t ∈ seg) : 0 < tilt L R N t :=
  mul_pos S.gp (mul_pos S.np (sq_pos_of_pos (one_div_pos.mpr (S.den_pos ht))))

theorem kernel_peak (ht : t ∈ seg) (h : N*(1-t) ≤ √N) :
    1/4 ≤ N*kernel N t^2 := by
  have hd := S.den_pos ht
  have hh : √N+N*(1-t) ≤ 2*√N := by linarith
  have he := pow_le_pow_left₀ hd.le hh 2
  rw [mul_pow,sq_sqrt S.np.le] at he
  rw [kernel,div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity : 0 < (√N+N*(1-t))^2)]
  linarith

theorem small (ht : t ∈ seg) :
    budget L R N κ t < 32*margin L*N*(1-t)+tilt L R N t := by
  rcases le_total t (1/2) with h|h
  · linarith [S.tilt_pos ht,S.atten ht,S.mass,mul_le_mul_of_nonneg_left h S.mass.le]
  have he := mul_le_mul_of_nonneg_left (S.layer_late h) S.mg.le
  have hl : budget L R N κ t < gain L R / 4 := by
    unfold budget gain
    linarith [mul_le_mul_of_nonneg_right S.mg_le S.pos.le,
      mul_le_mul_of_nonneg_right (show 1 ≤ L^2 by nlinarith [S.large]) S.pos.le,S.pos]
  rcases le_total (N*(1-t)) (√N) with hx|hx
  · have hh : gain L R / 4 ≤ tilt L R N t := by
      unfold tilt
      linarith [mul_le_mul_of_nonneg_left (S.kernel_peak ht hx) S.gp.le]
    linarith [mul_nonneg S.mass.le (sub_nonneg.mpr ht.2)]
  · linarith [S.g_le,mul_le_mul_of_nonneg_left hx S.mg.le,S.tilt_pos ht,S.gp]

theorem allow_deriv (ht : t ∈ seg) : HasDerivAt (allowance L R N) (tilt L R N t) t :=
  (S.kernel_deriv ht).const_mul (gain L R)

theorem allow_cont : ContinuousOn (allowance L R N) seg :=
  fun _ ht => (S.allow_deriv ht).continuousAt.continuousWithinAt

end Scales

structure Rise (L R N κ : ℝ) where
  X : ℝ → ℝ
  B : ℝ → ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ
  scales : Scales L R N κ
  cx : ContinuousOn X seg
  cb : ContinuousOn B seg
  cf : ContinuousOn F seg
  cg : ContinuousOn G seg
  x : ∀ t ∈ seg, X t ∈ Icc (N*(1-t)/L) (L*N*(1-t))
  target : ∀ t ∈ seg, B t ∈ Icc (1/L) L
  forcing : ∀ t ∈ seg, ∀ v ∈ Icc 0 (3*L), |F t+G t*v| ≤ budget L R N κ t

namespace Rise
variable (P : Rise L R N κ)
def constPart (t : ℝ) := P.X t*P.B t + P.F t
def linPart (t : ℝ) := P.G t-P.X t
def rhs (t v : ℝ) := P.X t*(P.B t-v)+(P.F t+P.G t*v)
def Solution (Y : ℝ → ℝ) := Turn P.constPart P.linPart Y

theorem lin (t v : ℝ) : P.constPart t + P.linPart t*v = P.rhs t v := by
  unfold constPart linPart rhs
  ring

theorem fast (ht : t ∈ seg) (hv : x ≤ 1/(2*L)) :
    32*margin L*N*(1-t) ≤ P.X t*(P.B t-x) := by
  have hp := P.scales.lp
  have hn := P.scales.np
  have hl : 1/(2*L) ≤ P.B t - x := by
    have hh : 1/L = 2*(1/(2*L)) := by field_simp
    linarith [(P.target t ht).1]
  rw [← P.scales.mg_id,show 1/(2*L^2)*N*(1-t) = N*(1-t)/L*(1/(2*L)) by field_simp]
  exact mul_le_mul (P.x t ht).1 hl (by positivity)
    ((div_nonneg (mul_nonneg hn.le (sub_nonneg.mpr ht.2)) hp.le).trans (P.x t ht).1)

theorem slow (ht : t ∈ seg) (hv : 2*L ≤ x) :
    P.X t*(P.B t-x) ≤ -(32*margin L*N*(1-t)) := by
  have hp := P.scales.lp
  have hn := P.scales.np
  have hl : 1/(2*L) ≤ x-P.B t := by
    have hh : 1/(2*L) ≤ L := (div_le_iff₀ (by positivity)).mpr (by nlinarith [P.scales.large])
    linarith [(P.target t ht).2]
  rw [← P.scales.mg_id,show 1/(2*L^2)*N*(1-t) = N*(1-t)/L*(1/(2*L)) by field_simp]
  have he := mul_le_mul (P.x t ht).1 hl (by positivity)
    ((div_nonneg (mul_nonneg hn.le (sub_nonneg.mpr ht.2)) hp.le).trans (P.x t ht).1)
  linarith

end Rise
end KineticCanards.Speed
