module
public import Solution.RiseSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A rational barrier for localized forcing at a turn and Gaussian-width damping near the fold. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

def drag (N t : ℝ) := N*(1-t)
def error (κ N R t : ℝ) := layer κ N t + R*kernel N t
def source (κ N R t : ℝ) := N*layer κ N t + R
def loss (κ N t : ℝ) := -(2*κ*N*layer κ N t/(1+κ*N*t))
def rate (κ N R t : ℝ) := loss κ N t+R*(N*kernel N t^2)

structure Damp (L R N κ c : ℝ) : Prop extends Scales L R N κ where
  cp : 0 < c
  cu : c ≤ 1
  slow : 16*κ ≤ c

namespace Damp
variable (S : Damp L R N κ c)
include S

theorem drag_nonneg (ht : t ∈ seg) : 0 ≤ drag N t :=
  mul_nonneg S.np.le (sub_nonneg.mpr ht.2)

theorem layer_deriv (ht : t ∈ seg) : HasDerivAt (layer κ N) (loss κ N t) t := by
  have hh := S.rate
  have hn := S.np
  have hp := ht.1
  convert! (hasDerivAt_const t (1:ℝ)).div
    (((hasDerivAt_const_mul (κ*N)).const_add 1).pow 2) (by dsimp; positivity) using 1
  simp only [loss,layer,Pi.pow_apply]
  field_simp
  ring

theorem rate_deriv (ht : t ∈ seg) : HasDerivAt (error κ N R) (Speed.rate κ N R t) t :=
  (S.layer_deriv ht).add ((S.kernel_deriv ht).const_mul R)

theorem error_cont : ContinuousOn (error κ N R) seg :=
  fun _ ht => (S.rate_deriv ht).continuousAt.continuousWithinAt

theorem error_pos (ht : t ∈ seg) : 0 < error κ N R t :=
  add_pos (S.layer_bounds ht).1 (mul_pos S.pos (one_div_pos.mpr (S.den_pos ht)))

theorem source_pos (ht : t ∈ seg) : 0 < source κ N R t :=
  add_pos (mul_pos S.np (S.layer_bounds ht).1) S.pos

theorem loss_lower (ht : t ∈ seg) : -(c/8)*(N*layer κ N t) ≤ loss κ N t := by
  have hn := S.np
  have hp := (S.layer_bounds ht).1
  have h₁ : 1 ≤ 1+κ*N*t := le_add_of_nonneg_right (mul_nonneg (mul_pos S.rate hn).le ht.1)
  have hh := div_le_self (mul_nonneg (mul_pos (mul_pos two_pos S.rate) hn).le hp.le) h₁
  unfold loss
  linarith [mul_le_mul_of_nonneg_right S.slow (mul_pos hn hp).le]

theorem kernel_lower (ht : t ∈ seg) :
    c/4 ≤ N*kernel N t^2+c*drag N t*kernel N t := by
  have hn := S.np
  have hp : 0 < kernel N t := one_div_pos.mpr (S.den_pos ht)
  have hc := S.cp
  rcases le_total (N*(1-t)) (√N) with he|he
  · linarith [S.cu,S.kernel_peak ht he,mul_nonneg (mul_nonneg hc.le (S.drag_nonneg ht)) hp.le]
  have hh : 1/2 ≤ drag N t * kernel N t := by
    rw [drag,kernel,mul_one_div,le_div_iff₀ (S.den_pos ht)]
    linarith
  linarith [mul_le_mul_of_nonneg_left hh hc.le,mul_nonneg hn.le (sq_nonneg (kernel N t))]

theorem barrier_lower (ht : t ∈ seg) :
    c/16 * source κ N R t ≤ Speed.rate κ N R t+c*drag N t*error κ N R t := by
  have hh := mul_le_mul_of_nonneg_right (S.kernel_lower ht) S.pos.le
  have hl := S.loss_lower ht
  have hp := mul_pos S.cp (mul_pos S.np (S.layer_bounds ht).1)
  have hg := mul_pos S.cp S.pos
  unfold source Speed.rate error
  rcases le_total t (1/2) with he|he
  · have hd : N/2 ≤ drag N t := by unfold drag; nlinarith [S.np]
    linarith [mul_le_mul_of_nonneg_right hd (mul_pos S.cp (S.layer_bounds ht).1).le]
  · linarith [mul_le_mul_of_nonneg_left (S.layer_late he) S.cp.le,
      mul_nonneg (S.drag_nonneg ht) hp.le,
      mul_nonneg (S.drag_nonneg ht) (mul_pos S.cp (S.layer_bounds ht).1).le]

theorem drag_error (ht : t ∈ seg) : drag N t * error κ N R t ≤ source κ N R t := by
  have he : drag N t * kernel N t ≤ 1 := by
    rw [drag,kernel,mul_one_div,div_le_iff₀ (S.den_pos ht)]
    linarith [sqrt_nonneg N]
  have hd : drag N t ≤ N := mul_le_of_le_one_right S.np.le (by linarith [ht.1])
  unfold error source
  linarith [mul_le_mul_of_nonneg_right he S.pos.le,
    mul_le_mul_of_nonneg_right hd (S.layer_bounds ht).1.le]

end Damp
end KineticCanards.Speed
