module
public import Solution.RisePerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Localization for velocity deviations and accelerations, including parameter differences. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

namespace Rise
variable {Y Z : ℝ → ℝ} (P : Rise L R N κ)

variable (Q : Rise L R N κ) {δ : ℝ}

def trackLip (L : ℝ) := L*(reserve (strength L) (devCost L)+(lip L+L)*(L*cap L))
def accel (L : ℝ) := L^2*cap L+4*L^2+1
def accelLip (L : ℝ) := L*trackLip L+L^2*cap L+remLip L+L

theorem trackLip_pos (T : P.Tame) : 0 < trackLip L := by
  have := P.scales.lp
  have := P.lip_pos T
  have := P.cap_pos T
  have := (by positivity : 0 < 2*L^2).trans_le (P.dev_cost T)
  have := T.window.cp
  unfold trackLip reserve
  positivity

theorem track_vary (T : P.Tame) (U : Q.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |(speed Y t-P.B t)-(speed Z t-Q.B t)| ≤ trackLip L*δ*error κ N R t := by
  have hl := P.scales.lp
  have hv := P.lip_pos T
  have hd := H.nn
  rw [trackLip,mul_assoc,mul_assoc]
  apply P.scale_down h ht
  rw [show P.amp Y t*((speed Y t-P.B t)-(speed Z t-Q.B t)) =
    (P.dev Y t-Q.dev Z t) - (P.amp Y t-Q.amp Z t)*(speed Z t-Q.B t) by
      rw [← P.amp_cancel h ht,← Q.amp_cancel g ht]; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add (P.dev_vary Q T U h g H ht) (mul_le_mul
    (P.amp_vary Q T h g H ht) (Q.track U g ht) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem rhs_bound (T : P.Tame) (h : P.Solution Y) (ht : t ∈ seg) :
    |P.rhs t (speed Y t)| ≤ accel L*source κ N R t := by
  have hl := P.scales.lp
  have hc := P.cap_pos T
  have hd := T.window.drag_nonneg ht
  have hn := mul_nonneg P.scales.np.le (P.scales.layer_bounds ht).1.le
  unfold rhs
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_sub_comm (P.B t)]
  refine (add_le_add (mul_le_mul (P.X_drag ht) (P.track T h ht) (abs_nonneg _)
    (by positivity)) (P.forcing t ht _ (P.speed_range h ht))).trans ?_
  have hh := mul_le_mul_of_nonneg_left (T.window.drag_error ht)
    (mul_nonneg (sq_nonneg L) hc.le)
  unfold accel source budget
  unfold source at hh
  linarith only [hh,mul_le_mul_of_nonneg_right P.scales.mg_le hn,
    mul_nonneg (sq_nonneg L) hn,P.scales.pos]

theorem force_vary (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |P.F t+P.G t*speed Y t-(Q.F t+Q.G t*speed Z t)| ≤
      (remLip L+L)*δ*source κ N R t := by
  have hl := P.scales.lp
  have hd := H.nn
  have hs : R ≤ source κ N R t := le_add_of_nonneg_left
    (mul_nonneg P.scales.np.le (P.scales.layer_bounds ht).1.le)
  have hi := H.slope t ht
  have hu := P.rem_vary Q T h g H ht
  unfold rem at hu
  rw [sub_sub_sub_comm] at hu
  have hh := abs_sub_le (P.F t+P.G t*speed Y t-(Q.F t+Q.G t*speed Z t))
    (deriv (fun z => P.B z^2) t-deriv (fun z => Q.B z^2) t) (0:ℝ)
  simp only [sub_zero] at hh
  linarith only [hh,hu,hi,mul_le_mul_of_nonneg_left hs (mul_nonneg hl.le hd)]

theorem rhs_vary (T : P.Tame) (U : Q.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |P.rhs t (speed Y t)-Q.rhs t (speed Z t)| ≤ accelLip L*δ*source κ N R t := by
  have hl := P.scales.lp
  have hc := P.cap_pos T
  have hv := P.trackLip_pos T
  have hd := T.window.drag_nonneg ht
  have hp := H.nn
  rw [show P.rhs t (speed Y t)-Q.rhs t (speed Z t) =
    (P.F t+P.G t*speed Y t-(Q.F t+Q.G t*speed Z t)) -
      (P.X t*((speed Y t-P.B t)-(speed Z t-Q.B t)) +
        (P.X t-Q.X t)*(speed Z t-Q.B t)) by unfold rhs; ring]
  apply (abs_sub _ _).trans
  have ha := mul_le_mul (P.X_drag ht) (P.track_vary Q T U h g H ht)
    (abs_nonneg _) (by positivity)
  have hb := mul_le_mul (H.x t ht) (Q.track U g ht) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ha hb
  refine (add_le_add (P.force_vary Q T h g H ht)
    ((abs_add_le _ _).trans (add_le_add ha hb))).trans ?_
  unfold accelLip
  linarith only [mul_le_mul_of_nonneg_left (T.window.drag_error ht)
    (show 0 ≤ (L*trackLip L+L^2*cap L)*δ by positivity)]

end Rise
end KineticCanards.Speed
