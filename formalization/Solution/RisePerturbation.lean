module
public import Solution.RiseDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Perturbation of the relaxing equation for the square of the velocity. -/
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

def dragLip (L : ℝ) := L*(L + L^2*(lip L+L))
def remLip (L : ℝ) := 2*L + L*lip L
def devCost (L : ℝ) := 2*L^2+remLip L + dragLip L*cap L

theorem damp_upper (h : P.Solution Y) (ht : t ∈ seg) :
    |P.damp Y t| ≤ L^2*drag N t := by
  have hl := P.scales.lp
  have hd := mul_nonneg P.scales.np.le (sub_nonneg.mpr ht.2)
  change 0 ≤ drag N t at hd
  rw [damp,abs_div,abs_of_pos (P.amp_pos h ht),div_le_iff₀ (P.amp_pos h ht)]
  refine (P.X_drag ht).trans ?_
  rw [show L*drag N t = L^2*drag N t*(1/L) by field_simp]
  exact mul_le_mul_of_nonneg_left (P.amp_range h ht).1 (by positivity)

theorem amp_vary (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |P.amp Y t-Q.amp Z t| ≤ (lip L+L)*δ := by
  rw [amp,amp,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (P.vary_le Q T h g H ht) (H.target t ht))

theorem damp_vary (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |P.damp Y t-Q.damp Z t| ≤ dragLip L*δ*drag N t := by
  have hl := P.scales.lp
  have hd := T.window.drag_nonneg ht
  rw [dragLip,mul_assoc,mul_assoc]
  apply P.scale_down h ht
  rw [show P.amp Y t*(P.damp Y t-Q.damp Z t) =
    (P.X t-Q.X t)-Q.damp Z t*(P.amp Y t-Q.amp Z t) by
      unfold damp
      have := P.amp_pos h ht
      have := Q.amp_pos g ht
      field_simp
      ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (H.x t ht) (mul_le_mul (Q.damp_upper g ht)
    (P.amp_vary Q T h g H ht) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem rem_vary (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |P.rem Y t-Q.rem Z t| ≤ remLip L*δ*source κ N R t := by
  have hl := P.scales.lp
  have hr := P.scales.pos
  have hd := H.nn
  have hs : R ≤ source κ N R t := le_add_of_nonneg_left
    (mul_nonneg P.scales.np.le (P.scales.layer_bounds ht).1.le)
  have hv := mul_le_mul (T.linear t ht) (P.vary_le Q T h g H ht)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hv
  rw [rem,rem,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  rw [show P.F t+P.G t*speed Y t-(Q.F t+Q.G t*speed Z t) =
      ((P.F t+P.G t*speed Z t)-(Q.F t+Q.G t*speed Z t))+P.G t*(speed Y t-speed Z t) by ring]
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add
    (H.forcing t ht _ (Q.speed_range g ht)) hv)) (H.slope t ht)).trans ?_
  have := P.lip_pos T
  unfold remLip
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ (L+L*lip L)*δ by positivity)]

theorem dev_init (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) : |P.dev Y 0-Q.dev Z 0| ≤ 2*L^2*δ := by
  have hl := P.scales.lp
  have he : (0:ℝ) ∈ seg := by simp
  rw [dev,dev,h.zero,g.zero,show (0:ℝ)-P.B 0^2-(0-Q.B 0^2) = -(P.B 0^2-Q.B 0^2) by ring,abs_neg,sq_sub_sq,abs_mul]
  have ha : |P.B 0+Q.B 0| ≤ 2*L :=
    (abs_add_le _ _).trans (by linarith [P.target_abs he,Q.target_abs he])
  exact (mul_le_mul ha (H.target 0 he) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem dev_cost (T : P.Tame) : 2*L^2 ≤ devCost L := by
  have := P.scales.lp
  have := P.lip_pos T
  have := P.cap_pos T
  unfold devCost remLip dragLip
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem dev_vary (T : P.Tame) (U : Q.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |P.dev Y t-Q.dev Z t| ≤ reserve (strength L) (devCost L)*δ*error κ N R t := by
  have hl := P.scales.lp
  have hc := P.cap_pos T
  have hv := P.lip_pos T
  have hd := H.nn
  have hh := mul_le_mul_of_nonneg_right (P.dev_cost T) hd
  rw [show reserve (strength L) (devCost L)*δ = reserve (strength L) (devCost L*δ) by
    unfold reserve; ring]
  refine T.window.localized (F := P.dev Y - Q.dev Z)
    ((h.cont.sub (P.cb.pow 2)).sub (g.cont.sub (Q.cb.pow 2)))
    ((by positivity : 0 ≤ 2*L^2*δ).trans hh) ((P.dev_init Q h g H).trans hh) ?_ ht
  intro z hz
  have hz' := Ioo_subset_Icc_self hz
  refine ⟨_,_,(P.dev_deriv T h hz').sub (Q.dev_deriv U g hz'),P.damp_lower h hz',?_⟩
  rw [Pi.sub_apply, show P.rem Y z-P.damp Y z*P.dev Y z -
      (Q.rem Z z-Q.damp Z z*Q.dev Z z)+P.damp Y z*(P.dev Y z-Q.dev Z z) =
      (P.rem Y z-Q.rem Z z) - (P.damp Y z-Q.damp Z z)*Q.dev Z z by ring]
  have hs := T.window.drag_nonneg hz'
  have hu : 0 < dragLip L := by unfold dragLip; positivity
  apply (abs_sub _ _).trans
  rw [abs_mul]
  refine (add_le_add (P.rem_vary Q T h g H hz') (mul_le_mul
    (P.damp_vary Q T h g H hz') (Q.dev_bound U g hz') (abs_nonneg _) (by positivity))).trans ?_
  unfold devCost
  linarith only [mul_le_mul_of_nonneg_left (T.window.drag_error hz')
    (show 0 ≤ dragLip L*δ*cap L by positivity),
    mul_nonneg (mul_nonneg (sq_nonneg L) hd) (T.window.source_pos hz').le]

end Rise
end KineticCanards.Speed
