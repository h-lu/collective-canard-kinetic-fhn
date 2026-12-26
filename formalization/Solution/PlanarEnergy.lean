module

public import Solution.RestPoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An exponential Lyapunov function replacing the cycle comparison in §2.1.

Put ξ = X + p and v = Y_rest − Y. Then
  ξ' = v − (p² − c) ξ + p ξ² − ξ³/3,    v' = −ε (ξ + bv).
The factor exp(2pv/ε) cancels the cubic term in the derivative of the
energy. The remaining quadratic form in (ξ²,v) is positive definite,
including when p² = c. Compact trapping is obtained separately.
-/

@[expose] public section
noncomputable section

open Set Filter Real
open scoped Topology

namespace KineticCanards.Planar

def value (p ε ξ v : ℝ) : ℝ :=
  exp (2 * p * v / ε) * (2 * p ^ 2 * ξ ^ 2 + 2 * p * v - ε) + ε

def loss (b c p ξ v : ℝ) : ℝ :=
  (p ^ 2 - c) * ξ ^ 2 + ξ ^ 4 / 3 + b * p * v * ξ ^ 2 + b * v ^ 2

def rate (b c p ε ξ v : ℝ) : ℝ :=
  -(4 * p ^ 2 * exp (2 * p * v / ε)) * loss b c p ξ v

theorem value_pos {p ε ξ v : ℝ} (hp : 0 < p) (hε : 0 < ε) (hne : ξ ≠ 0 ∨ v ≠ 0) :
    0 < value p ε ξ v := by
  by_cases hv : v = 0
  · subst v
    have hx := hne.resolve_right (not_not.mpr rfl)
    simp only [value, mul_zero, zero_div, exp_zero, one_mul, add_zero, sub_add_cancel]
    positivity
  · let t := 2 * p * v / ε
    have ht : t ≠ 0 := div_ne_zero (mul_ne_zero (by positivity) hv) hε.ne'
    have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (neg_ne_zero.mpr ht))
      (mul_pos hε (exp_pos t))
    have h' : ε * exp t * exp (-t) = ε := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h'] at h
    have he : ε * t = 2 * p * v := mul_div_cancel₀ _ hε.ne'
    have hterm : 0 ≤ exp t * (2 * p ^ 2 * ξ ^ 2) := by positivity
    change 0 < exp t * (2 * p ^ 2 * ξ ^ 2 + 2 * p * v - ε) + ε
    linarith [congrArg (fun x => exp t * x) he]

theorem loss_pos {b c p ξ v : ℝ} (hb : 0 < b) (hc : c ≤ p ^ 2) (hp : b * p ^ 2 < 1)
    (hne : ξ ≠ 0 ∨ v ≠ 0) : 0 < loss b c p ξ v := by
  rcases eq_or_ne ξ 0 with h | h
  · subst ξ
    have hv := hne.resolve_left (not_not.mpr rfl)
    simp only [loss, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
      mul_zero, zero_div, zero_add]
    positivity
  · have h₁ := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg ξ)
    have h₂ := mul_nonneg hb.le (sq_nonneg (v + p * ξ ^ 2 / 2))
    have h₃ := mul_pos (sub_pos.mpr hp) (show 0 < ξ ^ 4 by positivity)
    unfold loss
    linarith [show 0 < ξ ^ 4 by positivity]

theorem rate_neg {b c p ε ξ v : ℝ} (hb : 0 < b) (hp : 0 < p)
    (hc : c ≤ p ^ 2) (hbp : b * p ^ 2 < 1) (hne : ξ ≠ 0 ∨ v ≠ 0) :
    rate b c p ε ξ v < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (loss_pos hb hc hbp hne)

theorem value_deriv {b c p ε : ℝ} (hε : 0 < ε) {ξ v : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt ξ
      (v t - (p ^ 2 - c) * ξ t + p * ξ t ^ 2 - ξ t ^ 3 / 3) s t)
    (hv : HasDerivWithinAt v (-ε * (ξ t + b * v t)) s t) :
    HasDerivWithinAt (fun r => value p ε (ξ r) (v r)) (rate b c p ε (ξ t) (v t)) s t := by
  have hm := hv.const_mul (2 * p)
  have he := (hm.div_const ε).exp
  have hl := ((((hx.pow 2).const_mul (2 * p ^ 2)).add hm).sub_const ε)
  unfold value rate loss
  convert (he.mul hl).add_const ε using 1
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

def V (c p ε : ℝ) (z : Plane) := value p ε (z 0 + p) (rest c p 1 - z 1)
def D (b c p ε : ℝ) (z : Plane) := rate b c p ε (z 0 + p) (rest c p 1 - z 1)

theorem coordinates_ne {c p : ℝ} {z : Plane} (hz : z ≠ rest c p) :
    z 0 + p ≠ 0 ∨ rest c p 1 - z 1 ≠ 0 := by
  by_contra! h
  apply hz
  ext i
  fin_cases i
  · change z 0 = -p
    linarith [h.1]
  · exact (sub_eq_zero.mp h.2).symm

theorem V_deriv {c b p ε : ℝ} (hε : 0 < ε) {u : ℝ → Plane} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (field c b (offset b c p) ε (u t)) s t) :
    HasDerivWithinAt (fun r => V c p ε (u r)) (D b c p ε (u t)) s t := by
  apply value_deriv (ξ := fun r => u r 0 + p) (v := fun r => rest c p 1 - u r 1) hε
  · convert (coord_deriv hu 0).add_const p using 1
    simp only [field_voltage, rest_recovery]
    ring
  · convert (coord_deriv hu 1).const_sub (rest c p 1) using 1
    simp only [field_recovery, rest_recovery, offset]
    ring

end KineticCanards.Planar
