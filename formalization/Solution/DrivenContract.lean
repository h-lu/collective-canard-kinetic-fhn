module
public import Solution.DrivenDependence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contraction in the mean signal with an exponential weight, on
arbitrarily long compact time intervals. -/
@[expose] public section
noncomputable section
open Set Filter Metric Real
open scoped Topology InnerProductSpace
namespace KineticCanards.Driven

def rate (K : ℝ) := 2 + 2*K^2

theorem rate_pos (K : ℝ) : 0 < rate K := by unfold rate; positivity

theorem exp_barrier {K R t : ℝ} (ht : 0 ≤ t) (hR : 0 < R)
    {u u' : ℝ → Plane} (hc : ContinuousOn u (Icc 0 t)) (hu : u 0 = 0)
    (hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt u (u' s) (Ici s) s)
    (h : ∀ s ∈ Ico 0 t, 2 * ⟪u s,u' s⟫_ℝ ≤
      2 * ‖u s‖^2 + K^2 * (R*exp (rate K*s))^2) :
    ‖u t‖ ≤ R/2 * exp (rate K*t) := by
  let B := fun s => (R/2 * exp (rate K*s))^2
  have hB (s : ℝ) : HasDerivAt B (2 * rate K * B s) s := by
    convert! ((((hasDerivAt_id' s).const_mul (rate K)).exp).const_mul (R/2)).pow 2 using 1
    simp only [B,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  apply image_le_of_deriv_right_lt_deriv_boundary (f := fun s => ‖u s‖^2)
    (f' := fun s => 2 * ⟪u s,u' s⟫_ℝ) (hc.norm.pow 2)
    (fun s hs => (hd s hs).norm_sq)
    (by simp [hu,B]; positivity) hB _ (right_mem_Icc.mpr ht)
  intro s hs he
  have h' := h s hs
  rw [he] at h'
  apply h'.trans_lt
  have he' : K^2 * (R * exp (rate K*s))^2 = 4*K^2*B s := by unfold B; ring
  rw [he']
  have hp : 0 < B s := by unfold B; positivity
  unfold rate
  linarith

variable {K b ε : ℝ} (h : Range K b ε) (a : ℝ) {m n : Signal}
    (p : Plane) (g : Signal) {R t : ℝ}

theorem path_contract (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hm : ∀ s ∈ Icc 0 t, |m s - n s| ≤ R*exp (rate K*s)) :
    ‖path h a m p g t - path h a n p g t‖ ≤ R/2 * exp (rate K*t) := by
  rcases eq_or_lt_of_le hR with rfl | hR
  · have he : EqOn m n (Icc 0 t) := fun s hs =>
      sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [zero_mul] using hm s hs))
    rw [causal h a p ht he (show EqOn g g _ from fun _ _ => rfl)]
    simp
  let u := path h a m p g
  let v := path h a n p g
  let D := fun s => vector K b a ε m g s (u s) - vector K b a ε n g s (v s)
  have hu := solves h a m p g
  have hv := solves h a n p g
  apply exp_barrier (u := u-v) (u' := D) ht hR ((hu.cont.sub hv.cont).mono Icc_subset_Ici_self)
    (by simp [u,v]) (fun s hs => (hu.right hs.1).sub (hv.right hs.1))
  intro s hs
  apply (energy_split (G := drift K b a ε (n s) (g s) (v s))
    (dissipative h a (m s) (g s) (u s) (v s))).trans
  rw [mean_dist,mul_pow,sq_abs,sq_abs]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hR.le (exp_pos _).le)]
                      exact hm s (Ico_subset_Icc_self hs))) (sq_nonneg _)) _

theorem state_contract (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hm : ∀ s ∈ Icc 0 t, |m s - n s| ≤ R*exp (rate K*s)) :
    ‖state h a m p g t - state h a n p g t‖ ≤ R/2 * exp (rate K*t) := by
  rw [state,state,shift_add,shift_add,add_sub_add_right_eq_sub]
  exact path_contract h a p g ht hR hm

end KineticCanards.Driven
