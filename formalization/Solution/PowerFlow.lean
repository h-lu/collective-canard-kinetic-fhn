module
public import Solution.PathMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At one fixed positive time the law of the transition admits a
polynomial Foster–Lyapunov bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.Moments
open Driven

def factor (c : ℝ) (n : ℕ) := ((n:ℝ)+1)*(2/c)^n

theorem factor_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < factor c n := by
  unfold factor
  positivity

theorem power_drift {x d B c : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hc : 0 < c)
    (h : d ≤ -c*x+B) (n : ℕ) :
    (↑(n+1 : ℕ):ℝ)*x^n*d ≤ -(c/2)*x^(n+1)+factor c n*B^(n+1) := by
  push_cast
  rcases le_total (c/2*x) B with ht | ht
  · have ht' : x ≤ (2/c)*B := by field_simp; linarith
    have hi := pow_le_pow_left₀ hx ht' n
    rw [mul_pow] at hi
    have he : ((n:ℝ)+1)*x^n*B ≤ factor c n*B^(n+1) := by
      unfold factor
      rw [pow_succ,← mul_assoc _ _ B,mul_assoc ((n:ℝ)+1) _ (B^n)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) hB
    rw [pow_succ]
    have hl : x^n ≤ ((n:ℝ)+1)*x^n := le_mul_of_one_le_left (by positivity) (by simp)
    linarith [mul_le_mul_of_nonneg_right hl (mul_nonneg hc.le hx),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n:ℝ)+1)*x^n),
      mul_nonneg (mul_nonneg hc.le hx) (pow_nonneg hx n)]
  · have ht' : d ≤ -(c/2)*x := by linarith
    have hl : x^n ≤ ((n:ℝ)+1)*x^n := le_mul_of_one_le_left (by positivity) (by simp)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right hl (mul_nonneg hc.le hx),
      mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ ((n:ℝ)+1)*x^n),
      mul_nonneg (factor_pos hc n).le (pow_nonneg hB (n+1))]

theorem scalar_drift {t c : ℝ} {F B : ℝ → ℝ} (ht : 0 ≤ t)
    (hc : 0 < c) (hf : Continuous F) (hb : Continuous B) (hp : ∀ x, 0 ≤ B x)
    (hd : ∀ s ∈ Ico 0 t, ∃ d, HasDerivWithinAt F d (Ici s) s ∧ d ≤ -c*F s+B s) :
    F t ≤ exp (-(c*t))*F 0 + ∫ s in Icc 0 t, B s := by
  let G := fun s => exp (-(c*s))*F 0 + ∫ r in (0:ℝ)..s, B r
  have hg (s : ℝ) : HasDerivAt G (-c*exp (-(c*s))*F 0 + B s) s := by
    convert! (((((hasDerivAt_id' s).const_mul c).neg).exp).mul_const (F 0)).add
      (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 s)
        hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt) using 1
    simp only [Pi.neg_apply]
    ring
  choose! d hd₁ hd₂ using hd
  have he : F t ≤ G t := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    apply image_le_of_deriv_right_lt_deriv_boundary hf.continuousOn hd₁
      (by simp [G,hδ.le]) (fun s => (hg s).add_const δ) _ (right_mem_Icc.mpr ht)
    intro s hs he
    apply (hd₂ s hs).trans_lt
    rw [he]
    have hi : 0 ≤ ∫ r in (0:ℝ)..s, B r :=
      intervalIntegral.integral_nonneg hs.1 (fun r _ => hp r)
    unfold G
    linarith [mul_nonneg hc.le hi,mul_pos hc hδ]
  simpa only [G,intervalIntegral.integral_of_le ht,integral_Icc_eq_integral_Ioc] using he

variable {K b a ε M T : ℝ} (hr : Driven.Range K b ε) (hb : b ∈ Ioc (0:ℝ) 1) (hε : 0 < ε)
    (m : Signal) (hm : ∀ s ≥ 0, |m s| ≤ M) (p : Plane) (g : Signal)
include hb hε hm

def source (K b a ε M : ℝ) (n : ℕ) (g : ℝ) := factor (ε*b) n*costAt K b a ε M g^(n+1)

theorem power_path (n : ℕ) (hT : 0 ≤ T) :
    energy ε (path hr a m p g T)^(n+1) ≤
      exp (-(ε*b/2*T))*energy ε p^(n+1) + ∫ s in Icc 0 T, source K b a ε M n (g s) := by
  have he := mul_pos hε hb.1
  let F := fun s => energy ε (path hr a m p g s)^(n+1)
  have hf : Continuous F := by unfold F energy; fun_prop
  have hg : Continuous (fun s => source K b a ε M n (g s)) := by
    unfold source costAt
    fun_prop
  have h₀ : F 0 = energy ε p^(n+1) := by simp [F]
  rw [← h₀]
  apply scalar_drift hT (half_pos he) hf hg (fun s =>
    mul_nonneg (factor_pos he n).le (pow_nonneg (cost_pos hb.1 hε _ _ _ _) _))
  intro s hs
  have hx := (path_deriv hr a m p g 0 hs.1).pow 2
  have hy := (path_deriv hr a m p g 1 hs.1).pow 2
  have ht := ((hx.const_mul ε).add hy).pow (n+1)
  simp only [Nat.add_sub_cancel,Nat.cast_ofNat,Nat.reduceSub,pow_one,vector,drift_voltage,
    drift_recovery] at ht
  exact ⟨_,ht,power_drift (energy_pos hε _) (cost_pos hb.1 hε _ _ _ _) he
    (drift_le hr hb.1 hb.2 (hm s hs.1) a (g s) (path hr a m p g s)) n⟩

end KineticCanards.Moments
