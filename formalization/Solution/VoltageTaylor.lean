module
public import Solution.Generator
public import Solution.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Taylor bounds uniform in the starting point and the size of a real
voltage increment. The remainder uses only a Lipschitz constant for the
last retained derivative. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ContDiff
namespace KineticCanards

@[simp] theorem shift_zero (p : Plane) : shift 0 p = p := dist_eq_zero.mp (by simp)

theorem shift_deriv (p : Plane) (t : ℝ) : HasDerivAt (fun r => shift r p) (point 1 0) t := by
  simpa only [mul_one,one_smul] using!
    (hasDeriv_voltage (p 0 + t) (p 1)).scomp t ((hasDerivAt_id' t).const_add (p 0))

theorem Test.shift_deriv {V : Plane → ℝ} (h : Test V) (p : Plane) (t : ℝ) :
    HasDerivAt (fun r => V (shift r p)) (dV V (shift t p)) t :=
  (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (KineticCanards.shift_deriv p t)

theorem scalar_error {f g : ℝ → ℝ} {L : ℝ} (hf : ∀ s, HasDerivAt f (g s) s)
    (h : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ L) : |f 1 - f 0| ≤ L := by
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt)
    (C := L) (fun s hs => by rw [Real.norm_eq_abs]; exact h s hs)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [Real.norm_eq_abs] using he

theorem abs_smul_unit {s : ℝ} (hs : s ∈ Icc 0 1) (k : ℝ) : |s*k| ≤ |k| := by
  rw [abs_mul,abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hs.2

theorem Test.linear_error {V : Plane → ℝ} (h : Test V) {L : ℝ≥0}
    (hL : LipschitzWith L (dV V)) (p : Plane) (k : ℝ) :
    |V (shift k p) - V p - k * dV V p| ≤ L * |k|^2 := by
  let f := fun s => V (shift (s*k) p) - (s*k) * dV V p
  let g := fun s => k * (dV V (shift (s*k) p) - dV V p)
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    have hs := (hasDerivAt_id' s).mul_const k
    convert! ((h.shift_deriv p _).comp s hs).sub (hs.mul_const (dV V p)) using 1
    unfold g
    ring
  have hg (s : ℝ) (hs : s ∈ Icc 0 1) : |g s| ≤ L*|k|^2 := by
    have hd := hL.dist_le_mul (shift (s*k) p) p
    rw [Real.dist_eq,dist_shift] at hd
    unfold g
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left
      (hd.trans (mul_le_mul_of_nonneg_left (abs_smul_unit hs k) L.coe_nonneg)) (abs_nonneg k)).trans
    exact le_of_eq (by ring)
  have he := scalar_error hf hg
  simp only [f,one_mul,zero_mul,shift_zero,sub_zero] at he
  rwa [sub_right_comm]

theorem Test.quadratic_error {V : Plane → ℝ} (h : Test V) {L : ℝ≥0}
    (hL : LipschitzWith L (dV (dV V))) (p : Plane) (k : ℝ) :
    |V (shift k p) - V p - k * dV V p - k^2/2 * dV (dV V) p| ≤ L * |k|^3 := by
  let f := fun s => V (shift (s*k) p) - (s*k)*dV V p - (s*k)^2/2*dV (dV V) p
  let g := fun s => k * (dV V (shift (s*k) p) - dV V p - (s*k)*dV (dV V) p)
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    have hs := (hasDerivAt_id' s).mul_const k
    convert! (((h.shift_deriv p _).comp s hs).sub (hs.mul_const (dV V p))).sub
      (((hs.pow 2).div_const 2).mul_const (dV (dV V) p)) using 1
    simp only [g,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have hg (s : ℝ) (hs : s ∈ Icc 0 1) : |g s| ≤ L*|k|^3 := by
    have he := (h.diff (point 1 0)).linear_error hL p (s*k)
    have hy := pow_le_pow_left₀ (abs_nonneg _) (abs_smul_unit hs k) 2
    unfold g
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left hy L.coe_nonneg)) (abs_nonneg k)).trans
    exact le_of_eq (by ring)
  have he := scalar_error hf hg
  simp only [f,one_mul,zero_mul,shift_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div] at he
  convert! he using 2
  ring

end KineticCanards
