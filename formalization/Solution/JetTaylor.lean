module
public import Solution.BackwardStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform Taylor estimates for tests without a support restriction. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Dual
variable {V : Plane → ℝ} {B : ℝ}

theorem Jet.ray_error (hv : Jet 2 B V) (p q : Plane) (v w : ℝ) :
    |V (q + point v w) - V q - (v*dV V p + w*dW V p)| ≤
      (|v|+|w|) * (2*B*(Dist.dist q p + (|v|+|w|))) := by
  let X := fun t : ℝ => q + t • point v w
  let f := fun t => V (X t) - t * (v*dV V p + w*dW V p)
  let g := fun t => v*(dV V (X t) - dV V p) + w*(dW V (X t) - dW V p)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hx : HasDerivAt X (point v w) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (point v w)).const_add q
    have he := (hv.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hx
    rw [fderiv_point] at he
    convert! he.sub ((hasDerivAt_id' t).mul_const (v*dV V p + w*dW V p)) using 1
    unfold g
    ring
  have hg (t : ℝ) (ht : t ∈ Icc 0 1) :
      |g t| ≤ (|v|+|w|) * (2*B*(Dist.dist q p + (|v|+|w|))) := by
    have hx : ‖X t-p‖ ≤ Dist.dist q p + (|v|+|w|) := by
      rw [show X t-p = (q-p) + t • point v w from add_sub_right_comm _ _ _,dist_eq_norm_sub]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (point_norm_le _ _)
    have hh := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv.nonneg)
    unfold g
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (((hv.diff axisV).dist _ _).trans hh) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (((hv.diff axisW).dist _ _).trans hh) (abs_nonneg _))
  have he := scalar_error hd hg
  simp only [f,X,one_smul,one_mul,zero_smul,add_zero,zero_mul,sub_zero] at he
  rwa [sub_right_comm]

theorem Jet.shift_error (hv : Jet 2 B V) (p : Plane) (k : ℝ) :
    |V (shift k p) - V p - k*dV V p| ≤ 2*B*|k|^2 := by
  have he := hv.ray_error p p k 0
  rw [shift_add]
  simp only [dist_self,zero_add,abs_zero,add_zero,zero_mul] at he
  exact he.trans (le_of_eq (by ring))

theorem Jet.voltage_error (hv : Jet 3 B V) (p : Plane) (k : ℝ) :
    |V (shift k p) - V p - k*dV V p - k^2/2*dV (dV V) p| ≤ 2*B*|k|^3 := by
  let f := fun s => V (shift (s*k) p) - (s*k)*dV V p - (s*k)^2/2*dV (dV V) p
  let g := fun s => k * (dV V (shift (s*k) p) - dV V p - (s*k)*dV (dV V) p)
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have hs := (hasDerivAt_id' s).mul_const k
    have hh : HasDerivAt (fun r => V (shift r p)) (dV V (shift (s*k) p)) (s*k) :=
      (hv.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (shift_deriv _ _)
    convert! (((hh.comp s hs).sub (hs.mul_const (dV V p))).sub
      (((hs.pow 2).div_const 2).mul_const (dV (dV V) p))) using 1
    simp only [g,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have hg (s : ℝ) (hs : s ∈ Icc 0 1) : |g s| ≤ 2*B*|k|^3 := by
    have he := (hv.diff axisV).shift_error p (s*k)
    have hy := pow_le_pow_left₀ (abs_nonneg _) (abs_smul_unit hs k) 2
    unfold g
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hy
      (mul_nonneg (by norm_num) hv.nonneg))) (abs_nonneg k)).trans
    exact le_of_eq (by ring)
  have he := scalar_error hd hg
  simp only [f,one_mul,zero_mul,shift_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div] at he
  convert! he using 2
  ring

end KineticCanards.Dual
