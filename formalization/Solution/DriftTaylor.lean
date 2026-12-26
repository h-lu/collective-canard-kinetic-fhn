module
public import Solution.PathIntegral
public import Solution.NoiseTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Shift the polynomial onto the compactly supported derivatives. Even
when the spatial state only has a second moment, the resulting error is
bounded by three powers of the increment alone. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KineticCanards.Driven

def oneTerm (K ε : ℝ) (V : Plane → ℝ) (p : Plane) :=
  (K-1+(p 0)^2) * dV V p + (-ε)*dW V p

def twoTerm (V : Plane → ℝ) (p : Plane) := (-(p 0)) * dV V p

def threeTerm (V : Plane → ℝ) (p : Plane) := (1/3:ℝ) * dV V p

theorem first_expand (K b a ε m : ℝ) (V : Plane → ℝ) (p : Plane) (k : ℝ) :
    first K b a ε m V p k =
      spatial K b a ε 0 m V (shift k p) +
      k * oneTerm K ε V (shift k p) +
      k^2 * twoTerm V (shift k p) + k^3 * threeTerm V (shift k p) := by
  unfold first oneTerm twoTerm threeTerm spatial f Gibbs.force
  rw [show shift k p 0 = p 0 + k from rfl,show shift k p 1 = p 1 from rfl]
  ring

variable {V : Plane → ℝ}

theorem spatial_shift (hv : Test V) (K b a ε D M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (m : ℝ), |m| ≤ M → ∀ (p : Plane) (k : ℝ),
      |spatial K b a ε D m V (shift k p) - spatial K b a ε D m V p| ≤ L * |k| := by
  obtain ⟨L,hL⟩ := (hv.spatial_test K b a ε D 0).lip
  obtain ⟨R,hR⟩ := (hv.diff (point 1 0)).lip
  refine ⟨L + |K| * |M| * R,by positivity,?_⟩
  intro m hm p k
  have hs := hL.dist_le_mul (shift k p) p
  have ht := hR.dist_le_mul (shift k p) p
  rw [Real.dist_eq,dist_shift] at hs ht
  rw [spatial_split K b a ε D m,spatial_split K b a ε D m _ p,
    add_sub_add_comm,← mul_sub,add_mul,mul_assoc (|K| * |M|)]
  refine (abs_add_le _ _).trans (add_le_add hs ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) (abs_nonneg _)) ht
    (abs_nonneg _) (by positivity)

def modulus (k : ℝ) := |k| + |k|^2 + |k|^3

theorem first_error (hv : Test V) (K b a ε M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (m : ℝ), |m| ≤ M → ∀ (p : Plane) (k : ℝ),
      |first K b a ε m V p k - spatial K b a ε 0 m V p| ≤ L * modulus k := by
  have hd : Test (dV V) := hv.diff _
  have hw : Test (dW V) := hv.diff _
  have ho : Test (oneTerm K ε V) :=
    (hd.mul (ψ := fun p => K-1+(p 0)^2) (by fun_prop)).add (hw.mul contDiff_const)
  have ht : Test (twoTerm V) := hd.mul (ψ := fun p => -(p 0)) (by fun_prop)
  have hr : Test (threeTerm V) := hd.mul contDiff_const
  obtain ⟨A,hA,aA⟩ := spatial_shift hv K b a ε 0 M
  obtain ⟨B,hB,aB⟩ := ho.sup_bound
  obtain ⟨C,hC,aC⟩ := ht.sup_bound
  obtain ⟨E,hE,aE⟩ := hr.sup_bound
  refine ⟨A+B+C+E,by positivity,?_⟩
  intro m hm p k
  rw [first_expand,add_sub_right_comm,add_sub_right_comm,add_sub_right_comm]
  have hh := aA m hm p k
  have hi : |k * oneTerm K ε V (shift k p)| ≤ |k| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (aB _) (abs_nonneg _)
  have hj : |k^2 * twoTerm V (shift k p)| ≤ |k|^2 * C := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (aC _) (by positivity)
  have hk : |k^3 * threeTerm V (shift k p)| ≤ |k|^3 * E := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (aE _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hh hi)) hj)) hk).trans ?_)
  unfold modulus
  rw [mul_add,mul_add]
  have h₁ := mul_le_mul_of_nonneg_right (show A+B ≤ A+B+C+E by linarith) (abs_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_right (show C ≤ A+B+C+E by linarith) (sq_nonneg |k|)
  have h₃ := mul_le_mul_of_nonneg_right (show E ≤ A+B+C+E by linarith)
    (pow_nonneg (abs_nonneg k) 3)
  linarith

end KineticCanards.Driven
