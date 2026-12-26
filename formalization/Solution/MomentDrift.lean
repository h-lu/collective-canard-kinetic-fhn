module
public import Solution.MomentProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moment identity for a linear observation with a common noise increment. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : E → ℝ}


variable (L : E →L[ℝ] ℝ)

theorem power_one (n : ℕ) (p v : E) : D₁ (fun p => L p^(n+1)) p v =
    (↑(n+1:ℕ):ℝ)*L p^n*L v := by
  apply once ((Probe.linear L).pow _).smooth
  simp only [map_add,map_smul,smul_eq_mul]
  simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (L v)).const_add (L p)).pow (n+1)

theorem power_two (n : ℕ) (p v : E) : D₂ (fun p => L p^(n+2)) p v =
    (↑(n+2:ℕ):ℝ)*(↑(n+1:ℕ):ℝ)*L p^n*(L v)^2 := by
  apply twice ((Probe.linear L).pow _).smooth
  simp only [power_one,map_add,map_smul,smul_eq_mul]
  have he := (((hasDerivAt_id' (0:ℝ)).mul_const (L v)).const_add (L p)).pow (n+1)
  refine ((he.const_mul (↑(n+2:ℕ):ℝ)).mul_const (L v)).congr_deriv ?_
  simp only [zero_mul,add_zero,Nat.add_sub_cancel]
  ring

def source (n : ℕ) (x v a : ℝ) := x^(n+1)*v+((n:ℝ)+1)/2*x^n*a^2

theorem power_gen (n : ℕ) (p b a : E) :
    gen (fun p => L p^(n+2)) p b a =
      (↑(n+2:ℕ):ℝ)*source n (L p) (L b) (L a) := by
  rw [gen,power_one,power_two,source]
  push_cast
  ring

theorem source_bound (n : ℕ) (u : E → ℝ) (a : ℝ) (hu : Moderate u) :
    Moderate (fun p => source n (L p) (u p) a) := by
  have hi := Probe.linear_bound L
  exact ((hi.pow _).mul hu).add (((Moderate.const _).mul (hi.pow _)).mul (Moderate.const _))

theorem source_shift {n : ℕ} {x v a k : ℝ} (hk : 0 < k) :
    source n x v a = k*source n x (v/k) (a/√k) := by
  rw [source,source,div_pow,sq_sqrt hk.le]
  field_simp

end KineticCanards.Response
