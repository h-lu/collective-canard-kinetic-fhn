module
public import Solution.TwinSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weights that transmit endpoint data and arbitrary first-order errors to a fold. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

namespace Seam
variable {L J H M A B δ : ℝ} {D E F G Y Z : ℝ → ℝ}

def size (a c N t : ℝ) := envelope a c N (N^4) (√N) 1 t
def input (a c N t : ℝ) := load a c N (N^4) (√N) 1 t
def Equation (a : ℝ) (D Y F : ℝ → ℝ) := ContinuousOn Y (Icc a 1) ∧
  ∀ t ∈ Ioo a 1, HasDerivAt Y (F t-D t*Y t) t

namespace Window
variable (S : Window a c N)
include S

theorem skew (ht : t ∈ Icc a 1) : drag N t * size a c N t ≤ input a c N t :=
  S.dom S.sp.le _ _ ht

theorem input_le (ht : t ∈ Icc a 1) : √N + drag N t ≤ input a c N t := by
  unfold input load
  linarith only [mul_nonneg (pow_nonneg S.np.le 4) (mul_nonneg (S.dr ht)
    (show 0 ≤ tail a c N t from (exp_pos _).le))]

theorem input_pos (ht : t ∈ Icc a 1) : 0 < input a c N t :=
  (add_pos_of_pos_of_nonneg S.sp (S.dr ht)).trans_le (S.input_le ht)

theorem size_pos (ht : t ∈ Icc a 1) : 0 < size a c N t := by
  unfold size envelope
  have := S.kp ht
  have : 0 < tail a c N t := exp_pos _
  positivity

theorem size_le (hab : a < b) (ht : t ∈ Icc b 1) : size a c N t ≤ decay a b c + 2 := by
  have := S.np
  refine (S.cap (pow_nonneg this.le 4) S.sp.le hab ht 1).trans_eq ?_
  field_simp
  ring

theorem controlled (he : Equation a D Y F) (hD : ∀ t ∈ Ioo a 1, c*drag N t ≤ D t)
    (hM : 0 ≤ M) (hi : |Y a| ≤ M*N^4)
    (hf : ∀ t ∈ Ioo a 1, |F t| ≤ M*input a c N t) (ht : t ∈ Icc a 1) :
    |Y t| ≤ 4/c*M*size a c N t := by
  let m := 4/c*M
  have hc := S.pos
  have hp : 0 ≤ m := by unfold m; positivity
  have hu : M ≤ m := le_mul_of_one_le_left hM
    ((le_div_iff₀ hc).mpr (by linarith [S.small]))
  rw [show 4/c*M*size a c N t = envelope a c N (m*N^4) (m*√N) m t by
    change m*size a c N t = _
    unfold size envelope
    ring]
  apply S.bounded (by positivity) (by positivity) hp he.1
    (hi.trans (mul_le_mul_of_nonneg_right hu (by positivity))) _ ht
  intro z hz
  refine ⟨_,_,he.2 z hz,hD z hz,?_⟩
  rw [sub_add_cancel]
  exact (hf z hz).trans_eq (by unfold input m load; field_simp)

end Window
end Seam
end KineticCanards.Speed
