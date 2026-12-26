module
public import Solution.SeamKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A localized forcing bound stable under relative changes of the damping coefficient. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

namespace Seam
variable {L J H M A B δ : ℝ} {D E F G Y Z : ℝ → ℝ}

def envelope (a c N J A B t : ℝ) := J*tail a c N t+A*kernel N t+B
def load (a c N J A B t : ℝ) := J*(drag N t*tail a c N t)+A+B*drag N t
def flow (a c N J A t : ℝ) := J*(-(c/2)*drag N t*tail a c N t)+A*(N*kernel N t^2)

namespace Window
variable (S : Window a c N)
include S

theorem envelope_deriv (J A B : ℝ) (ht : t ∈ Icc a 1) :
    HasDerivAt (envelope a c N J A B) (flow a c N J A t) t :=
  (((tail_deriv a c N t).const_mul J).add ((S.deriv ht).const_mul A)).add_const B

theorem positive (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : t ∈ Icc a 1) :
    0 ≤ envelope a c N J A B t :=
  add_nonneg (add_nonneg (mul_nonneg hj (exp_pos _).le) (mul_nonneg ha (S.kp ht).le)) hb

theorem dom (ha : 0 ≤ A) (J B : ℝ) (ht : t ∈ Icc a 1) :
    drag N t*envelope a c N J A B t ≤ load a c N J A B t := by
  unfold envelope load
  linarith only [mul_le_mul_of_nonneg_left (S.kd ht) ha]

theorem lower_force (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : t ∈ Icc a 1) :
    c/4*load a c N J A B t ≤ flow a c N J A t+c*drag N t*envelope a c N J A B t := by
  have ht' : 0 < tail a c N t := exp_pos _
  have hd := S.dr ht
  have hc := S.pos
  unfold load envelope flow
  linarith only [mul_le_mul_of_nonneg_left (S.lower ht) ha,
    show 0 ≤ J*c*drag N t*tail a c N t by positivity,show 0 ≤ B*c*drag N t by positivity]

theorem bounded (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ContinuousOn F (Icc a 1))
    (hi : |F a| ≤ J) (hd : ∀ z ∈ Ioo a 1, ∃ v d, HasDerivAt F v z ∧
      c*drag N z ≤ d ∧ |v+d*F z| ≤ c/4*load a c N J A B z)
    (ht : t ∈ Icc a 1) : |F t| ≤ envelope a c N J A B t := by
  apply abs_compare hf (G := envelope a c N J A B)
    (fun _ hz => (S.envelope_deriv J A B hz).continuousAt.continuousWithinAt) _ _ ht
  · refine hi.trans ?_
    simp only [envelope,tail,sub_self,mul_zero,exp_zero,mul_one]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (mul_nonneg ha (S.kp (left_mem_Icc.mpr S.right.le)).le)) hb
  intro z hz i hi hx
  have hs := Ioo_subset_Icc_self hz
  obtain ⟨v,d,hv,he,hu⟩ := hd z hz
  refine ⟨_,_,hv,S.envelope_deriv J A B hs,?_⟩
  have hw := le_abs_self (i*(v+d*F z))
  rw [abs_mul,hi,one_mul] at hw
  have h₀ := S.positive hj ha hb hs
  linarith only [hw.trans (hu.trans (S.lower_force hj ha hb hs)),
    mul_le_mul_of_nonneg_left hx.le (mul_nonneg S.pos.le (S.dr hs)),
    mul_le_mul_of_nonneg_right he (h₀.trans hx.le)]

theorem estimate (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ContinuousOn F (Icc a 1))
    (hi : |F a| ≤ J) (hd : ∀ z ∈ Ioo a 1, ∃ v d, HasDerivAt F v z ∧
      c*drag N z ≤ d ∧ |v+d*F z| ≤ A+B*drag N z)
    (ht : t ∈ Icc a 1) : |F t| ≤ (4/c)*envelope a c N J A B t := by
  have hc := S.pos
  have hp : 0 < 4/c := by positivity
  rw [show 4/c*envelope a c N J A B t =
    envelope a c N (4/c*J) (4/c*A) (4/c*B) t by unfold envelope; ring]
  refine S.bounded (by positivity) (by positivity) (by positivity) hf
    (hi.trans (le_mul_of_one_le_left hj ((le_div_iff₀ hc).mpr (by linarith [S.small])))) ?_ ht
  intro z hz
  obtain ⟨v,d,hv,he,hu⟩ := hd z hz
  refine ⟨v,d,hv,he,hu.trans ?_⟩
  rw [show c/4*load a c N (4/c*J) (4/c*A) (4/c*B) z =
    load a c N J A B z by unfold load; field_simp]
  unfold load
  have := S.dr (Ioo_subset_Icc_self hz)
  have ht' : 0 < tail a c N z := exp_pos _
  linarith only [show 0 ≤ J*(drag N z*tail a c N z) by positivity]

end Window
end Seam
end KineticCanards.Speed
