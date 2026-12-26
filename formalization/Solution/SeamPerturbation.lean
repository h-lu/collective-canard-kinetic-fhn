module
public import Solution.SeamResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Stable dependence of the matching residuals on the two clocks. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

namespace Seam
variable {L J H M A B δ : ℝ} {D E F G Y Z : ℝ → ℝ}

def Controlled (a c N J A B : ℝ) (D F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc a 1) ∧ |F a| ≤ J ∧ ∀ t ∈ Ioo a 1, ∃ v,
    HasDerivAt F v t ∧ c*drag N t ≤ D t ∧ |v+D t*F t| ≤ A+B*drag N t

def Related (a c N J A B : ℝ) (D F E G : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc a 1) ∧ ContinuousOn G (Icc a 1) ∧ |F a-G a| ≤ J ∧
    ∀ t ∈ Ioo a 1, ∃ v w, HasDerivAt F v t ∧ HasDerivAt G w t ∧
      c*drag N t ≤ D t ∧ |(v+D t*F t)-(w+E t*G t)| ≤ A+B*drag N t

namespace Window
variable (S : Window a c N)
include S

theorem control (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : Controlled a c N J A B D F) (ht : t ∈ Icc a 1) :
    |F t| ≤ 4/c*envelope a c N J A B t := by
  apply S.estimate hj ha hb h.1 h.2.1 _ ht
  intro z hz
  obtain ⟨v,hv,he,hu⟩ := h.2.2 z hz
  exact ⟨v,D z,hv,he,hu⟩

theorem cap (hj : 0 ≤ J) (ha : 0 ≤ A) (hab : a < b) (ht : t ∈ Icc b 1) (B : ℝ) :
    envelope a c N J A B t ≤ J*(decay a b c/N^4)+A*(1/√N)+B := by
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left (tail_bound S.pos S.np hab ht) hj)
    (mul_le_mul_of_nonneg_left (S.ku (Icc_subset_Icc_left hab.le ht)) ha)) _

theorem variation_aux (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (h : Related a c N J A B D F E G)
    (he : ∀ t ∈ Ioo a 1,
      |(D t-E t)*G t| ≤ M*drag N t*envelope a c N J A B t)
    (ht : t ∈ Icc a 1) :
    |F t-G t| ≤ ((1+M)*(4/c))*envelope a c N J A B t := by
  let k := (1+M)*(4/c)
  have hc := S.pos
  have hk : 1 ≤ k := by
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    rw [le_div_iff₀ hc]
    linarith [S.small]
  have hp := zero_lt_one.trans_le hk
  rw [show (1+M)*(4/c)*envelope a c N J A B t =
    envelope a c N (k*J) (k*A) (k*B) t by unfold k envelope; ring]
  refine S.bounded (by positivity) (by positivity) (by positivity) (h.1.sub h.2.1)
    (h.2.2.1.trans (le_mul_of_one_le_left hj hk)) ?_ ht
  intro z hz
  obtain ⟨v,w,hv,hw,hd,hu⟩ := h.2.2.2 z hz
  refine ⟨_,_,hv.sub hw,hd,?_⟩
  rw [Pi.sub_apply,show (v-w)+D z*(F z-G z) =
    ((v+D z*F z)-(w+E z*G z))-(D z-E z)*G z by ring]
  refine (abs_sub _ _).trans ((add_le_add hu (he z hz)).trans ?_)
  have hs := Ioo_subset_Icc_self hz
  rw [show c/4*load a c N (k*J) (k*A) (k*B) z =
    (1+M)*load a c N J A B z by unfold k load; field_simp]
  have h₀ : 0 ≤ J*(drag N z*tail a c N z) := mul_nonneg hj
    (mul_nonneg (S.dr hs) (exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_left (S.dom ha J B hs) hm
  unfold load at hh ⊢
  linarith only [h₀,hh]

theorem variation (hj : 0 ≤ J) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (h : Related a c N J A B D F E G)
    {J' A' B' : ℝ} (hj' : 0 ≤ J') (ha' : 0 ≤ A') (hb' : 0 ≤ B')
    (hg : Controlled a c N J' A' B' E G) (hd : ∀ t ∈ Ioo a 1, |D t-E t| ≤ M*drag N t)
    (ht : t ∈ Icc a 1) :
    |F t-G t| ≤ ((1+4/c)*(4/c))*envelope a c N (J+M*J') (A+M*A') (B+M*B') t := by
  have hc := S.pos
  refine S.variation_aux (D := D) (E := E) (by positivity) (by positivity) (by positivity) (by positivity)
    ⟨h.1,h.2.1,h.2.2.1.trans (le_add_of_nonneg_right (by positivity)),?_⟩ ?_ ht
  · intro z hz
    obtain ⟨v,w,hv,hw,he,hu⟩ := h.2.2.2 z hz
    have := S.dr (Ioo_subset_Icc_self hz)
    exact ⟨_,_,hv,hw,he,hu.trans (by linarith only [mul_nonneg hm ha', mul_nonneg (mul_nonneg hm hb') this])⟩
  intro z hz
  have hs := Ioo_subset_Icc_self hz
  have hh := S.dr hs
  rw [abs_mul]
  refine (mul_le_mul (hd z hz) (S.control hj' ha' hb' hg hs)
    (abs_nonneg _) (by positivity)).trans ?_
  have hv : envelope a c N (J+M*J') (A+M*A') (B+M*B') z =
      envelope a c N J A B z+M*envelope a c N J' A' B' z := by unfold envelope; ring
  rw [hv]
  linarith only [mul_nonneg (show 0 ≤ 4/c*drag N z by positivity)
    (S.positive hj ha hb hs)]

end Window
end Seam
end KineticCanards.Speed
