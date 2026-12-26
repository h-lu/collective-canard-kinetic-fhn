module
public import Solution.FallPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Splitting the velocity difference into a dissipative part and controlled data errors. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L n m η δ ι : ℝ}

namespace Fall
variable (P : Fall L n η) {Y Z : ℝ → ℝ}

variable (Q : Fall L m η)

def change (Y : ℝ → ℝ) (t : ℝ) := P.linPart t/2 + P.constPart t/(2*speed Y t)
def cost (L : ℝ) := L+16*L^3

theorem velocity_deriv (h : P.Solution Y) (ht : t ∈ piece) :
    HasDerivAt (speed Y) (P.change Y t) t := by
  have hp := h.speed_pos ht
  convert! h.speed_deriv ht using 1
  unfold change
  field_simp
  ring

theorem change_diff (h : P.Solution Y) (g : Q.Solution Z) (ht : t ∈ piece) :
    P.change Y t-Q.change Z t =
      ((P.linPart t-Q.linPart t)/2 + (P.constPart t-Q.constPart t)/(2*speed Z t)) -
      (P.F t/(2*speed Y t)*((speed Y t-speed Z t)/speed Z t)) -
      P.A t/(2*speed Y t*speed Z t)*(speed Y t-speed Z t) := by
  have hx := h.speed_pos ht
  have hy := g.speed_pos ht
  unfold change constPart
  field_simp
  ring

theorem lin_vary (H : P.Nearby Q δ ι) (ht : t ∈ seg) :
    |P.linPart t-Q.linPart t| ≤ 2*L*δ*n := by
  rw [linPart,linPart,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (H.b t ht) (H.g t ht)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ n by linarith [P.long])
    (mul_nonneg P.lp.le H.nn)]

theorem const_vary (H : P.Nearby Q δ ι) (ht : t ∈ seg) :
    |P.constPart t-Q.constPart t| ≤ 2*L*(δ+ι)*n*mass n t := by
  rw [constPart,constPart,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (H.a t ht) (H.f t ht)).trans ?_)
  have hn := P.np
  have hL := P.lp
  have hd := H.nn
  have hm := mass_ge hn ht.1
  have hh : η*δ+ι ≤ δ+ι := by nlinarith [P.hu]
  linarith only [mul_le_mul_of_nonneg_left hh
    (mul_nonneg (mul_pos hL hn).le (mass_pos hn ht.1).le),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ L*δ*n by positivity),
    mul_nonneg H.fn (mul_nonneg (mul_pos hL hn).le (mass_pos hn ht.1).le)]

theorem common_lip (H : P.Nearby Q δ ι) (g : Q.Solution Z) (ht : t ∈ piece) :
    n*mass n t/(2*speed Z t) ≤ 8*L^2*slope n t := by
  have hh := (P.np.trans_le (slope_ge P.np ht.1)).le
  rw [div_le_iff₀ (mul_pos two_pos (g.speed_pos ht))]
  linarith only [slope_mul P.np ht.1,
    mul_le_mul_of_nonneg_left (P.common_weight Q H g (Ioc_subset_Icc_self ht)) hh]

theorem data_vary (H : P.Nearby Q δ ι) (g : Q.Solution Z) (ht : t ∈ piece) :
    |(P.linPart t-Q.linPart t)/2 + (P.constPart t-Q.constPart t)/(2*speed Z t)| ≤
      cost L*(δ+ι)*slope n t := by
  have hs := Ioc_subset_Icc_self ht
  have hd := H.nn
  have hi := H.fn
  have hl := P.lp
  have hp := g.speed_pos ht
  have he := slope_ge P.np ht.1
  have hr := P.np.trans_le he
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos),abs_div,abs_of_pos (mul_pos two_pos hp)]
  have hh := (div_le_div_of_nonneg_right (P.const_vary Q H hs) (mul_pos two_pos hp).le)
  rw [mul_assoc (2*L*(δ+ι)) n,mul_div_assoc] at hh
  replace hh := hh.trans (mul_le_mul_of_nonneg_left (P.common_lip Q H g ht) (by positivity))
  unfold cost
  linarith only [hh,P.lin_vary Q H hs,mul_le_mul_of_nonneg_left he (mul_nonneg hl.le hd),
    mul_nonneg (mul_nonneg hl.le hi) hr.le]

theorem move_vary (h : P.Solution Y) (g : Q.Solution Z) (H : P.Nearby Q δ ι)
    {M i : ℝ} (hM : 0 ≤ M) (ht : t ∈ piece)
    (hΔ : |speed Y t-speed Z t| ≤ M*weight n t)
    (hi : |i| = 1) (hu : 0 ≤ i*(speed Y t-speed Z t)) :
    i*(P.change Y t-Q.change Z t) ≤ (cost L*(δ+ι)+M/2)*slope n t := by
  have hp := h.speed_pos ht
  have hq := g.speed_pos ht
  have ha := div_nonneg (P.a t (Ioc_subset_Icc_self ht)).1
    (show 0 ≤ 2*speed Y t*speed Z t by positivity)
  have hv := le_abs_self (i*((P.linPart t-Q.linPart t)/2 +
    (P.constPart t-Q.constPart t)/(2*speed Z t)))
  rw [abs_mul,hi,one_mul] at hv
  have hw := neg_le_abs (i*(P.F t/(2*speed Y t)*((speed Y t-speed Z t)/speed Z t)))
  rw [abs_mul,hi,one_mul,abs_mul,abs_div,abs_of_pos (mul_pos two_pos hp),
    abs_div,abs_of_pos hq] at hw
  rw [P.change_diff Q h g ht]
  linarith only [mul_nonneg ha hu,hv.trans (P.data_vary Q H g ht),
    hw.trans (P.force_loss Q h g H hM ht hΔ)]

end Fall
end KineticCanards.Speed
