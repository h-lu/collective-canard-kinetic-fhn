module
public import Solution.FallHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The equal-height error has a small Lipschitz constant in the geometric data. -/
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

def baseCost (L δ : ℝ) := (L+8*L^3)*δ
def fullCost (L δ ι : ℝ) := 16*cost L*L^2*(δ+ι)
def logCost (L δ ι : ℝ) := baseCost L δ + 64*L*fullCost L δ ι
def extCost (L η δ ι : ℝ) := 8*L^3*(η*δ+ι)+8*L*η*fullCost L δ ι

theorem corr_change (g : Q.Solution Z) (H : P.Nearby Q δ ι) (ht : t ∈ piece) :
    |(P.G t-Q.G t)/2+(P.constPart t-Q.constPart t)/(2*speed Z t)| ≤
      density n (baseCost L δ) (8*L^3*(η*δ+ι)) t := by
  have hs := Ioc_subset_Icc_self ht
  have he := mul_pos two_pos (g.speed_pos ht)
  have hl := P.lp
  have hh := P.hp
  have hd := H.nn
  have hi := H.fn
  have hh' := P.np
  have hw := weight_pos hh' ht.1
  have hp : 0 < logSlope n t := by unfold logSlope; positivity
  have ha := div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (H.a t hs) (H.f t hs))) he.le
  rw [add_div,mul_div_assoc,mul_assoc (L*(η*δ+ι)) n,mul_div_assoc (L*(η*δ+ι))] at ha
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_div,abs_of_pos he,
    constPart,constPart,add_sub_add_comm]
  unfold density baseCost
  linarith only [ha,H.g t hs,mul_le_mul_of_nonneg_left (P.log_common Q g H ht)
    (show 0 ≤ L*δ by positivity),
    mul_le_mul_of_nonneg_left (P.common_lip Q H g ht) (show 0 ≤ L*(η*δ+ι) by positivity),
    mul_nonneg hl.le hd,mul_nonneg (pow_nonneg hl.le 3) hd,mul_nonneg (mul_nonneg hl.le hd) hp.le]

theorem corr_vary (h : P.Solution Y) (g : Q.Solution Z) (H : P.Nearby Q δ ι)
    (ht : t ∈ piece) :
    |P.correction Y t-Q.correction Z t| ≤
      density n (logCost L δ ι) (extCost L η δ ι) t := by
  have hp := h.speed_pos ht
  have hq := g.speed_pos ht
  have hr := P.relative Q h g H ht
  have he := (abs_nonneg _).trans (P.const_bound h ht)
  have hx := mul_le_mul (P.const_bound h ht) hr (div_nonneg (abs_nonneg _) hq.le) he
  rw [show |speed Y t-speed Z t|/speed Z t = |(speed Y t-speed Z t)/speed Z t| by
    rw [abs_div,abs_of_pos hq],← abs_mul] at hx
  rw [show P.correction Y t-Q.correction Z t =
    (P.G t-Q.G t)/2+(P.constPart t-Q.constPart t)/(2*speed Z t)-
      P.constPart t/(2*speed Y t)*((speed Y t-speed Z t)/speed Z t) by
        unfold correction; field_simp; ring]
  have hi : 0 ≤ fullCost L δ ι := (div_nonneg (abs_nonneg _) hq.le).trans hr
  refine (abs_sub _ _).trans ((add_le_add (P.corr_change Q g H ht) hx).trans ?_)
  unfold density logCost extCost
  change density n (baseCost L δ) (8*L^3*(η*δ+ι)) t +
    (64*L*logSlope n t+8*L*η*slope n t)*fullCost L δ ι ≤ _
  unfold density
  linarith only [mul_nonneg P.lp.le hi]

theorem height_vary (h : P.Solution Y) (g : Q.Solution Z) (H : P.Nearby Q δ ι)
    {U V : ℝ → ℝ} (hU : P.Height U) (hV : Q.Height V) (ht : t ∈ seg) :
    |(speed Y t-U t)-(speed Z t-V t)| ≤ err n (logCost L δ ι) (extCost L η δ ι) t :=
  prim_bound P.np ((h.speed_cont.sub hU.cont).sub (g.speed_cont.sub hV.cont))
    (by simp [h.speed_zero,hU.zero,g.speed_zero,hV.zero])
    (fun z hz => ⟨_,(P.corr_deriv h hU (Ioo_subset_Ioc_self hz)).sub
      (Q.corr_deriv g hV (Ioo_subset_Ioc_self hz)),
      P.corr_vary Q h g H (Ioo_subset_Ioc_self hz)⟩) ht

end Fall
end KineticCanards.Speed
