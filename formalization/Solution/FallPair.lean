module
public import Solution.FallExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Auxiliary estimates for the first-order speed equation on a falling piece. -/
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

structure Nearby (δ ι : ℝ) : Prop where
  nn : 0 ≤ δ
  fn : 0 ≤ ι
  fromScale : n ≤ L*m
  toScale : m ≤ L*n
  a : ∀ t ∈ seg, |P.A t-Q.A t| ≤ L*δ*n
  b : ∀ t ∈ seg, |P.B t-Q.B t| ≤ L*δ*n
  f : ∀ t ∈ seg, |P.F t-Q.F t| ≤ L*(η*δ+ι)*n*mass n t
  g : ∀ t ∈ seg, |P.G t-Q.G t| ≤ L*δ

theorem weight_le (h : n ≤ L*m) (hl : 1 ≤ L) (hm : 0 < m) (ht : 0 ≤ t) :
    weight n t ≤ L*weight m t := by
  have hh := mul_le_mul_of_nonneg_right h ht
  have hs : √(n*t) ≤ L*√(m*t) := by
    refine sqrt_le_iff.mpr ⟨mul_nonneg (by linarith) (sqrt_nonneg _),?_⟩
    rw [mul_pow,sq_sqrt (mul_nonneg hm.le ht)]
    linarith only [hh,mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith)
      (mul_nonneg hm.le ht)]
  unfold weight
  linarith only [hh,hs]

theorem prod_weight (h : P.Solution Y) (ht : t ∈ seg) : weight n t ≤ 8*L*speed Y t := by
  rw [mul_comm]
  exact (div_le_iff₀ (by have := P.lp; positivity)).mp (P.speed_bounds h ht).1

theorem common_weight (H : P.Nearby Q δ ι) (g : Q.Solution Z) (ht : t ∈ seg) :
    weight n t ≤ 8*L^2*speed Z t := by
  have hh := weight_le H.fromScale (by linarith [P.large]) Q.np ht.1
  linarith only [hh,mul_le_mul_of_nonneg_left (Q.prod_weight g ht) P.lp.le]

def slope (n t : ℝ) := n+n/(2*√(n*t))
def logSlope (n t : ℝ) := n/(2*weight n t)
def logs (n t : ℝ) := log (1+√(n*t))

theorem slope_ge (hn : 0 < n) (ht : 0 < t) : n ≤ slope n t :=
  le_add_of_nonneg_right (by positivity)

theorem logSlope_deriv (hn : 0 < n) (ht : 0 < t) :
    HasDerivAt (logs n) (logSlope n t) t := by
  have hp := sqrt_pos.mpr (mul_pos hn ht)
  convert! (((hasDerivAt_const_mul n).sqrt (mul_pos hn ht).ne').const_add 1).log
    (show 1+√(n*t) ≠ 0 by positivity) using 1
  rw [logSlope,weight,div_div]
  congr 1
  linarith only [sq_sqrt (mul_pos hn ht).le]

theorem slope_mul (hn : 0 < n) (ht : 0 < t) :
    n*mass n t ≤ 2*slope n t*weight n t := by
  have hp := sqrt_pos.mpr (mul_pos hn ht)
  unfold mass slope weight
  field_simp
  nlinarith [sq_sqrt (mul_pos hn ht).le,mul_pos (mul_pos hn ht) hp]

theorem scaled_lip (h : P.Solution Y) (ht : t ∈ piece) :
    n*mass n t/(2*speed Y t) ≤ 8*L*slope n t := by
  have hh := (P.np.trans_le (slope_ge P.np ht.1)).le
  rw [div_le_iff₀ (mul_pos two_pos (h.speed_pos ht))]
  linarith only [slope_mul P.np ht.1,
    mul_le_mul_of_nonneg_left (P.prod_weight h (Ioc_subset_Icc_self ht)) hh]

theorem ratio (_h : P.Solution Y) (g : Q.Solution Z) (H : P.Nearby Q δ ι)
    {M : ℝ} (hM : 0 ≤ M) (ht : t ∈ piece)
    (hΔ : |speed Y t-speed Z t| ≤ M*weight n t) :
    |speed Y t-speed Z t|/speed Z t ≤ M*(8*L^2) := by
  rw [div_le_iff₀ (g.speed_pos ht),mul_assoc]
  exact hΔ.trans (mul_le_mul_of_nonneg_left
    (P.common_weight Q H g (Ioc_subset_Icc_self ht)) hM)

theorem force_loss (h : P.Solution Y) (g : Q.Solution Z) (H : P.Nearby Q δ ι)
    {M : ℝ} (hM : 0 ≤ M) (ht : t ∈ piece)
    (hΔ : |speed Y t-speed Z t| ≤ M*weight n t) :
    |P.F t|/(2*speed Y t) * (|speed Y t-speed Z t|/speed Z t) ≤ M/2*slope n t := by
  have hl := P.lp
  have hp := P.np.trans_le (slope_ge P.np ht.1)
  have he := P.hp
  have hf : |P.F t|/(2*speed Y t) ≤ η*(8*L*slope n t) := by
    refine (div_le_div_of_nonneg_right (P.force t (Ioc_subset_Icc_self ht))
      (mul_pos two_pos (h.speed_pos ht)).le).trans ?_
    rw [mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (P.scaled_lip h ht) he
  refine (mul_le_mul hf (P.ratio Q h g H hM ht hΔ)
    (div_nonneg (abs_nonneg _) (g.speed_pos ht).le) (by positivity)).trans ?_
  have hx := P.small.2
  rw [weak,le_div_iff₀ (by positivity)] at hx
  have hv : 64*η*L^3 ≤ 1/2 := by
    linarith only [hx,mul_le_mul_of_nonneg_left P.large
      (show 0 ≤ η*L^3 by positivity),mul_nonneg he (pow_nonneg hl.le 3)]
  linarith only [mul_le_mul_of_nonneg_right hv (mul_nonneg hM hp.le)]

end Fall
end KineticCanards.Speed
