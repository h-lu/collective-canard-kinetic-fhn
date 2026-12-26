module
public import Solution.RiseAcceleration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The equation on a falling piece in its own voltage scale. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L n m η δ ι : ℝ}

def mass (n t : ℝ) := 1+n*t
def weight (n t : ℝ) := n*t+√(n*t)
def square (n t : ℝ) := n*t*mass n t

theorem mass_ge (hn : 0 < n) (ht : 0 ≤ t) : 1 ≤ mass n t :=
  le_add_of_nonneg_right (mul_nonneg hn.le ht)

theorem mass_pos (hn : 0 < n) (ht : 0 ≤ t) : 0 < mass n t :=
  zero_lt_one.trans_le (mass_ge hn ht)

theorem weight_pos (hn : 0 < n) (ht : 0 < t) : 0 < weight n t :=
  add_pos (mul_pos hn ht) (sqrt_pos.mpr (mul_pos hn ht))

theorem square_pos (hn : 0 < n) (ht : 0 < t) : 0 < square n t :=
  mul_pos (mul_pos hn ht) (mass_pos hn ht.le)

theorem weight_bounds (hn : 0 < n) (ht : 0 ≤ t) :
    square n t ≤ weight n t^2 ∧ weight n t^2 ≤ 2*square n t := by
  have hs := mul_nonneg hn.le ht
  unfold weight square mass
  constructor
  · nlinarith [sq_sqrt hs,mul_nonneg hs (sqrt_nonneg (n*t))]
  · nlinarith [sq_sqrt hs,sq_nonneg (n*t-√(n*t))]

theorem square_deriv (n t : ℝ) : HasDerivAt (square n) (n*(1+2*(n*t))) t := by
  convert! (hasDerivAt_const_mul n).mul ((hasDerivAt_const_mul n).const_add 1) using 1
  ring

theorem weight_deriv (hn : 0 < n) (ht : 0 < t) :
    HasDerivAt (weight n) (n+n/(2*√(n*t))) t :=
  (hasDerivAt_const_mul n).add ((hasDerivAt_const_mul n).sqrt (mul_pos hn ht).ne')

def weak (L : ℝ) := 1/(1024*L^4)

structure Fall (L n η : ℝ) where
  A : ℝ → ℝ
  B : ℝ → ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ
  large : 2 ≤ L
  long : 4 ≤ n
  small : η ∈ Icc 0 (weak L)
  ca : ContinuousOn A seg
  cb : ContinuousOn B seg
  cf : ContinuousOn F seg
  cg : ContinuousOn G seg
  a : ∀ t ∈ seg, A t ∈ Icc 0 (8*n)
  b : ∀ t ∈ seg, B t ∈ Icc 0 (8*n)
  fast : ∀ t ∈ Icc (0:ℝ) (1/2), 4*(1/L)*n ≤ A t ∧ 4*(1/L)*n ≤ B t
  force : ∀ t ∈ seg, |F t| ≤ η*n*mass n t
  slow : ∀ t ∈ seg, |G t| ≤ η*n
  regular : ∀ t ∈ seg, |G t| ≤ L

namespace Fall
variable (P : Fall L n η) {Y Z : ℝ → ℝ}

def constPart (t : ℝ) := P.A t+P.F t
def linPart (t : ℝ) := P.B t+P.G t
def rhs (t v : ℝ) := P.constPart t+P.linPart t*v
def Solution (Y : ℝ → ℝ) := Turn P.constPart P.linPart Y
def Trial (Y : ℝ → ℝ) := Start P.constPart P.linPart (1/(8*L)) Y

def first (L n t : ℝ) := (1/L)^2*square n t
def later (L n t : ℝ) := (1/L)^2*square n 1/4*(3/2-t)
def wall (n t : ℝ) := 100*square n t

include P

theorem lp : 0 < L := by linarith [P.large]
theorem np : 0 < n := by linarith [P.long]
theorem ip : 0 < 1/L := one_div_pos.mpr P.lp
theorem iu : 1/L ≤ 1 := (div_le_one P.lp).mpr (by linarith [P.large])
theorem hp : 0 ≤ η := P.small.1

theorem budget : η ≤ (1/L)^2/1024 := by
  have := P.lp
  apply P.small.2.trans
  unfold weak
  field_simp
  nlinarith [P.large]

theorem hu : η ≤ 1/1024 := P.budget.trans (by
  linarith [pow_le_one₀ P.ip.le P.iu (n := 2)])

theorem fast_start : 0 < P.constPart 0 := by
  have hf := (P.fast 0 (by norm_num)).1
  have hg := (abs_le.mp (P.force 0 (by simp))).1
  have hs : η ≤ 1/L := by nlinarith [P.budget,P.ip,P.iu]
  unfold mass at hg
  unfold constPart
  linarith only [hf,hg,mul_le_mul_of_nonneg_right hs P.np.le,mul_pos P.ip P.np]

theorem square_bounds (ht : t ∈ seg) :
    n*t ≤ square n t ∧ square n t ≤ square n 1 := by
  have hn := P.np
  have hh := mul_nonneg hn.le ht.1
  unfold square
  refine ⟨le_mul_of_one_le_right hh (mass_ge hn ht.1),
    mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hn.le) ?_ (mass_pos hn ht.1).le (by positivity)⟩
  unfold mass
  exact add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hn.le) _

theorem wall_bound (ht : t ∈ seg) : √(wall n t) ≤ 10*mass n t := by
  have h := mass_pos P.np ht.1
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  unfold wall square
  linarith only [mul_le_mul_of_nonneg_right (show n*t ≤ mass n t by unfold mass; linarith) h.le]

end Fall
end KineticCanards.Speed
