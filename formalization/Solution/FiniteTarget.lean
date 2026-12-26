module
public import Solution.CubicBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact rational form of the normalized zero-noise target and its
linear remainder. The small parameters are 1/(bK) and j/K. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

def g (K q : ℝ) := 1/(K-q)
def theta (K b q : ℝ) := g K q ^ 2 / (b + g K q)
def factor (K b : ℝ) := b*K^3/2
def target (K b q : ℝ) := factor K b*(theta K b q - theta K b 0)

def linear (d : ℝ) := (2+d)/(2*(1+d)^2)

def remainder (d x : ℝ) :=
  (3+3*d+d^2-(2+d)*x)/(2*(1+d)^2*(1-x)*(1+d-x))

theorem coupling_range (hK : 128 ≤ K) (hb : 1/2-1/K < b ∧ b < 1/2) :
    49/100 < b ∧ b < 1/2 := by
  have hk : 0 < K := by linarith
  have h : 1/K ≤ (1:ℝ)/128 := one_div_le_one_div_of_le (by norm_num) hK
  exact ⟨by linarith [hb.1],hb.2⟩

theorem small_ratio (hK : 128 ≤ K) (hb : 49/100 < b) :
    1/(b*K) ∈ Icc (0:ℝ) (1/60) := by
  have hk : 0 < K := by linarith
  have hp : 0 < b := by linarith
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

theorem linear_bound {d : ℝ} (hd : d ∈ Icc (0:ℝ) (1/60)) :
    linear d ∈ Icc (9/10:ℝ) 1 := by
  obtain ⟨h0,h1⟩ := hd
  unfold linear
  constructor <;> field_simp <;> nlinarith

theorem remainder_bound {d x : ℝ} (hd : d ∈ Icc (0:ℝ) (1/60))
    (hx : x ∈ Icc (-3/128:ℝ) (1/128)) : remainder d x ∈ Icc (0:ℝ) (8/5) := by
  obtain ⟨h0,h1⟩ := hd
  obtain ⟨x0,x1⟩ := hx
  have hl : 0 < 1-x := by linarith
  have hu : 0 < 1+d-x := by linarith
  have hlow : 2*(1:ℝ)^2*(127/128)*(127/128) ≤ 2*(1+d)^2*(1-x)*(1+d-x) := by
    gcongr <;> linarith
  have ha := mul_le_mul_of_nonneg_left x1 (show 0 ≤ 2+d by positivity)
  have hb := mul_le_mul_of_nonneg_left x0 (show 0 ≤ 2+d by positivity)
  unfold remainder
  exact ⟨div_nonneg (by nlinarith) (by positivity),(div_le_iff₀ (by positivity)).mpr
    (by nlinarith)⟩

theorem target_split {q : ℝ} (hK : 128 ≤ K) (hb : 49/100 < b) (hq : q ∈ Icc (-3:ℝ) 1) :
    target K b q = linear (1/(b*K))*q + q^2/K*remainder (1/(b*K)) (q/K) := by
  have hk : 0 < K := by linarith
  have hp : 0 < b := by linarith
  have h : 0 < K-q := by linarith [hq.2]
  have h1 : 0 < 1-q/K := sub_pos.mpr ((div_lt_one hk).mpr (by linarith [hq.2]))
  have h2 : 0 < 1+1/(b*K)-q/K := by linarith [(small_ratio hK hb).1]
  have h3 : 0 < 1+K*b-b*q := by nlinarith
  unfold target factor theta g linear remainder
  rw [sub_zero]
  field_simp
  ring_nf
  field_simp
  ring

theorem target_bound {q : ℝ} (hK : 128 ≤ K) (hb : 49/100 < b) (hq : q ∈ Icc (-3:ℝ) 1) :
    target K b q - linear (1/(b*K))*q ∈ Icc 0 (q^2/80) := by
  have hk : 0 < K := by linarith
  have ht : q/K ∈ Icc (-3/128:ℝ) (1/128) := by
    rw [mem_Icc,le_div_iff₀ hk,div_le_iff₀ hk]
    constructor <;> linarith [hq.1,hq.2]
  obtain ⟨h0,h1⟩ := remainder_bound (small_ratio hK hb) ht
  rw [target_split hK hb hq,add_sub_cancel_left]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ q^2/K)).trans ?_⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg q)]

end KineticCanards.Variance
