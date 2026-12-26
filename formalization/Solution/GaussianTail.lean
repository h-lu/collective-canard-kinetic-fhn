module
public import Solution.FrozenPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An outward density-ratio bound without division by the noise scale. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

variable {p : Base} {r t M C : ℝ}

theorem potential_tail (hK : 128 ≤ K) (p : Base) (hr : 0 ≤ u*r) :
    potential K (p,u+r) - potential K (p,u) ≤ Tilt.center K p ^ 2 - r^2 := by
  obtain ⟨σ,x⟩ := p
  let h := Tilt.center K (σ,x)
  have ha : 0 ≤ x^2+σ*x*u+σ^2*u^2/3 := by
    linarith [sq_nonneg (2*x+σ*u),sq_nonneg (σ*u)]
  have hb : 0 ≤ (x+σ*u)^2/2+σ*(x+σ*u)*r/3+σ^2*r^2/12 := by
    linarith [sq_nonneg (2*(x+σ*u)+σ*r),sq_nonneg (x+σ*u)]
  have hc := mul_nonneg hr ha
  have hd := mul_nonneg (sq_nonneg r) hb
  have he := mul_nonneg hr (show 0 ≤ K-1 by linarith)
  have hf := mul_nonneg (sq_nonneg r) (show 0 ≤ K-4 by linarith)
  simp only [potential,Tilt.logDensity_eq]
  linarith [sq_nonneg (Tilt.center K (σ,x)-r/2),sq_nonneg r]

theorem ratio (hK : 128 ≤ K) (hp : Tilt.center K p ^ 2 ≤ M) (ht : 0 ≤ u*(t-u)) :
    ρ K (p,t) ≤ ρ K (p,u)*exp (M-(t-u)^2) := by
  unfold ρ
  rw [← exp_add,exp_le_exp]
  have hh := potential_tail hK p ht
  rw [add_sub_cancel] at hh
  linarith

def envelope (n : ℕ) (M r : ℝ) := 2^n*(Tilt.majorant 0 M r+Tilt.majorant n M r)

theorem envelope_int (n : ℕ) (M : ℝ) : Integrable (envelope n M) :=
  ((Tilt.integrable_majorant _ _).add (Tilt.integrable_majorant _ _)).const_mul _

theorem envelope_le (n : ℕ) (M r : ℝ) :
    (1+|r|)^n * exp (M-r^2) ≤ envelope n M r := by
  have he (j : ℕ) : Tilt.majorant j M r = |r|^j * exp (M-r^2) := by
    rw [Tilt.majorant,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),abs_pow,mul_assoc,← exp_add]
    congr 2
    ring
  rw [envelope,he,he,pow_zero,one_mul,← one_add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (poly_split (abs_nonneg _) _) (exp_pos _).le

theorem envelope_nonneg (n : ℕ) (M r : ℝ) : 0 ≤ envelope n M r :=
  (show 0 ≤ (1+|r|)^n * exp (M-r^2) by positivity).trans (envelope_le n M r)

theorem tail_le (hK : 128 ≤ K) (hp : Tilt.center K p ^ 2 ≤ M) {n : ℕ} (hc : 0 < C)
    (hf : ∀ t, |F (p,t)| ≤ C*(1+|t|)^n) (ht : 0 ≤ u*(t-u)) :
    ‖weight K F p t‖ ≤ C*(1+|u|)^n*ρ K (p,u)*envelope n M (t-u) := by
  have hh : 1+|t| ≤ (1+|u|)*(1+|t-u|) := by
    linarith [abs_add_le u (t-u),show u+(t-u) = t by ring,
      mul_nonneg (abs_nonneg u) (abs_nonneg (t-u)),show |u+(t-u)| = |t| by ring_nf]
  rw [weight,Real.norm_eq_abs,abs_mul,abs_of_pos (ρ_pos _ _)]
  calc
    _ ≤ C*((1+|u|)*(1+|t-u|))^n*(ρ K (p,u)*exp (M-(t-u)^2)) := mul_le_mul
      ((hf t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh n) hc.le))
      (ratio hK hp ht) (ρ_pos _ _).le (by positivity)
    _ = C*(1+|u|)^n*ρ K (p,u)*((1+|t-u|)^n*exp (M-(t-u)^2)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_le n _ _) (by have := ρ_pos K (p,u); positivity)

end KineticCanards.Poisson
