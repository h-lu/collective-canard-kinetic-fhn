module
public import Solution.VarianceProblem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Returning value, memory and their factorizations in physical amplitude. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}
namespace Problem
variable (P : Problem K b R)


def coord (p : ℝ × ℝ) := (p.1,P.F p)
def τ (p : ℝ × ℝ) := P.center p.1 + P.data.T (P.coord p)/factor K b
def q (p : ℝ × ℝ) := P.data.W (p.1,-P.F p)/P.data.W (P.coord p)
def loss (p : ℝ × ℝ) := P.v p*evenSum P.data.W (P.coord p)/P.data.W (P.coord p)
def gain (p : ℝ × ℝ) := -(P.v p*P.data.slope (P.coord p)*right P.F p)/factor K b

theorem coord_smooth : ContDiff ℝ ∞ P.coord := contDiff_fst.prodMk P.smooth

theorem τ_smooth : ContDiff ℝ ∞ P.τ := (P.center_smooth.comp contDiff_fst).add
  ((P.data.ts.comp P.coord_smooth).div_const _)

theorem q_smooth : ContDiff ℝ ∞ P.q :=
  (P.data.ws.comp (contDiff_fst.prodMk P.smooth.neg)).div (P.data.ws.comp P.coord_smooth)
    fun _ => (exp_pos _).ne'

theorem loss_smooth : ContDiff ℝ ∞ P.loss :=
  (P.vs.mul ((evenSum_smooth P.data.ws).comp P.coord_smooth)).div
    (P.data.ws.comp P.coord_smooth) fun _ => (exp_pos _).ne'

theorem gain_smooth : ContDiff ℝ ∞ P.gain :=
  ((P.vs.mul (P.data.ss.comp P.coord_smooth)).mul (right_smooth P.smooth)).neg.div_const _

theorem loss_pos (σ z : ℝ) : 0 < P.loss (σ,z) :=
  div_pos (mul_pos (P.v_pos _ _) (P.data.den_pos _ _)) (exp_pos _)

theorem q_pos (σ z : ℝ) : 0 < P.q (σ,z) := div_pos (exp_pos _) (exp_pos _)

theorem q_formula (σ z : ℝ) : 1-P.q (σ,z) = z*P.loss (σ,z) := by
  have h₀ : 0 < P.data.W (σ,P.F (σ,z)) := exp_pos _
  unfold q loss coord
  dsimp only
  rw [← mul_div_assoc,← mul_assoc,P.v_eq,evenSum_eq P.data.ws]
  field_simp

theorem τ_deriv (σ z : ℝ) : HasDerivAt (along P.τ σ) (-(z*P.gain (σ,z))) z := by
  have he := (P.data.t_deriv σ (P.F (σ,z))).comp z (right_deriv P.smooth σ z)
  convert! (he.div_const (factor K b)).const_add (P.center σ) using 1
  simp only [gain,coord]
  rw [← P.v_eq σ z]
  ring

theorem gain_pos (hRm : Rm < R) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (0:ℝ) Rm, 0 < P.gain (σ,z) := by
  have hg : Continuous (fun σ => P.F (σ,Rm)) :=
    P.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hu : ∀ᶠ σ in 𝓝 (0:ℝ), P.F (σ,Rm) < P.F (0,R) :=
    (hg.tendsto 0).eventually (gt_mem_nhds (P.mono 0 hRm))
  filter_upwards [P.trend,hu] with σ ht hr
  intro z hz
  have h₀ : P.F (σ,z) ∈ Icc (0:ℝ) (P.F (0,R)) :=
    ⟨(P.zero σ).symm.trans_le ((P.mono σ).monotone hz.1),
      ((P.mono σ).monotone hz.2).trans hr.le⟩
  exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (P.v_pos _ _) (ht _ h₀)) (P.deriv_pos _ _))) P.fp

theorem at_zero (σ : ℝ) : P.τ (σ,0) = P.θ (σ,0) ∧ P.q (σ,0) = 1 := by
  have he : P.inv (σ,0) = 0 := by simpa only [P.zero σ] using P.inv_apply σ 0
  constructor
  · rw [τ,coord,P.zero,P.data.at_zero]
    change P.center σ + (factor K b * (P.θ (σ,P.inv (σ,0))-P.center σ))/factor K b = _
    simp [center,he]
  · linarith [P.q_formula σ 0]

end Problem
end KineticCanards.Variance
