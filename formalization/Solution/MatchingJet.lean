module
public import Solution.FoldJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Smooth affine coefficients of the fold solvability equation. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}
namespace Physical
variable (P : Physical K b R)

def base (p : ℝ × ℝ) := (p.1,P.xf p.1+p.2)
def lag (p : ℝ × ℝ) := Poisson.A₁ K (P.base p)
def m (p : ℝ × ℝ) := 1-p.1^2*P.lag p
def zeroLag (p : ℝ × ℝ) := P.lag p*P.B b p + Poisson.C₀ K (P.base p)
def lagSlope (p : ℝ × ℝ) := right P.G p/2
def C (p : ℝ × ℝ) (T : ℝ) := P.zeroLag p+P.lagSlope p*T
def Cz (p : ℝ × ℝ) (T : ℝ) := right P.zeroLag p+right P.lagSlope p*T
def solv (p : ℝ × ℝ) (T : ℝ) := b*P.C p T+P.B b p*P.Cz p T+P.drift p T*P.lagSlope p
def χ (σ : ℝ) := P.a (σ,0)^2/K^2*P.planar σ
def common (σ ε : ℝ) := P.planar σ+ε*P.planarNext (σ,0)-σ^2*P.solv (σ,0) 0

theorem base_smooth : ContDiff ℝ ∞ P.base :=
  contDiff_fst.prodMk ((P.smooth_xf.comp contDiff_fst).add contDiff_snd)

theorem lag_smooth : ContDiff ℝ ∞ P.lag := (Poisson.A₁_smooth P.strong).comp P.base_smooth

theorem slope_smooth : ContDiff ℝ ∞ P.lagSlope := (right_smooth P.g_smooth).div_const _

theorem zeroLag_smooth : ContDiff ℝ ∞ P.zeroLag :=
  (P.lag_smooth.mul (P.b_smooth b)).add ((Poisson.C₀_smooth P.strong).comp P.base_smooth)

theorem mass_smooth : ContDiff ℝ ∞ P.m :=
  contDiff_const.sub ((contDiff_fst.pow 2).mul P.lag_smooth)

theorem mass_lower (p : ℝ × ℝ) : 1 ≤ P.m p := Poisson.velocity_lower P.strong (P.base p)

theorem χ_smooth : ContDiff ℝ ∞ P.χ :=
  (((P.a_smooth.comp (contDiff_id.prodMk contDiff_const)).pow 2).div_const _).mul P.planar_smooth

theorem χ_zero : P.χ 0 = (b+1/2)/K^2 := by
  rw [χ,P.planar_zero,P.a_zero.1,Branch.center]
  ring

theorem χ_pos : 0 < P.χ 0 := by
  have hb := P.bp
  have hk : 0 < K := by linarith [P.strong]
  rw [P.χ_zero]
  positivity

theorem slope_deriv (σ z : ℝ) :
    right P.lagSlope (σ,z) = right (right P.G) (σ,z)/2 :=
  (right_deriv P.slope_smooth σ z).unique ((right_deriv (right_smooth P.g_smooth) σ z).div_const 2)

theorem slope_eq :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Ioo (-1:ℝ) R, P.lagSlope (σ,z) = Poisson.C₁ K (P.base (σ,z)) := by
  filter_upwards [P.scalar_coefficients] with σ hh
  intro z hz
  rw [Poisson.C₁_eq P.strong,lagSlope]
  congr 1
  have hd := (right_deriv (Poisson.var_smooth P.strong) σ (P.xf σ+z)).comp z
    ((hasDerivAt_id' z).const_add (P.xf σ))
  rw [mul_one] at hd
  apply (right_deriv P.g_smooth σ z).unique
  exact hd.congr_of_eventuallyEq (eventually_of_mem (Icc_mem_nhds hz.1 hz.2) fun t ht =>
    (hh t ht).1)

theorem chi_formula (σ : ℝ) : (b+2*P.G (σ,0))*P.lagSlope (σ,0) -
    P.B b (σ,0)*right P.lagSlope (σ,0) = P.χ σ := by
  rw [P.slope_deriv,lagSlope,P.g_zero,P.g_first,P.g_second,χ,planar,flow,P.B_jet,
    (P.at_fold σ).2]
  have ha := P.a_pos (σ,0)
  have hk : 0 < K := by linarith [P.strong]
  field_simp
  ring

theorem affine_solv (σ T : ℝ) :
    P.solv (σ,0) T = P.solv (σ,0) 0-P.χ σ*T := by
  rw [← P.chi_formula]
  unfold solv C Cz Problem.drift
  ring

theorem retained (σ ε T : ℝ) :
    P.planar σ + ε*P.planarNext (σ,0)-σ^2*P.solv (σ,0) T =
      P.common σ ε+σ^2*P.χ σ*T := by
  rw [P.affine_solv,common]
  ring

end Physical
end KineticCanards.Variance
