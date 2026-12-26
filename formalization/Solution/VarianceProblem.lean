module
public import Solution.ChartSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The variance boundary problem for a smooth integrated covariance with the Ornstein–Uhlenbeck trace. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}

structure Problem (K b R : ℝ) extends Chart K R where
  strong : 128 ≤ K
  coupling : 49/100 < b ∧ b < 1/2
  radius : 1 < R ∧ R < 2
  cov : Surface
  cs : ContDiff ℝ ∞ cov
  trace : ∀ z ∈ Icc (-1:ℝ) R, cov (0,z) = g K (j z)^2

namespace Problem
variable (P : Problem K b R)

include P
theorem bp : 0 < b := by linarith [P.coupling.1]
theorem fp : 0 < factor K b := by
  have h := P.bp
  have hk : 0 < K := by linarith [P.strong]
  unfold factor
  positivity

def θ (p : ℝ × ℝ) := P.cov p / (b+P.G p)
def center (σ : ℝ) := P.θ (σ,0)
def back (p : ℝ × ℝ) := (p.1,P.inv p)
def source (p : ℝ × ℝ) := factor K b * (P.θ (P.back p) - P.center p.1)

theorem θ_smooth : ContDiff ℝ ∞ P.θ := P.cs.div (contDiff_const.add P.g_smooth)
  fun p => (add_pos P.bp (P.g_pos p)).ne'

theorem center_smooth : ContDiff ℝ ∞ P.center :=
  P.θ_smooth.comp (contDiff_id.prodMk contDiff_const)

theorem back_smooth : ContDiff ℝ ∞ P.back := contDiff_fst.prodMk P.inv_smooth

def data : Data where
  h := P.H b ∘ P.back
  Q := P.source
  smooth := (P.h_smooth b).comp P.back_smooth
  target := contDiff_const.mul ((P.θ_smooth.comp P.back_smooth).sub
    (P.center_smooth.comp contDiff_fst))
  pos _ := P.h_pos P.bp _

theorem θ_zero (hz : z ∈ Icc (-1:ℝ) R) : P.θ (0,z) = theta K b (j z) := by
  rw [θ,P.trace z hz,(P.stiffness P.strong P.radius.1).self_of_nhds z hz,
    P.j_eq P.strong P.radius.1 hz,theta]

theorem source_zero (hz : P.inv (0,s) ∈ Icc (-1:ℝ) R) :
    along P.data.Q 0 s = target K b (j (P.inv (0,s))) := by
  change factor K b * (P.θ (0,P.inv (0,s))-P.θ (0,0)) = _
  have hm : (0:ℝ) ∈ Icc (-1:ℝ) R := ⟨by norm_num,by linarith [P.radius.1]⟩
  rw [P.θ_zero hz,P.θ_zero hm,show j 0 = 0 by norm_num [j]]
  rfl

theorem cubic_data (hs : s ∈ Ioc 0 (P.F (0,R))) :
    Cubic K b (along P.data.h 0) (along P.data.Q 0) s := by
  obtain ⟨hh,hu,hl⟩ := P.pair P.strong P.radius hs
  have he {t : ℝ} (ht : P.inv (0,t) ∈ Icc (-1:ℝ) R) (hn : P.inv (0,t) ≠ 0) :
      along P.data.h 0 t = rate K b (P.inv (0,t)) t := by
    change P.H b (0,P.inv (0,t)) = _
    rw [P.h_zero P.strong P.radius.1 P.coupling ht hn,P.apply_inv]
  refine ⟨_,_,hh,he hu hh.right.1.ne',?_,P.source_zero hu,?_⟩
  · rw [neg_neg,he hl (by linarith [hh.left.1])]
  · rw [neg_neg,P.source_zero hl]

theorem trend :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ s ∈ Icc 0 (P.F (0,R)), P.data.slope (σ,s) < 0 :=
  P.data.strict_near P.strong P.coupling (P.pos 0 (by linarith [P.radius.1]))
    fun _ hs => P.cubic_data hs

end Problem
end KineticCanards.Variance
