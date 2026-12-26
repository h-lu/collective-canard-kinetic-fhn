module
public import Solution.VarianceInvariant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Uniform control of the two scalar functions in relative-peak coordinates. -/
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

open History

def fit (σ z χ w : ℝ) := χ * P.τ (σ,History.radius z w)
def memory (σ z w : ℝ) := P.q (σ,History.radius z w)

theorem fit_deriv (σ z χ : ℝ) :
    HasStrictDerivAt (P.fit σ z χ) (-(χ*P.gain (σ,z)*z^2)) 0 := by
  have hs : ContDiff ℝ ∞ (P.fit σ z χ) :=
    contDiff_const.mul (P.τ_smooth.comp (contDiff_const.prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_id))))
  apply hs.contDiffAt.hasStrictDerivAt _ (by simp)
  have hr : HasDerivAt (History.radius z) z 0 := (hasDerivAt_const_mul z).const_add z
  convert! (((P.τ_deriv σ _).comp 0 hr).const_mul χ) using 1
  simp only [History.radius,mul_zero,add_zero]
  ring

theorem memory_smooth (σ z : ℝ) : ∃ v, HasStrictDerivAt (P.memory σ z) v 0 := by
  have hs : ContDiff ℝ ∞ (P.memory σ z) :=
    P.q_smooth.comp (contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id)))
  exact ⟨_,hs.hasStrictDerivAt (by simp)⟩

theorem memory_lip (d : ℝ) :
    ∃ L > 0, ∀ σ ∈ Icc (0:ℝ) d, ∀ z ∈ Ioc (0:ℝ) R, Osc 1 (fun y => P.memory σ z (y 1)) L := by
  let S := Icc (0:ℝ) d ×ˢ Icc (0:ℝ) 4
  obtain ⟨L,hl⟩ := (P.q_smooth.contDiffOn (s := S)).exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨2*L+1,by positivity,?_⟩
  intro σ hσ z hz x y r hx hy hn
  have hp := hz.1
  have hu := hz.2.trans P.radius.2.le
  have hh (v : Seq) (hv : Box 1 v) : (σ,History.radius z (v 1)) ∈ S := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hv 1)
    exact ⟨hσ,by unfold History.radius; constructor <;> nlinarith⟩
  have he := hl.dist_le_mul _ (hh x hx) _ (hh y hy)
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg (_:ℝ))] at he
  have hd : |History.radius z (x 1)-History.radius z (y 1)| ≤ 2*r := by
    rw [History.radius,History.radius,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul hu (hn 1) (abs_nonneg _) (by norm_num)
  have hr := (abs_nonneg _).trans (hn 1)
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hd L.coe_nonneg])

structure Estimates (σ z χ c C : ℝ) : Prop where
  slope : bounds c C (χ*P.gain (σ,z)*z^2) (z^2)
  memory : P.memory σ z 0 ∈ Ioc 0 (1-c*z)
  lip : Osc 1 (fun y => P.memory σ z (y 1)) C

theorem estimates (hRm : Rm < R) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ₀ : 0 < χ 0) :
    ∃ d > 0, ∃ c > 0, ∃ C > 0, ∀ σ ∈ Icc 0 d, ∀ z ∈ Ioc 0 Rm, P.Estimates σ z (χ σ) c C := by
  have hp := (hχ.tendsto 0).eventually (lt_mem_nhds hχ₀)
  obtain ⟨d,hd,he⟩ := closed_neighborhood (((P.gain_pos hRm).and hp).filter_mono
    nhdsWithin_le_nhds)
  let S := Icc (0:ℝ) d ×ˢ Icc (0:ℝ) Rm
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (fun p : ℝ × ℝ => χ p.1 * P.gain p) :=
    (hχ.comp continuous_fst).mul P.gain_smooth.continuous
  obtain ⟨a,ha,ha'⟩ := hs.exists_forall_le' hc.continuousOn
    (a := 0) fun p h => mul_pos (he _ h.1).2 ((he _ h.1).1 _ h.2)
  obtain ⟨b',hb',hb''⟩ := hs.exists_forall_le' P.loss_smooth.continuous.continuousOn
    (a := 0) fun p _ => P.loss_pos p.1 p.2
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨L,hL,hl⟩ := P.memory_lip d
  refine ⟨d,hd,min a b',lt_min ha hb',max M L,hL.trans_le (le_max_right _ _),?_⟩
  intro σ hσ z hz
  have h : (σ,z) ∈ S := ⟨hσ,Ioc_subset_Icc_self hz⟩
  have hmw : χ σ*P.gain (σ,z) ≤ M := (le_abs_self _).trans (hM _ h)
  refine ⟨⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (ha' _ h)) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (hmw.trans (le_max_left _ _)) (sq_nonneg _)⟩,?_,?_⟩
  · simp only [memory,History.radius,mul_zero,add_zero]
    have hg : min a b' ≤ P.loss (σ,z) := (min_le_right _ _).trans (hb'' _ h)
    exact ⟨P.q_pos _ _,by linarith [P.q_formula σ z,mul_le_mul_of_nonneg_left hg hz.1.le]⟩
  · intro x y r hx hy hn
    exact (hl σ hσ z ⟨hz.1,hz.2.trans hRm.le⟩ hx hy hn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ((abs_nonneg _).trans (hn 1)))

end Problem
end KineticCanards.Variance
