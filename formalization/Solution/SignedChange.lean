module
public import Solution.ReturnSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Smooth extension of an increasing change of variable and its inverse. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}


def clip (δ x : ℝ) := δ + (x-δ)*smoothTransition ((x-δ)/δ)

theorem clip_smooth (δ : ℝ) : ContDiff ℝ ∞ (clip δ) := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold clip
  fun_prop

theorem clip_lower {δ : ℝ} (hd : 0 < δ) (x : ℝ) : δ ≤ clip δ x := by
  rcases le_total δ x with h | h
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _))
  · have h' := smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) hd.le)
    simp [clip,h']

theorem clip_eq {δ x : ℝ} (hd : 0 < δ) (hx : 2*δ ≤ x) : clip δ x = x := by
  have h' := smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (show 1*δ ≤ x-δ by linarith))
  unfold clip
  rw [h']
  ring

structure Change where
  F : Surface
  smooth : ContDiff ℝ ∞ F
  zero : ∀ σ, F (σ,0) = 0
  lower : ∃ δ > 0, ∀ p, δ ≤ right F p

namespace Change
variable (C : Change)

def inv (p : ℝ × ℝ) := Function.invFun (along C.F p.1) p.2

theorem deriv_pos (σ z : ℝ) : 0 < right C.F (σ,z) := by
  obtain ⟨δ,hd,hh⟩ := C.lower
  exact hd.trans_le (hh _)

theorem mono (σ : ℝ) : StrictMono (along C.F σ) := by
  apply strictMono_of_deriv_pos
  intro z
  unfold along
  rw [(right_deriv C.smooth σ z).deriv]
  exact C.deriv_pos _ _

theorem onto (σ : ℝ) : Function.Surjective (along C.F σ) := by
  obtain ⟨δ,hd,hh⟩ := C.lower
  have hm : Monotone (fun t => C.F (σ,t)-δ*t) := by
    apply monotone_of_deriv_nonneg
    · exact fun t => ((right_deriv C.smooth σ t).sub (hasDerivAt_const_mul δ)).differentiableAt
    intro t
    exact (sub_nonneg.mpr (hh (σ,t))).trans_eq
      ((right_deriv C.smooth σ t).sub (hasDerivAt_const_mul δ)).deriv.symm
  intro y
  have hp : 0 ≤ |y|/δ := by positivity
  apply intermediate_value_univ (-(|y|/δ)) (|y|/δ) (along_smooth C.smooth σ).continuous
  have hl := hm (neg_nonpos.mpr hp)
  have hu := hm hp
  dsimp only at hl hu
  rw [C.zero,mul_neg,mul_div_cancel₀ _ hd.ne'] at hl
  rw [C.zero,mul_div_cancel₀ _ hd.ne'] at hu
  unfold along
  constructor <;> linarith [le_abs_self y,neg_abs_le y]

theorem apply_inv (σ s : ℝ) : C.F (σ,C.inv (σ,s)) = s :=
  Function.rightInverse_invFun (C.onto σ) s

theorem inv_apply (σ z : ℝ) : C.inv (σ,C.F (σ,z)) = z :=
  Function.leftInverse_invFun (C.mono σ).injective z

theorem inv_smooth : ContDiff ℝ ∞ C.inv := by
  let G := fun p : (ℝ × ℝ) × ℝ => C.F (p.1.1,p.2)-p.1.2
  have hg : ContDiff ℝ ∞ G :=
    (C.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨σ,s⟩
  refine ScalarImplicit.root_smooth (I := univ) (F := G) hg.contDiffAt
    ((right_deriv C.smooth σ _).sub_const s) (C.deriv_pos _ _).ne' univ_mem ?_
  exact Eventually.of_forall fun p z _ =>
    (sub_eq_zero.trans ((C.mono p.1).injective.eq_iff' (C.apply_inv p.1 p.2)))

theorem inv_mono (σ : ℝ) : StrictMono (along C.inv σ) := by
  intro s t h
  apply (C.mono σ).lt_iff_lt.mp
  simpa only [along,C.apply_inv]

end Change
end KineticCanards.Variance
