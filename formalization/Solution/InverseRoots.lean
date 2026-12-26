module
public import Solution.FoldChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The inverse maps the symmetric endpoints to the two required roots. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}
namespace Chart
variable (C : Chart K R)


theorem pos (σ : ℝ) (hz : 0 < z) : 0 < C.F (σ,z) :=
  (C.zero σ).symm.trans_lt (C.mono σ hz)

theorem neg (σ : ℝ) (hz : z < 0) : C.F (σ,z) < 0 :=
  (C.mono σ hz).trans_eq (C.zero σ)

theorem left_covers (hK : 128 ≤ K) (hr : 1 < R ∧ R < 2) :
    C.F (0,-1) < -C.F (0,R) := by
  have hg : -1 ≤ R := by linarith [hr.1]
  have h₁ := C.cubic hK (left_mem_Icc.mpr hg)
  have h₂ := C.cubic hK (right_mem_Icc.mpr hg)
  have hx := C.neg 0 (show (-1:ℝ) < 0 by norm_num)
  have hh : 0 < (R+1)*(2-R)^2 :=
    mul_pos (by linarith [hr.1]) (sq_pos_of_pos (by linarith [hr.2]))
  nlinarith [C.pos 0 (show 0 < R by linarith [hr.1])]

theorem pair (hK : 128 ≤ K) (hr : 1 < R ∧ R < 2) (hs : s ∈ Ioc 0 (C.F (0,R))) :
    Pair (C.inv (0,s)) (-C.inv (0,-s)) s ∧ C.inv (0,s) ∈ Icc (-1:ℝ) R ∧
      C.inv (0,-s) ∈ Icc (-1:ℝ) R := by
  have h₁ : 0 < C.inv (0,s) := by
    apply (C.mono 0).lt_iff_lt.mp
    rw [along,along,C.apply_inv,C.zero]
    exact hs.1
  have h₂ : C.inv (0,s) ≤ R := by
    apply (C.mono 0).le_iff_le.mp
    rw [along,along,C.apply_inv]
    exact hs.2
  have h₃ : C.inv (0,-s) < 0 := by
    apply (C.mono 0).lt_iff_lt.mp
    rw [along,along,C.apply_inv,C.zero]
    exact neg_lt_zero.mpr hs.1
  have h₄ : -1 < C.inv (0,-s) := by
    apply (C.mono 0).lt_iff_lt.mp
    rw [along,along,C.apply_inv]
    exact (C.left_covers hK hr).trans_le (neg_le_neg hs.2)
  have hu : C.inv (0,s) ∈ Icc (-1:ℝ) R := ⟨by linarith,h₂⟩
  have hl : C.inv (0,-s) ∈ Icc (-1:ℝ) R := ⟨h₄.le,by linarith⟩
  have hp := C.cubic hK hu
  have hm := C.cubic hK hl
  rw [C.apply_inv] at hp hm
  exact ⟨⟨⟨h₁,h₂.trans_lt hr.2⟩,⟨by linarith,by linarith⟩,hs.1,hp,by linarith⟩,hu,hl⟩

def speed (b : ℝ) (p : ℝ × ℝ) := 1-b*p.2*C.v p^2
def safeSpeed (b : ℝ) (p : ℝ × ℝ) := clip (1/4) (C.speed b p)
def G (p : ℝ × ℝ) := 1/clip 1 (K-C.jv p)
def B (b : ℝ) (p : ℝ × ℝ) := C.safeSpeed b p/(2*C.v p*right C.F p)

theorem speed_smooth (b : ℝ) : ContDiff ℝ ∞ (C.speed b) :=
  contDiff_const.sub ((contDiff_const.mul contDiff_snd).mul (C.vs.pow 2))

theorem safe_smooth (b : ℝ) : ContDiff ℝ ∞ (C.safeSpeed b) :=
  (clip_smooth _).comp (C.speed_smooth b)

theorem g_smooth : ContDiff ℝ ∞ C.G :=
  contDiff_const.div ((clip_smooth _).comp (contDiff_const.sub C.js))
    (fun _ => (zero_lt_one.trans_le (clip_lower zero_lt_one _)).ne')

theorem safe_pos (b : ℝ) (p : ℝ × ℝ) : 0 < C.safeSpeed b p :=
  (by norm_num : (0:ℝ) < 1/4).trans_le (clip_lower (by norm_num) _)

theorem g_pos (p : ℝ × ℝ) : 0 < C.G p :=
  one_div_pos.mpr (zero_lt_one.trans_le (clip_lower zero_lt_one _))

theorem b_smooth (b : ℝ) : ContDiff ℝ ∞ (C.B b) :=
  (C.safe_smooth b).div ((contDiff_const.mul C.vs).mul (right_smooth C.smooth))
    (fun _ => (mul_pos (mul_pos two_pos (C.v_pos _ _)) (C.deriv_pos _ _)).ne')

theorem b_pos (b : ℝ) (p : ℝ × ℝ) : 0 < C.B b p :=
  div_pos (C.safe_pos _ _) (mul_pos (mul_pos two_pos (C.v_pos _ _)) (C.deriv_pos _ _))

end Chart
end KineticCanards.Variance
