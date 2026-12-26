module
public import Solution.StaticReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Injecting the slow displacement and centered recovery into the common-noise comparison. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
namespace Static
variable {c : Signal ℝ} {μ : Track} {i : ℕ} {B C : ℝ}
variable {f g : ℝ → ℝ} {D : Frame}

variable {w : Slice} {m a d : ℝ} {γ : ProbabilityMeasure Duo} {ν : ProbabilityMeasure Plane}

def right (z : Duo) := U z.2
def correction (σ m x : ℝ) (z : Duo) := (m-x)*((-(m+x))*right z-σ*right z^2)
def slow (r : ℝ) : Duo →L[ℝ] ℝ := (r/8) • (axis 1).comp fstL
def contraction (K σ m : ℝ) (z : Duo) :=
  driftU K σ m 0 (U z.1) 0 - driftU K σ m 0 (U z.2) 0

theorem slow_eq (r : ℝ) (z : Duo) : slow r z = (r/8)*V z.1 := rfl
theorem right_bound : Moderate right := Moderate.identity.snd.comp probeU.basic

theorem correction_bound (σ m x : ℝ) : Moderate (correction σ m x) :=
  (Moderate.const _).mul (((Moderate.const _).mul right_bound).sub
    ((Moderate.const _).mul (right_bound.pow 2)))

theorem contraction_bound (K σ m : ℝ) : Moderate (contraction K σ m) := by
  have aux (f : Duo → ℝ) (hf : Moderate f) : Moderate (fun z => driftU K σ m 0 (f z) 0) := by
    simp only [driftU,damp,div_eq_mul_inv]
    exact (((((Moderate.const (K-1+m^2)).add ((Moderate.const _).mul hf)).add
      (((Moderate.const _).mul (hf.pow 2)).mul (Moderate.const _))).neg.mul hf).sub
      (Moderate.const _)).sub (Moderate.const _)
  exact (aux _ (Moderate.identity.fst.comp probeU.basic)).sub (aux _ right_bound)

def loss (B : ℝ) := (8*B^2)*ceiling 2+2*ceiling 4
theorem loss_pos (B : ℝ) : 0 < loss B := by
  have := ceiling_pos 2
  have := ceiling_pos 4
  unfold loss
  positivity

theorem correction_sq (hm : |m| ≤ B) (hx : |x| ≤ B) (hσ : |σ| ≤ 1)
    (h : Full γ) (hν : Costs 0 ν)
    (hs : MeasurePreserving Prod.snd γ.toMeasure ν.toMeasure) :
    mean γ (fun z => correction σ m x z ^ 2) ≤ (m-x)^2*loss B := by
  have ha : (m+x)^2 ≤ 4*B^2 := by
    have hh := (abs_add_le m x).trans (add_le_add hm hx)
    nlinarith [sq_abs (m+x),abs_nonneg (m+x)]
  have hb : σ^2 ≤ 1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  have he : ∀ z, correction σ m x z^2 ≤
      (m-x)^2*((8*B^2)*right z^2+2*right z^4) := by
    intro z
    rw [correction,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (right z)),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ right z^4 by positivity),
      sq_nonneg ((m+x)*right z-σ*right z^2)]
  have hg := (Moderate.const (8*B^2)).mul (right_bound.pow 2)
  have hi := (Moderate.const (2:ℝ)).mul (right_bound.pow 4)
  refine (h.mono ((correction_bound σ m x).pow 2)
    ((Moderate.const _).mul (hg.add hi)) he).trans ?_
  have hr (n : ℕ) : mean γ (fun z => right z^n) ≤ ceiling n := by
    have hv := mean_preserved hs (probeU.basic.pow n).cont
    exact hv.trans_le ((le_abs_self _).trans ((mean_abs ..).trans
      (by simp only [abs_pow]; exact hν.voltage n)))
  rw [mean_mul,h.add hg hi,mean_mul,mean_mul,loss]
  gcongr <;> exact hr _

theorem slow_sq (hγ : MeasurePreserving Prod.fst γ.toMeasure ν.toMeasure)
    (hr : mean ν (fun z => V z^2) ≤ C) (r : ℝ) :
    mean γ (fun z => slow r z^2) ≤ (r/8)^2*C := by
  simp only [slow_eq,mul_pow,mean_mul]
  exact mul_le_mul_of_nonneg_left ((mean_preserved hγ (probeV.basic.pow 2).cont).trans_le hr)
    (sq_nonneg _)

def driftGap (K σ r m x j : ℝ) (z : Duo) :=
  contraction K σ m z-8*slow r z+correction σ m x z-j

theorem gap_eq (K σ r m x a d : ℝ) (z : Duo) :
    driftU K σ m a (U z.1) (r*V z.1) - driftU K σ x d (U z.2) 0 =
      driftGap K σ r m x (a-d) z := by
  unfold driftGap contraction correction right driftU damp
  rw [slow_eq]; ring

def rate (γ : ProbabilityMeasure Duo) (K σ r m x j : ℝ) :=
  2*mean γ (fun z => source 0 (gapU z) (driftGap K σ r m x j z) 0)

theorem rate_le (hK : 128 ≤ K) (h : Full γ) (hz : mean γ gapU = 0)
    (hs : mean γ (fun z => slow r z^2) ≤ (r/8)^2*C)
    (hv : mean γ (fun z => correction σ m x z^2) ≤ (m-x)^2*loss B) (j : ℝ) :
    rate γ K σ r m x j ≤ -200*mean γ (fun z => gapU z^2) +
      r^2*(C/4)+2*(m-x)^2*loss B := by
  have ha := voltage_bound (L := gapU) (M := slow r) h Even.zero (contraction_bound K σ m)
    (correction_bound σ m x) hz (fun z => secant hK σ m 0 (U z.1) (U z.2) 0) j 0
  simp only [adjustment,ite_true,Nat.zero_add,mul_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero,sub_zero] at ha
  unfold rate driftGap
  linarith only [ha,hs,hv]

end Static
end KineticCanards.Response
