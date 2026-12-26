module
public import Solution.StaticCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A moving quadratic barrier for comparison with an arbitrary frozen voltage. -/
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

variable {W M Z T G : Signal ℝ} {L A : ℝ}

def major (r x A L : ℝ) (W M : Signal ℝ) (i : ℕ) (t : ℝ) :=
  A*(r^2+(M i t-x)^2+(1+L^2)*W i t^2)

theorem barrier_algebra {r z m W v g G L A : ℝ}
    (ha : 0 ≤ A) (hw : 0 ≤ W) (hg : |g| ≤ 60*W) (hv : |v| ≤ L*W)
    (hh : G ≤ -200*z+A*(r^2+m^2)) :
    G-A*(2*m*v+(1+L^2)*2*W*g) ≤ -200*(z-A*(r^2+m^2+(1+L^2)*W^2)) := by
  have h₁ : -m^2-L^2*W^2 ≤ 2*m*v := by
    nlinarith only [sq_nonneg (m+v),sq_abs v,
      pow_le_pow_left₀ (abs_nonneg _) hv 2]
  have h₂ : -120*W^2 ≤ 2*W*g := by
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hw]
  have h₃ : r^2+m^2-(2*m*v+(1+L^2)*2*W*g) ≤ 200*(r^2+m^2+(1+L^2)*W^2) := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+L^2 by positivity),
      sq_nonneg r,sq_nonneg m,sq_nonneg W,show 0 ≤ L^2*W^2 by positivity]
  linarith only [hh,mul_le_mul_of_nonneg_left h₃ ha]

theorem barrier (hl : Long c) (hw : Weight c W) (ha : 0 ≤ A) (hm : glued M)
    (hv : ∀ i, Runs (c i) (M i) (T i)) (ht : ∀ i, ∀ t ∈ seg, |T i t| ≤ L*W i t)
    (hb : BoundedAbove Z) (hz : glued Z) (he : ∀ i, Runs (c i) (Z i) (G i))
    (hr : ∀ i, ∀ t ∈ seg, G i t ≤ -200*Z i t+A*(r^2+(M i t-x)^2)) :
    ∀ i, ∀ s ∈ seg, Z i s ≤ major r x A L W M i s := by
  let F := fun i t => Z i t-major r x A L W M i t
  have hc : Piecewise F := by
    intro i
    unfold F major
    exact (he i).cont.sub (continuousOn_const.mul (continuousOn_const.add
      (((hv i).cont.sub continuousOn_const).pow 2) |>.add
        (continuousOn_const.mul ((hw.cont i).pow 2))))
  have hf : glued F := fun i => by simp only [F,major,hz i,hm i,hw.glue i]
  have hf' : BoundedAbove F := by
    obtain ⟨b,hb⟩ := hb
    exact ⟨b,fun i t h => (sub_le_self _ (by unfold major; positivity)).trans (hb _ _ h)⟩
  intro i s hs
  apply sub_nonpos.mp
  refine past_barrier hl hc hf hf' (show (0:ℝ)<200 by norm_num) ?_ i hs
  intro j t hj _
  have hi := Ioo_subset_Icc_self hj
  obtain ⟨g,hg,hg'⟩ := hw.rate j t hj
  have hp := Tests.Long.pos hl j hi
  have hq : |g/c j t| ≤ 60*W j t := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hg']
  let a := 2*(M j t-x)*T j t+(1+L^2)*2*W j t*(g/c j t)
  refine ⟨G j t-A*a,?_,?_⟩
  · have h₁ := ((((hv j).deriv t hj).sub_const x).pow 2).const_add (r^2)
    have h₂ := (hg.pow 2).const_mul (1+L^2)
    refine (((he j).deriv t hj).sub ((h₁.add h₂).const_mul A)).congr_deriv ?_
    simp only [a,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
  rw [sub_zero]
  exact barrier_algebra ha (hw.pos j hi).le hq (ht _ _ hi) (hr _ _ hi)

end Static
end KineticCanards.Response
