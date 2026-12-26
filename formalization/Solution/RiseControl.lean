module
public import Solution.RiseEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The recovery gap is of order ε on an exponentially growing scale.
The negative part of the voltage gap obeys the same bound. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace KineticCanards.Rise

variable {K b ε h g R C t ζ : ℝ} {S d j : ℝ → ℝ}

theorem wave_barrier (ht : 0 ≤ t) (hc : Continuous d) (h₀ : d 0 ≤ C*R)
    (hh : ∀ s ∈ Ico 0 t, ∃ A, HasDerivWithinAt d A (Ici s) s ∧
      (d s = C*wave g R s → A < C*(g*wave g R s))) : d t ≤ C*wave g R t := by
  choose! A hA hA' using hh
  exact image_le_of_deriv_right_lt_deriv_boundary hc.continuousOn hA
    (by simpa using h₀) (fun s => (wave_deriv g R s).const_mul C) hA' (right_mem_Icc.mpr ht)

structure Control (K b ε h g R ζ : ℝ) : Prop where
  stiffness : 128 ≤ K
  recovery : 0 ≤ b
  slow : 0 < ε
  growth : 0 < g
  shift : 0 < h
  seed : h ≤ R
  small : ε*(1+K^2/g) ≤ 1
  tolerance : 0 < ζ
  scale : 2*ε < ζ*g

theorem Control.pos (H : Control K b ε h g R ζ) : 0 < R := H.shift.trans_le H.seed

structure Under (S : ℝ → ℝ) (g R t : ℝ) : Prop where
  time : 0 ≤ t
  abs : ∀ r ∈ Icc 0 t, |S r| ≤ wave g R r

theorem Under.sub (H : Under S g R t) {r : ℝ} (hr : r ∈ Icc 0 t) : Under S g R r :=
  ⟨hr.1,fun s hs => H.abs s ⟨hs.1,hs.2.trans hr.2⟩⟩

namespace Gap
variable (H : Gap K b ε h S d j) (B : Control K b ε h g R ζ)
include H B

theorem basic_y (A : Under S g R t) : |j t| ≤ wave g R t := by
  have hg := B.growth
  apply H.energy_y B.stiffness B.recovery B.slow B.pos _ _ B.small A.time A.abs
  · rw [mul_add,mul_assoc 2 g (_/_),mul_div_cancel₀ _ hg.ne']
    nlinarith [sq_nonneg K]
  · exact (pow_le_pow_left₀ B.shift.le B.seed 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))

theorem basic_x (A : Under S g R t) : |d t| ≤ 2*wave g R t := by
  have hk := B.stiffness
  have hx (σ : ℝ) (hσ : |σ| = 1) : σ*d t ≤ 2*wave g R t := by
    apply wave_barrier (d := fun s => σ*d s) A.time (continuous_const.mul H.cont)
    · rw [H.init]
      have hi := le_abs_self (σ*h)
      rw [abs_mul,hσ,abs_of_pos B.shift] at hi
      linarith [B.seed,B.pos]
    intro s hs
    obtain ⟨L,hL,hd⟩ := H.eq s hs.1
    refine ⟨_,hd.const_mul σ,?_⟩
    intro he
    have h₁ := le_abs_self (σ*S s)
    have h₂ := neg_le_abs (σ*j s)
    rw [abs_mul,hσ,one_mul] at h₁ h₂
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans (A.abs s (Ico_subset_Icc_self hs)))
      (by linarith : 0 ≤ K)
    have hw := wave_pos B.pos g s
    have h₄ := h₂.trans (H.basic_y B (A.sub (Ico_subset_Icc_self hs)))
    linarith [mul_le_mul_of_nonneg_right hL hw.le, mul_le_mul_of_nonneg_right hk hw.le,
      mul_pos B.growth hw,congrArg (fun x => L*x) he]
  exact abs_le.mpr ⟨by linarith [hx (-1) (by norm_num)],by linarith [hx 1 (by norm_num)]⟩

theorem sharp_y (A : Under S g R t) : |j t| ≤ ζ*wave g R t := by
  have hx (σ : ℝ) (hσ : |σ| = 1) : σ*j t ≤ ζ*wave g R t := by
    apply wave_barrier (d := fun s => σ*j s) A.time (continuous_const.mul H.contY)
    · rw [H.initY,mul_zero]
      exact (mul_pos B.tolerance B.pos).le
    intro s hs
    refine ⟨_,(H.eqY s hs.1).const_mul σ,?_⟩
    intro he
    have hi := le_abs_self (σ*d s)
    rw [abs_mul,hσ,one_mul] at hi
    have hw := wave_pos B.pos g s
    have hj := mul_le_mul_of_nonneg_left (hi.trans (H.basic_x B (A.sub (Ico_subset_Icc_self hs))))
      B.slow.le
    have hn : 0 ≤ σ*j s := he.symm ▸ (mul_pos B.tolerance hw).le
    linarith [mul_lt_mul_of_pos_right B.scale hw, mul_nonneg (mul_nonneg B.slow.le B.recovery) hn]
  exact abs_le.mpr ⟨by linarith [hx (-1) (by norm_num)],by linarith [hx 1 (by norm_num)]⟩

theorem sharp_x (A : Under S g R t) (hn : ∀ r ∈ Icc 0 t, 0 ≤ S r) :
    -d t ≤ ζ*wave g R t := by
  apply wave_barrier (d := fun s => -d s) A.time H.cont.neg
  · rw [H.init]
    exact (neg_nonpos.mpr B.shift.le).trans (mul_pos B.tolerance B.pos).le
  intro s hs
  obtain ⟨L,hL,hd⟩ := H.eq s hs.1
  refine ⟨_,hd.neg,?_⟩
  intro he
  have hw := wave_pos B.pos g s
  have hy := (le_abs_self _).trans (H.sharp_y B (A.sub (Ico_subset_Icc_self hs)))
  have hk := B.stiffness
  linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ L) (mul_pos B.tolerance hw).le,
    mul_pos B.tolerance (mul_pos B.growth hw),congrArg (fun x => L*x) he,
    mul_nonneg (show 0 ≤ K by linarith) (hn s (Ico_subset_Icc_self hs))]

end Gap
end KineticCanards.Rise
