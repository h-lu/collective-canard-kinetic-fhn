module
public import Solution.HistoryReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrarily small perturbations of a single maximum. A strict
derivative at the reference point supplies the two-point bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.History

variable {m Q T τ : Seq → ℝ} {d A r : ℝ} {x y : Seq}

theorem local_osc {F : ℝ → ℝ} (h : HasStrictDerivAt F 0 0) {B : ℝ} (hb : 0 < B) :
    ∃ d > 0, Osc d (fun x => F (x 1)) B := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp (h.hasStrictFDerivAt.isLittleO.def hb)
  refine ⟨δ/2,by positivity,?_⟩
  intro x y r hx hy hxy
  have he : dist (x 1,y 1) ((0:ℝ),0) < δ := by
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨by linarith [hx 1],by linarith [hy 1]⟩
  have hg := hδ' he
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_zero,sub_zero,Real.norm_eq_abs] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (hxy 1) hb.le)

theorem local_profile {q f : ℝ → ℝ} {q' a : ℝ}
    (hq : HasStrictDerivAt q q' 0) (hf : HasStrictDerivAt f (-a) 0)
    (hp : q 0 < 1) (ha : 0 < a) :
    ∃ d > 0, Osc d (fun x => profile (fun x => q (x 1)) (fun x => f (x 1)) x +
      (1-q 0)*a*x 1) ((1-q 0)*a/4) := by
  have hh := ((hq.const_sub 1).mul (hf.sub (hasStrictDerivAt_const 0 (f 0)))).add
    ((hasStrictDerivAt_id 0).const_mul ((1-q 0)*a))
  have hg : HasStrictDerivAt (fun t => (1-q t)*(f t-f 0) + (1-q 0)*a*t) 0 0 := by
    convert hh using 1
    · rfl
    simp only [Pi.sub_apply,sub_self,mul_zero]
    ring
  exact local_osc hg (div_pos (mul_pos (sub_pos.mpr hp) ha) (by norm_num))

theorem constant_secant (h : Invertible m Q d A) {u : ℝ} (hu : |u| ≤ d) :
    let x : Seq := fun _ => u
    |(1-Q x)*(m 0 - m x) - A*u| ≤ A*(|u|/2) := by
  intro x
  have hx : Box d x := fun _ => hu
  have hy : Box |u| x := fun _ => le_rfl
  have he := h.error hx (Box.zero h.scale.le) hy.near_zero
  rw [← abs_neg]
  convert he using 2
  simp only [residual,drop_origin,sub_self,mul_zero,Pi.zero_apply,sub_zero,
    show drop 1 x = x from rfl,show x 1 = u from rfl]
  ring

theorem secant_pos (h : Invertible m Q d A) {u : ℝ} (hu : u ∈ Ioc 0 d) :
    let x : Seq := fun _ => u
    A*u/2 ≤ (1-Q x)*(m 0 - m x) ∧ (1-Q x)*(m 0 - m x) ≤ 2*A*u := by
  have he := constant_secant h (le_trans (abs_of_pos hu.1).le hu.2)
  rw [abs_of_pos hu.1] at he
  have hh := abs_le.mp he
  intro x
  have hp := mul_pos h.gain hu.1
  exact ⟨by linarith,by linarith⟩

end KineticCanards.History
