module
public import Solution.WindowChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A scale-free formulation of the two return estimates. In applications
T and τ include the positive feedback coefficient and m is the fitted
drift divided by D. The chart is allowed to shrink after R is fixed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.History

structure Input (K b a ε D R c C : ℝ) (f : ℝ → ℝ) (p : Law) where
  d : ℝ
  dpos : 0 < d
  m : Seq → ℝ
  T : Seq → ℝ
  τ : ℝ → ℝ
  Q : ℝ → ℝ
  law : Seq → Law
  slope : ℝ
  slope_range : bounds c C slope (R^2)
  trend : HasStrictDerivAt τ (-slope) 0
  memory : Q 0 ∈ Ioc 0 (1-c*R)
  smooth : ∃ v, HasStrictDerivAt Q v 0
  lip : Osc d (fun y => Q (y 1)) C
  bounded : ∃ M, ∀ y, Box d y → |m y - m 0| ≤ M
  origin : |defect T (fun y => Q (y 1)) (fun y => τ (y 1)) 0| ≤
    (1-Q 0)*(C*√ε)
  variance : Osc d (defect T (fun y => Q (y 1)) (fun y => τ (y 1))) (C*√ε)
  matching : Osc d (discrepancy m T) (C*√ε)
  start : law 0 = p
  cont : AtZero d law
  larger : ∀ y, Box d y → 0 < y 0 → x (law 0) < x (law y)
  reach : ∀ y, Box d y → m y = m 0 → Reaches K b a ε D (law (drop 1 y)) (law y)
  fit : ∀ w, |w| ≤ d → f (radius R w) = D*m (constant w)

variable {K b a ε D R c C : ℝ} {f : ℝ → ℝ} {p : Law}

def room (c C ε R : ℝ) := 4*((3+2*C)*(C*√ε)) ≤ c^2*R^3

theorem origin_bound {T : Seq → ℝ} {q τ : ℝ → ℝ} {E : ℝ}
    (hq : q 0 < 1) (he : |defect T (fun y => q (y 1)) (fun y => τ (y 1)) 0| ≤
      (1-q 0)*E) : |T 0 - τ 0| ≤ E := by
  have hx : defect T (fun y => q (y 1)) (fun y => τ (y 1)) 0 = (1-q 0)*(T 0-τ 0) := by
    simp only [defect,drop_origin,Pi.zero_apply]
    ring
  rw [hx,abs_mul,abs_of_pos (sub_pos.mpr hq)] at he
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hq)).mp he

theorem local_chart (P : Input K b a ε D R c C f p) (hR : 0 < R)
    (hD : 0 < D) (hc : 0 < c) (hC : 0 < C) (hs : room c C ε R) :
    Nonempty (Chart K b a ε D R (c/2) (2*C) f p) := by
  obtain ⟨v,hv⟩ := P.smooth
  have hq := P.memory.2.trans_lt (sub_lt_self _ (mul_pos hc hR))
  have hg := sub_pos.mpr hq
  have hsp := (mul_pos hc (sq_pos_of_pos hR)).trans_le P.slope_range.1
  obtain ⟨e,he,ho⟩ := local_profile hv P.trend hq hsp
  obtain ⟨η,hη,hl⟩ := Metric.eventually_nhds_iff.mp
    (hv.hasDerivAt.continuousAt (Metric.ball_mem_nhds (P.Q 0) (half_pos hg)))
  let d := min (min P.d 1) (min e (η/2))
  have hd : d ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min (lt_min P.dpos zero_lt_one) (lt_min he (half_pos hη)),
      (min_le_left _ _).trans (min_le_right _ _)⟩
  have hd' : d ≤ P.d := (min_le_left _ _).trans (min_le_left _ _)
  have hsub {y} (hy : Box d y) : Box P.d y := fun i => (hy i).trans hd'
  have hq' (w : ℝ) (hw : |w| ≤ d) : |P.Q w - P.Q 0| < (1-P.Q 0)/2 := by
    rw [← Real.dist_eq]
    apply hl
    rw [Real.dist_eq,sub_zero]
    exact (hw.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hη)
  have hm : ∃ t ∈ Ico (0:ℝ) 1, ∀ y, Box d y → |P.Q (y 1)| ≤ t := by
    have h := P.memory.1
    refine ⟨P.Q 0 + (1-P.Q 0)/2,⟨by linarith,by linarith⟩,fun y hy => ?_⟩
    have hh := abs_lt.mp (hq' _ (hy 1))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let A := (1-P.Q 0)*P.slope
  have hsmall : 4*((3+2*C)*(C*√ε)) ≤ A := by
    refine le_trans hs ?_
    rw [show c^2*R^3 = (c*R)*(c*R^2) by ring]
    exact mul_le_mul (by linarith [P.memory.2]) P.slope_range.1 (by positivity) hg.le
  obtain ⟨M,hM⟩ := P.bounded
  have hi := invertible hd (mul_pos hg hsp) (m := P.m)
    ⟨M,fun y hy => hM y (hsub hy)⟩ hm hC.le (P.lip.restrict hd')
    (origin_bound hq P.origin) (P.variance.restrict hd') (P.matching.restrict hd') hsmall
    (ho.restrict ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨⟨d,A,P.m,_,P.law,hi,P.start,?_,?_,?_,D,hD,?_⟩⟩
  · intro r hr
    obtain ⟨δ,hδ,hh⟩ := P.cont r hr
    exact ⟨δ,hδ,fun y hy => hh y (hsub hy)⟩
  · exact fun y hy heq => P.larger y (hsub hy) (heq.symm ▸ hd.1)
  · exact fun y hy => P.reach y (hsub hy)
  intro w hw
  have hz : f R = D*P.m 0 := by simpa [radius] using! P.fit 0 (by simp [P.dpos.le])
  refine ⟨by rw [hz,P.fit w (hw.trans hd'),mul_sub],?_⟩
  have hh := abs_lt.mp (hq' w hw)
  change bounds _ _ (D*((1-P.Q 0)*P.slope)) ((1-P.Q w)*D*R^2)
  have h₀ := mul_pos hD hg
  have h₁ := mul_le_mul_of_nonneg_left P.slope_range.1 h₀.le
  have h₂ := mul_le_mul_of_nonneg_left P.slope_range.2 h₀.le
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show 1-P.Q w ≤ 2*(1-P.Q 0) by linarith)
      (show 0 ≤ c*D*R^2 by positivity)]
  · linarith [mul_le_mul_of_nonneg_left (show 1-P.Q 0 ≤ 2*(1-P.Q w) by linarith)
      (show 0 ≤ C*D*R^2 by positivity)]

end KineticCanards.History
