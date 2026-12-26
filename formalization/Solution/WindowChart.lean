module
public import Solution.LocalOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A local chart of fitted excursions. The same inverse estimate proves
instability and gives the sign and order of the periodic divided differences. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.History

def constant (w : ℝ) : Seq := fun _ => w

def radius (R w : ℝ) := R + R*w

structure Chart (K b a ε D R c C : ℝ) (f : ℝ → ℝ) (p : Law) where
  d : ℝ
  A : ℝ
  m : Seq → ℝ
  Q : Seq → ℝ
  law : Seq → Law
  inverse : Invertible m Q d A
  start : law 0 = p
  cont : AtZero d law
  larger : ∀ y, Box d y → y 0 = d → x (law 0) < x (law y)
  reach : ∀ y, Box d y → m y = m 0 → Reaches K b a ε D (law (drop 1 y)) (law y)
  fit : ∃ H > 0, ∀ w, |w| ≤ d →
    f R - f (radius R w) = H*(m 0 - m (constant w)) ∧
    bounds c C (H*A) ((1-Q (constant w))*D*R^2)

variable {K b a ε D R c C : ℝ} {f : ℝ → ℝ} {p : Law}

theorem local_signed {X B v u : ℝ} (hv : 0 < v) (hu : |u| ≤ 1)
    (hx : |v*X-B*u| ≤ B*(|u|/2))
    (hc : 0 < c) (hC : 0 < C) (hl : bounds c C B (v*D*R^2))
    (hd : 0 < D) :
    (0 ≤ u → bounds (c/6) (2*C) X (D*((radius R u)^2-R^2))) ∧
    (u ≤ 0 → bounds (c/6) (2*C) (-X) (D*(R^2-(radius R u)^2))) := by
  have hh := abs_le.mp hu
  unfold radius
  constructor
  · intro h
    rw [abs_of_nonneg h] at hx
    have hi := abs_le.mp hx
    have h₀ : 0 ≤ c*v*D*R^2*u := by positivity
    have h₁ : 0 ≤ C*v*D*R^2*u := by positivity
    constructor
    · apply (mul_le_mul_iff_right₀ hv).mp
      linarith [mul_le_mul_of_nonneg_right hl.1 h,mul_le_mul_of_nonneg_left hh.2 h₀]
    · apply (mul_le_mul_iff_right₀ hv).mp
      linarith [mul_le_mul_of_nonneg_right hl.2 h,mul_le_mul_of_nonneg_left hh.1 h₁]
  · intro h
    rw [abs_of_nonpos h] at hx
    have hi := abs_le.mp hx
    have hu0 := neg_nonneg.mpr h
    have h₀ : 0 ≤ c*v*D*R^2*(-u) := by positivity
    have h₁ : 0 ≤ C*v*D*R^2*(-u) := by positivity
    constructor
    · apply (mul_le_mul_iff_right₀ hv).mp
      linarith [mul_le_mul_of_nonpos_right hl.1 h,mul_le_mul_of_nonneg_left hh.2 h₀]
    · apply (mul_le_mul_iff_right₀ hv).mp
      linarith [mul_le_mul_of_nonpos_right hl.2 h,mul_le_mul_of_nonneg_left hh.1 h₁]

namespace Chart

variable (P : Chart K b a ε D R c C f p)
include P

theorem local_order (hR : 0 < R) (hd : 0 < D) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ S in 𝓝 R, (R ≤ S → Descends f (c/6) (2*C) D R S) ∧
      (S ≤ R → Descends f (c/6) (2*C) D S R) := by
  obtain ⟨H,hH,he⟩ := P.fit
  obtain ⟨e,he',hm⟩ := P.inverse.memory
  have hr : 0 < min P.d 1 * R := mul_pos (lt_min P.inverse.scale zero_lt_one) hR
  filter_upwards [Metric.ball_mem_nhds R hr] with S hS
  rw [Metric.mem_ball,Real.dist_eq] at hS
  let u := (S-R)/R
  have hu : |u| ≤ min P.d 1 := by
    rw [show u = _ from rfl,abs_div,abs_of_pos hR,div_le_iff₀ hR]
    exact hS.le
  obtain ⟨hu',hu''⟩ := le_min_iff.mp hu
  obtain ⟨h₀,h₁⟩ := he u hu'
  have hv : 0 < 1-P.Q (constant u) := sub_pos.mpr ((le_abs_self _).trans_lt
    ((hm _ (fun _ => hu')).trans_lt he'.2))
  have hh : |(1-P.Q (constant u))*(f R - f (radius R u)) - H*P.A*u| ≤ H*P.A*(|u|/2) := by
    rw [h₀,show ∀ x y z : ℝ, x*(H*y)-H*P.A*z = H*(x*y-P.A*z) from fun _ _ _ => by ring,
      abs_mul,abs_of_pos hH,mul_assoc]
    exact mul_le_mul_of_nonneg_left (constant_secant P.inverse hu') hH.le
  have ha := local_signed hv hu'' hh hc hC h₁ hd
  rw [show radius R u = S by unfold radius u; field_simp; ring] at ha
  exact ⟨fun h => ha.1 (div_nonneg (sub_nonneg.mpr h) hR.le),fun h => by
    simpa only [neg_sub,Descends] using ha.2 (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hR.le)⟩

theorem unstable {g : Geometry} {q : Cycle} (hq : q.periodic g K b a ε R)
    (he : q.D = D) (hp : p = q.μ q.peak) (hw : wellPosed K b a ε D) :
    q.unstable K b a ε := by
  subst D
  exact escape hq hw P.inverse (P.start.trans hp) P.cont P.larger P.reach

end Chart
end KineticCanards.History
