module
public import Solution.InnerClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform lower and upper bounds for the coefficient of the corrected speed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}

variable {X Y : ι → Tape}

namespace Core
open Speed.Seam
variable {a a' c : ℝ} {D u v : ι → ℝ}


theorem abs_angle (j : Stage) :
    Relative l d (fun _ => j.sign) (fun _ => j.sign) (fun _ => 1) := by
  have he : (fun _ => (1:ℝ)) =O[l] fun _ => j.sign :=
    isBigO_iff.mpr ⟨1,Eventually.of_forall fun _ => by simp [Real.norm_eq_abs,j.abs_sign]⟩
  exact ⟨Twin.const _,he,he⟩

theorem damping (H : Compared l P A L ρ R r h d q X Y) (hj : j.rising = true) (ha : Band a) :
    Relative (near l a) (base d) (scan j (damper P ρ r X j)) (scan j (damper P ρ r Y j))
      (dragSize R r) := by
  have hi := H.point.comp (near_site l j ha)
  have hh := hi.smooth_away P.a_smooth.continuous P.a_pos
  have hc : Relative (near l a) (base d) (fun p => P.a (pointAt P ρ r X (site j p)))
      (fun p => P.a (pointAt P ρ r Y (site j p))) (fun _ => 1) :=
    ⟨hi.smooth P.a_smooth,hh.1,hh.2⟩
  have hm := rel_pos (hi.smooth P.mass_smooth) (Eventually.of_forall fun _ => P.mass_lower _)
    (Eventually.of_forall fun _ => P.mass_lower _)
  have hr : ∀ᶠ p in near l a, 0 < base r p := (near_fst l a).eventually H.left.zoom.rp
  have hv := ((inner_time H hj ha).div (Relative.self (fun p => base r p^2))
    (hr.mono fun _ h => (sq_pos_of_pos h).ne'))
  have hx := (((abs_angle j).mul hv).mul ((inner_z H j ha).mul hc)).div hm
    (Eventually.of_forall fun _ => one_ne_zero)
  refine hx.congr ?_ ?_ ?_
  · filter_upwards [hr] with p hp
    simp only [scan,unit,damper,pointAt,P.factor_tangent]
    change 0 < r (site j p).1 at hp
    rw [show base r p = r (site j p).1 from rfl,mul_div_cancel_right₀ _ (sq_pos_of_pos hp).ne']
  · filter_upwards [hr] with p hp
    simp only [scan,unit,damper,pointAt,P.factor_tangent]
    change 0 < r (site j p).1 at hp
    rw [show base r p = r (site j p).1 from rfl,mul_div_cancel_right₀ _ (sq_pos_of_pos hp).ne']
  exact Eventually.of_forall fun _ => by
    simp only [height,base,dragSize,Seam.friction,drag,count,span,row,div_pow]
    ring

theorem positive (H : Admissible l P A L ρ R r h X) (j : Stage) (ha : Band a) :
    ∀ᶠ p in near l a, 0 < scan j (damper P ρ r X j) p ∧ 0 < scan j (unit P ρ r X) p := by
  filter_upwards [(near_site l j ha).eventually H.clock_pos,(near_fst l a).eventually H.zoom.rp,
    (near_rows l a).eventually (H.solved.valid.endpoint j),mem l a] with p hc hr he ht
  refine ⟨?_,mul_pos hc (sq_pos_of_pos hr)⟩
  have hz : 0 < j.sign*zed P ρ r X (site j p) := by
    change 0 < j.sign*scan j (zed P ρ r X) p
    have hu : 0 < extent P ρ r X j p.1 := he.1.1
    have hs : 0 < 1-p.2^2 := by nlinarith [(ha.mem ht).1,ht.2]
    rw [site_z,← mul_assoc,← mul_assoc,← sq,← sq_abs,j.abs_sign,one_pow,one_mul]
    exact mul_pos hu hs
  rw [scan,damper,pointAt,P.factor_tangent]
  refine div_pos ?_ (zero_lt_one.trans_le (P.mass_lower _))
  rw [← mul_assoc,mul_right_comm j.sign]
  exact mul_pos (mul_pos hz hc) (P.a_pos _)

theorem drag_pos (S : Zoom l R r h) (a : ℝ) : ∀ᶠ p in near l a, 0 < dragSize R r p := by
  filter_upwards [(near_fst l a).eventually S.np,mem l a] with p hp ht
  exact mul_pos hp (sub_pos.mpr ht.2)
end Core
end KineticCanards.Circuit
