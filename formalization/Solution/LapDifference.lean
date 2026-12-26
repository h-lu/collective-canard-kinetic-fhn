module
public import Solution.LapHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Relative changes of physical clocks bound both phase errors and period errors. -/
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

variable {R r h d e : ℝ} {j : Stage} {n : ℕ} {J I : Drive}

variable {c g f : ℝ → ℝ} {μ ν : ℝ → Law} {a ε D T m u v : ℝ}

theorem Timer.compare (H : Timer c) (G : Timer g) (ht : t ∈ seg)
    (h : ∀ s ∈ seg, |c s-g s| ≤ d*g s) :
    dist (stamp c t) (stamp g t) ≤ d*stamp g t := by
  have hi : uIcc (0:ℝ) t ⊆ seg := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hc : IntervalIntegrable c volume 0 t := (H.cont.mono hi).intervalIntegrable
  have hg : IntervalIntegrable g volume 0 t := (G.cont.mono hi).intervalIntegrable
  rw [dist_eq_norm,stamp_eq _ ht,stamp_eq _ ht,← intervalIntegral.integral_sub hc hg,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ (hg.const_mul d)
  exact Eventually.of_forall fun s hs => by
    rw [Real.norm_eq_abs]
    exact h s ⟨hs.1.le,hs.2.trans ht.2⟩

namespace Lap
variable {Z W : Lap}

structure Nearby (Z W : Lap) (d : ℝ) : Prop where
  nn : 0 ≤ d
  clocks : ∀ j, ∀ s ∈ seg, |Z.c j s-W.c j s| ≤ d*W.c j s
  laws : ∀ j, ∀ s ∈ seg, W₂ (Z.μ j s) (W.μ j s) ≤ d

theorem Nearby.enlarge (H : Z.Nearby W d) (G : W.Valid) (he : d ≤ e) : Z.Nearby W e :=
  ⟨H.nn.trans he,fun j s hs => (H.clocks j s hs).trans
    (mul_le_mul_of_nonneg_right he ((G.timer j).pos s hs).le),
    fun j s hs => (H.laws j s hs).trans he⟩

theorem dist_sum {x y z w : ℝ} (h : dist x y ≤ d*y) (g : dist z w ≤ d*w) :
    dist (x+z) (y+w) ≤ d*(y+w) := by
  rw [mul_add]
  exact (dist_add_add_le ..).trans (add_le_add h g)

namespace Nearby
variable (H : Z.Nearby W d) (F : Z.Valid) (G : W.Valid)
include H F G

theorem partial_time (j : Stage) (hs : s ∈ seg) :
    dist (stamp (Z.c j) s) (stamp (W.c j) s) ≤ d*stamp (W.c j) s :=
  (F.timer j).compare (G.timer j) hs (H.clocks j)

theorem duration (j : Stage) : dist (Z.time j) (W.time j) ≤ d*W.time j := by
  simpa only [stamp_one,time] using H.partial_time F G j (by simp : (1:ℝ) ∈ seg)

theorem peak : dist Z.peak W.peak ≤ d*W.peak :=
  dist_sum (H.duration F G uL) (H.duration F G uR)
theorem last : dist Z.last W.last ≤ d*W.last :=
  dist_sum (H.peak F G) (H.duration F G dR)
theorem period : dist Z.period W.period ≤ d*W.period :=
  dist_sum (H.last F G) (H.duration F G dL)

theorem start (j : Stage) : dist (Z.start j) (W.start j) ≤ d*W.start j := by
  cases j
  · exact H.peak F G
  · exact H.last F G
  · simp [Lap.start]
  exact H.duration F G uL

theorem phase (j : Stage) (hs : s ∈ seg) :
    dist (Z.atTime j s) (W.atTime j s) ≤ d*W.period := by
  refine (dist_sum (H.start F G j) (H.partial_time F G j hs)).trans
    (mul_le_mul_of_nonneg_left ?_ H.nn)
  have h : stamp (W.c j) s ≤ W.time j := ((G.timer j).mem hs).2
  refine (add_le_add_right h (W.start j)).trans ?_
  cases j <;> simp only [Lap.start,Lap.period,Lap.last,Lap.peak] <;>
    linarith [G.time_pos uL,G.time_pos uR,G.time_pos dR,G.time_pos dL]

end Nearby
end Lap
end KineticCanards.Circuit
