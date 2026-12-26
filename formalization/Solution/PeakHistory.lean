module
public import Solution.PeakUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Histories in relative radius coordinates. The shift acts on laws and variance inputs. -/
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

namespace Fit
variable {B C M S N c a ε D E σ : ℝ} {U V : Peaks}

open History

def history (σ R : ℝ) (y : History.Seq) : Peaks :=
  ⟨σ,fun n => History.radius R (y n)⟩

theorem history_constant (σ R w : ℝ) :
    history σ R (constant w) = repeatPeak σ (History.radius R w) := rfl

@[simp] theorem history_zero (σ R : ℝ) : history σ R 0 = repeatPeak σ R := by
  simp [history,History.radius,repeatPeak]

theorem history_drop (σ R : ℝ) (y : History.Seq) :
    history σ R (drop 1 y) = (history σ R y).drop 1 := by
  simp only [history,drop,Peaks.drop,Nat.add_comm 1]

theorem history_gap {x y : History.Seq} (hR : 0 < R) (hd : History.Near d x y) :
    Gap R d (history σ R x) (history σ R y) := by
  refine ⟨hd.nonneg,by simpa [history] using hd.nonneg,?_⟩
  intro n
  simp only [history,History.radius,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left (hd n) hR.le

theorem relative_room (hR : R ∈ Ioo 0 Rm) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ w, |w| ≤ d → Within Rm R (History.radius R w) := by
  let d := min (1/2) ((Rm-R)/R)
  have hr := hR.1
  have hp : 0 < d := lt_min (by norm_num) (div_pos (sub_pos.mpr hR.2) hr)
  have hh : d ≤ 1/2 := min_le_left _ _
  refine ⟨d,⟨hp,by linarith⟩,?_⟩
  intro w hw
  have hg := (le_div_iff₀ hr).mp ((abs_le.mp hw).2.trans (min_le_right _ _))
  have he := abs_le.mp (hw.trans hh)
  unfold Within History.radius
  constructor <;> constructor <;> nlinarith

def histLaw (P : Physical K b Rm) (ρ r R σ : ℝ) (y : History.Seq) :=
  (history σ R y).topLaw P ρ r
def histDrift (P : Physical K b Rm) (ρ r R σ : ℝ) (y : History.Seq) :=
  (history σ R y).normalized P ρ r
def histTemp (P : Physical K b Rm) (ρ r R σ : ℝ) (y : History.Seq) :=
  (history σ R y).temperature P ρ r

theorem defect_eq (P : Physical K b Rm) (ρ r R σ : ℝ) (y : History.Seq) :
    History.defect (histTemp P ρ r R σ) (fun y => P.memory σ R (y 1))
      (fun y => P.fit σ R (P.χ σ) (y 1)) y = (history σ R y).residual P ρ r := by
  simp only [History.defect,histTemp,history_drop]
  rfl

theorem mismatch_eq (P : Physical K b Rm) (ρ r R σ : ℝ) (x y : History.Seq) :
    History.discrepancy (histDrift P ρ r R σ) (histTemp P ρ r R σ) x -
      History.discrepancy (histDrift P ρ r R σ) (histTemp P ρ r R σ) y =
      (history σ R x).remainder P ρ r - (history σ R y).remainder P ρ r := by
  rw [History.discrepancy,History.discrepancy,sub_sub_sub_cancel_right]
  rfl

structure LocalData (P : Physical K b Rm) (ρ B h r R C σ d : ℝ) : Prop where
  batch : Batch P ρ B h r R C
  base : Usable Rm B h r R (repeatPeak σ R)
  radius : R ∈ Ioo 0 Rm
  size : d ∈ Ioc 0 1
  inside : ∀ w, |w| ≤ d → Within Rm R (History.radius R w)
  pos : 0 < C
  rate : 0 < r

namespace LocalData
variable (H : LocalData P ρ B h r R C σ d)
include H

theorem usable {y : History.Seq} (hy : History.Box d y) :
    Usable Rm B h r R (history σ R y) :=
  ⟨⟨H.base.small,fun n => H.inside _ (hy n)⟩,H.base.positive,H.base.scale⟩

theorem report {y : History.Seq} (hy : History.Box d y) :
    Report P ρ r R C (history σ R y) := H.batch.single _ (H.usable hy)

theorem changes {x y : History.Seq} (hx : History.Box d x) (hy : History.Box d y)
    (hn : History.Near e x y) :
    Changes P ρ r R C e (history σ R x) (history σ R y) :=
  H.batch.pair _ _ _ (H.usable hx) (H.usable hy) (history_gap H.radius.1 hn)

theorem noise : 0 < σ := H.base.positive

theorem center : History.Box d 0 := History.Box.zero H.size.1.le

end LocalData
end Fit
end KineticCanards.Circuit
