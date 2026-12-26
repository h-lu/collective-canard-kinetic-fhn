module
public import Solution.CenteredStep
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite distributions obtained by successive symmetric increments. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open scoped ENNReal

inductive Cloud (E : Type*)
| pure (p : E)
| fork (p q : Cloud E)

namespace Cloud

def avg : Cloud E → (E → ℝ) → ℝ
| pure p, f => f p
| fork p q, f => (p.avg f + q.avg f)/2

def bind (X : Cloud E) (F : E → Cloud G) : Cloud G :=
  match X with
  | pure x => F x
  | fork p q => fork (p.bind F) (q.bind F)

def push (X : Cloud E) (f : E → F) := X.bind (fun p => pure (f p))
def step (X : Cloud E) (f : E → ℝ → G) :=
  X.bind (fun p => fork (pure (f p 1)) (pure (f p (-1))))

variable (X : Cloud E)

theorem avg_bind (f : E → Cloud F) (g : F → ℝ) :
    (X.bind f).avg g = X.avg (fun x => (f x).avg g) := by
  induction X <;> simp_all [avg,bind]

theorem avg_push (f : E → F) (g : F → ℝ) : (X.push f).avg g = X.avg (fun x => g (f x)) :=
  X.avg_bind _ g

theorem avg_step (f : E → ℝ → F) (g : F → ℝ) :
    (X.step f).avg g = X.avg (fun x => (g (f x 1)+g (f x (-1)))/2) :=
  X.avg_bind _ g

theorem push_id : X.push (fun p => p) = X := by
  unfold push
  induction X <;> simp_all [bind]

theorem push_step (f : E → ℝ → E) (g : F → ℝ → F) (a : E → F)
    (he : ∀ p z, a (f p z) = g (a p) z) :
    (X.step f).push a = (X.push a).step g := by
  unfold step push
  induction X <;> simp_all [bind]

theorem push_comp (f : E → F) (g : F → G) :
    (X.push f).push g = X.push (fun p => g (f p)) := by
  unfold push
  induction X <;> simp_all [bind]

theorem mono {f g : E → ℝ} (h : ∀ x, f x ≤ g x) : X.avg f ≤ X.avg g := by
  induction X with
  | pure p => exact h p
  | fork _ _ h₁ h₂ => rw [avg,avg]; gcongr

@[simp] theorem const (a : ℝ) : X.avg (fun _ => a) = a := by
  induction X <;> simp only [avg]; linarith

theorem add (f g : E → ℝ) : X.avg (fun x => f x+g x) = X.avg f+X.avg g := by
  induction X <;> simp only [avg]; linarith

theorem sub (f g : E → ℝ) : X.avg (fun x => f x-g x) = X.avg f-X.avg g := by
  induction X <;> simp only [avg]; linarith

theorem mul (c : ℝ) (f : E → ℝ) : X.avg (fun x => c*f x) = c*X.avg f := by
  induction X <;> simp_all only [avg]; ring

theorem div (f : E → ℝ) (c : ℝ) : X.avg (fun x => f x/c) = X.avg f/c := by
  simp only [div_eq_inv_mul,mul]

theorem abs (f : E → ℝ) : |X.avg f| ≤ X.avg (fun x => |f x|) := by
  induction X with
  | pure => exact le_rfl
  | fork _ _ h₁ h₂ =>
    rw [avg,avg,abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add h₁ h₂)) two_pos.le

variable [MeasurableSpace E]

def measure : Cloud E → Measure E
| pure p => Measure.dirac p
| fork p q => (2:ℝ≥0∞)⁻¹ • (p.measure + q.measure)

instance : IsProbabilityMeasure X.measure := by
  induction X with
  | pure p => exact Measure.dirac.isProbabilityMeasure
  | fork p q hp hq =>
    constructor
    rw [measure,smul_apply,add_apply,measure_univ,measure_univ,
      one_add_one_eq_two,smul_eq_mul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

def law : ProbabilityMeasure E := (⟨X.measure,inferInstance⟩ : ProbabilityMeasure E)

variable [MeasurableSingletonClass E]
theorem integrable (f : E → ℝ) : Integrable f X.measure := by
  induction X with
  | pure p => exact integrable_dirac (by simp)
  | fork p q hp hq => exact (hp.add_measure hq).smul_measure (by simp : (2:ℝ≥0∞)⁻¹ ≠ ⊤)

theorem expect (f : E → ℝ) : (∫ x, f x ∂X.measure) = X.avg f := by
  induction X with
  | pure p => exact integral_dirac f p
  | fork p q hp hq =>
    rw [measure,integral_smul_measure,integral_add_measure (p.integrable f) (q.integrable f),hp,hq,avg]
    simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
    ring

end Cloud
end KineticCanards.Response
