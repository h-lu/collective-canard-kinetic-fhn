module
public import Solution.PowerFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrable forcing at every positive integer order. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.Moments
open Driven Wiener

variable {α : Type*} [MeasurableSpace α] {Q : Measure α} {f g : α → ℝ}

structure All (Q : Measure α) (f : α → ℝ) : Prop where
  meas : Measurable f
  int : ∀ n : ℕ, Integrable (fun x => |f x|^n) Q

namespace All
variable (hf : All Q f)

theorem const [IsFiniteMeasure Q] (c : ℝ) : All Q (fun _ => c) :=
  ⟨measurable_const,fun _ => integrable_const _⟩

theorem sum (hf : All Q f) (hg : All Q g) : All Q (fun x => f x+g x) := by
  refine ⟨hf.meas.add hg.meas,?_⟩
  intro n
  apply (((hf.int n).add (hg.int n)).const_mul ((2:ℝ)^(n-1))).mono'
    (((continuous_abs.measurable.comp (hf.meas.add hg.meas)).pow_const _).aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  simp only [Real.norm_eq_abs,abs_pow,Function.comp_apply,abs_abs,Pi.add_apply]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) n).trans
    (add_pow_le (abs_nonneg _) (abs_nonneg _) n)

theorem mul (hf : All Q f) (c : ℝ) : All Q (fun x => c*f x) := by
  refine ⟨measurable_const.mul hf.meas,?_⟩
  intro n
  simp_rw [abs_mul,mul_pow]
  exact (hf.int _).const_mul _

theorem abs_val (hf : All Q f) : All Q (fun x => |f x|) :=
  ⟨continuous_abs.measurable.comp hf.meas,fun n => by simpa using hf.int n⟩

theorem pow (hf : All Q f) (n : ℕ) : All Q (fun x => (f x)^n) :=
  ⟨hf.meas.pow_const _,fun m => by simpa [pow_mul] using hf.int (n*m)⟩

theorem one (hf : All Q f) : Integrable f Q :=
  (integrable_norm_iff hf.meas.aestronglyMeasurable).mp (by simpa using hf.int 1)
end All

def bill (K b a ε D M T : ℝ) (n : ℕ) (ω : Ω) :=
  2^n * 2^(n+1) * ((∫ s in Icc 0 T, source K b a ε M n (noise D ω s)) +
      ((noise D ω T)^2)^(n+1))

theorem bill_int (K b a ε M : ℝ) {D T : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ T) (n : ℕ) :
    Integrable (bill K b a ε D M T n) P := by
  let Q := (volume.restrict (Icc 0 T)).prod P
  have hi : All Q (fun z : ℝ × Ω => noise D z.2 z.1) :=
    ⟨measurable_noise_pair _,product_moment hd T⟩
  have hj : All P (fun ω => noise D ω T) :=
    ⟨by rw [← inc_from_zero]; exact measurable_inc _ _ _,fun k => by
      simpa only [inc_from_zero] using inc_integrable hd le_rfl ht k⟩
  have hs : All Q (fun z : ℝ × Ω => source K b a ε M n (noise D z.2 z.1)) :=
    (((((((All.const (|K| * M)).sum (hi.abs_val.mul |K-1|)).sum
      (hi.abs_val.pow 3)).pow 2).mul ε).sum ((((All.const a).sum hi).pow 2).mul (ε/b))).pow
      (n+1)).mul (factor (ε*b) n)
  exact (hs.one.integral_prod_right.add ((hj.pow 2).pow (n+1)).one).const_mul _

theorem bill_nonneg {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) (K a D M T : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ bill K b a ε D M T n ω := by
  apply mul_nonneg (by positivity)
  refine add_nonneg (integral_nonneg (fun s => ?_)) (by positivity)
  exact mul_nonneg (factor_pos (mul_pos he hb) _).le (pow_nonneg (cost_pos hb he _ _ _ _) _)

end KineticCanards.Moments
