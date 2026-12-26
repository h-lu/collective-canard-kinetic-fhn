module
public import Solution.TestContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Invariance modulo constants and bounded Taylor remainders on the invariant set. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

namespace Tests
variable {f g a : ℝ → ℝ} {n m : ℕ} {B C : ℝ}
variable {φ ψ ξ : ι → ℝ → ℝ} {d e : ι → ℝ}


def adjust (c : ℝ) (f : ℝ → ℝ) (u : ℝ) := c*(f u-f 0)

theorem smooth_adjust (hf : ContDiff ℝ ∞ f) (c : ℝ) : ContDiff ℝ ∞ (adjust c f) :=
  contDiff_const.mul (hf.sub contDiff_const)

theorem adjust_jet (hf : ContDiff ℝ ∞ f) (hn : 0 < n) (c u : ℝ) :
    jet n (adjust c f) u = c*jet n f u := by
  unfold jet adjust
  rw [iteratedDeriv_const_mul c (((hf.sub contDiff_const).of_le
    (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt)]
  have hg : ContDiffAt ℝ (n : ℕ∞ω) f u := (hf.of_le (by simp)).contDiffAt
  have ht := iteratedDeriv_sub hg (contDiffAt_const (c := f 0))
  rw [show (fun u => f u-f 0) = f-(fun _ => f 0) from rfl,ht,iteratedDeriv_const]
  simp [hn.ne']

variable {D : Frame}

theorem adjust_mem (hf : ContDiff ℝ ∞ f) (hg : Fits D f) {c : ℝ} (hc : |c| ≤ 1) :
    adjust c f ∈ D.ball := by
  refine ⟨smooth_adjust hf _,by simp [adjust],fun n hn u => ?_⟩
  rw [adjust_jet hf hn,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hg n hn u)

theorem Field.invariant (H : Field a K x σ) (hh : Short h) (hf : f ∈ D.ball) :
    adjust (discount h)⁻¹ (step h a f) ∈ D.ball := by
  have hp : 0 < discount h := by linarith [discount_pos hh]
  have hs := H.step_smooth h hf.1
  refine ⟨smooth_adjust hs _,by simp [adjust],fun n hn u => ?_⟩
  rw [adjust_jet hs hn,abs_mul,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp]
  exact H.derivative hh hf.1 hf.2.2 n hn u

theorem back_bundle {k x s : ι → ℝ} (ha : ∀ i, Field (φ i) (k i) (x i) (s i))
    (hd : ∀ i, Short (d i)) : Bundle (fun i => back (d i) (φ i)) := by
  obtain ⟨D,hD⟩ := (Bundle.coord (ι := ι)).frame
  apply D.family (fun i => (ha i).inverse _)
  · intro i n hn u
    have he : step (d i) (φ i) id = back (d i) (φ i) := by
      funext y; simp only [step,noiseStep,id]; ring
    rw [← he]
    exact ((ha i).derivative (hd i) contDiff_id (hD i) n hn u).trans
      (mul_le_of_le_one_left (D.positive ..).le (discount_le (hd i)))
  refine ⟨1,1,one_pos,fun i u => ?_⟩
  have hh := (ha i).shift (d i) (back (d i) (φ i) u)
  rw [(ha i).right] at hh
  rw [pow_one,one_mul]
  linarith [tick_le (hd i)]

def error (h : ℝ) (a f : ℝ → ℝ) := fun x => remainder h a f (back h a x)

theorem error_bundle {k x s : ι → ℝ} (hg : Bundle ψ)
    (ha : ∀ i, Field (ψ i) (k i) (x i) (s i))
    (hd : ∀ i, Short (d i)) (hf : Bundle φ) :
    Bundle (fun i => error (d i) (ψ i) (φ i)) :=
  (hg.remainder hf ⟨1/32,fun i => by rw [abs_of_pos (hd i).1]; exact (hd i).2⟩
    (fun i => (hd i).1.ne')).comp (back_bundle ha hd)

theorem Field.exact_step (H : Field a K x σ) (hh : Short h) (f : ℝ → ℝ) (u : ℝ) :
    step h a f u = f u + tick h*oper a f u + h^3*error h a f u :=
  step_eq hh.1.ne' (H.right h u) f

end Tests
end KineticCanards.Response
