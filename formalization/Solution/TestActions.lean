module
public import Solution.InvariantTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Linear functionals on smooth tests and one-step dissipation modulo constants. -/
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


abbrev Action := (ℝ → ℝ) → ℝ

namespace Nice
theorem smooth (h : Nice f) : ContDiff ℝ ∞ f := Bundle.smooth h ()
theorem slope (h : Nice f) : Nice (deriv f) := Bundle.slope h
theorem const (a : ℝ) : Nice (fun _ => a) := Bundle.const _
theorem coord : Nice (fun x => x) := Bundle.coord
theorem mul (h : Nice f) (g' : Nice g) : Nice (fun x => f x*g x) := Bundle.mul h g'
theorem cmul (h : Nice f) (a : ℝ) : Nice (fun x => a*f x) := (const a).mul h
theorem add (h : Nice f) (g' : Nice g) : Nice (fun x => f x+g x) := Bundle.add h g'
theorem sub (h : Nice f) (g' : Nice g) : Nice (fun x => f x-g x) := Bundle.sub h g'
theorem neg (h : Nice f) : Nice (fun x => -f x) := Bundle.neg h
theorem pow (h : Nice f) (n : ℕ) : Nice (fun x => f x^n) := Bundle.pow h n
theorem oper (ha : Nice a) (hf : Nice f) : Nice (Tests.oper a f) := Bundle.oper ha hf
end Nice

structure Acts (Y : Action) : Prop where
  add : ∀ {f g}, Nice f → Nice g → Y (fun u => f u+g u) = Y f+Y g
  cmul : ∀ (r : ℝ) {f}, Nice f → Y (fun u => r*f u) = r*Y f

variable {Y Z : Action} {D : Frame}

theorem Acts.zero (H : Acts Y) : Y (fun _ => 0) = 0 := by simpa using H.cmul 0 (Nice.const 0)
theorem Acts.neg (H : Acts Y) (hf : Nice f) : Y (fun u => -f u) = -Y f := by
  simpa using H.cmul (-1) hf
theorem Acts.sub (H : Acts Y) (hf : Nice f) (hg : Nice g) :
    Y (fun u => f u-g u) = Y f-Y g := by
  simp only [sub_eq_add_neg,H.add hf hg.neg,H.neg hg]

structure ZeroMass (Y : Action) : Prop extends Acts Y where
  kill : ∀ c, Y (fun _ => c) = 0

theorem ZeroMass.adjusted (H : ZeroMass Y) (c : ℝ) (hf : Nice f) :
    Y (adjust c f) = c*Y f := by
  unfold adjust
  rw [H.cmul _ (hf.sub (Nice.const _)),H.sub hf (Nice.const _),H.kill,sub_zero]

theorem ZeroMass.bound (H : ZeroMass Y) (hf : Nice f) (hg : Fits D f)
    (he : ∀ g ∈ D.ball, Y g ≤ B) : |Y f| ≤ B := by
  have hp := he _ (adjust_mem hf.smooth hg (by norm_num : |(1:ℝ)| ≤ 1))
  have hm := he _ (adjust_mem hf.smooth hg (by norm_num : |(-1:ℝ)| ≤ 1))
  rw [H.adjusted _ hf] at hm hp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ZeroMass.dissipation (H : ZeroMass Y) (ha : Field a K x σ) (hn : Nice a)
    (hh : Short h) (hf : f ∈ D.ball) (hb : ∀ g ∈ D.ball, Y g ≤ B)
    (he : |Y (error h a f)| ≤ C) :
    Y f + tick h * Y (oper a f) ≤ discount h * B + h^3*C := by
  have hd : 0 < discount h := by linarith [discount_pos hh]
  have hp := D.box.nice hf
  have hi : Nice (error h a f) := error_bundle (ι := Unit) hn (fun _ => ha) (fun _ => hh) hp
  have hs : Nice (step h a f) := by
    rw [show step h a f = _ from funext (ha.exact_step hh f)]
    exact (hp.add ((hn.oper hp).cmul _)).add (hi.cmul _)
  have hs' := hb _ (ha.invariant hh hf)
  rw [H.adjusted _ hs,inv_mul_le_iff₀ hd,show step h a f = _ from funext (ha.exact_step hh f),
    H.add (hp.add ((hn.oper hp).cmul _)) (hi.cmul _),H.add hp ((hn.oper hp).cmul _),
    H.cmul _ hi,H.cmul _ (hn.oper hp)] at hs'
  linarith only [hs',mul_le_mul_of_nonneg_left (abs_le.mp he).1 (pow_nonneg hh.1.le 3)]

end Tests
end KineticCanards.Response
