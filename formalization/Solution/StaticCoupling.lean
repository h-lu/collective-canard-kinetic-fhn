module
public import Solution.StaticDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The squared voltage distance in the coupling to a static law. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
namespace Static
variable {c : Signal ℝ} {μ : Track} {i : ℕ} {B C : ℝ}
variable {f g : ℝ → ℝ} {D : Frame}

variable {w : Slice} {m a d : ℝ} {γ : ProbabilityMeasure Duo} {ν : ProbabilityMeasure Plane}

def pair (K b : ℝ) (w : Slice) (x : ℝ) := Pair.law K b w (freeze w x)

def square (K b : ℝ) (w : Slice) (x : ℝ) (i : ℕ) (t : ℝ) :=
  mean (pair K b w x i t) (fun z => gapU z^2)

def change (K b : ℝ) (w : Slice) (x : ℝ) (i : ℕ) (t : ℝ) :=
  rate (pair K b w x i t) K w.input.σ w.input.r (w.input.x i t) x
    (input w.input (w.law K b) i t -
      feedbackLaw w.input.σ x ((freeze w x).law K b i t))

theorem flux_eq (K b : ℝ) (w : Slice) (x : ℝ) (i : ℕ) (t : ℝ) (z : Duo) :
    Pair.flux K b w (freeze w x) i t (fun z => gapU z^2) z =
      w.input.c i t * (2*source 0 (gapU z)
        (driftGap K w.input.σ w.input.r (w.input.x i t) x
          (input w.input (w.law K b) i t -
            feedbackLaw w.input.σ x ((freeze w x).law K b i t)) z) 0) := by
  have he : gapU (Pair.vector K b w i t z.1,Pair.vector K b (freeze w x) i t z.2) =
      w.input.c i t * driftGap K w.input.σ w.input.r (w.input.x i t) x
        (input w.input (w.law K b) i t -
          feedbackLaw w.input.σ x ((freeze w x).law K b i t)) z := by
    rw [← gap_eq,mul_sub,gapU_apply]
    change _ - w.input.c i t * driftU K w.input.σ x
      (feedbackLaw w.input.σ x ((freeze w x).law K b i t)) (U z.2) (0*V z.2) = _
    rw [zero_mul]
    rfl
  have hn : gapU (noise (w.input.c i t),noise ((freeze w x).input.c i t)) = 0 :=
    sub_self (U (noise (w.input.c i t)))
  rw [Pair.flux,power_gen gapU 0,he,hn]
  simp [source]
  ring

variable (P : Params K b) (H : w.path.Valid)
include P H

theorem runs (x : ℝ) (i : ℕ) :
    Runs (w.input.c i) (square K b w x i) (change K b w x i) := by
  have he := Pair.identity (v := freeze w x) P H (valid H _ _) i ((Probe.linear gapU).pow 2)
  refine ⟨he.cont,fun t ht => (he.deriv _ ht).congr_deriv ?_⟩
  simp only [change,rate,pair,one_mul,← mean_mul]
  exact mean_congr _ (flux_eq K b w x i t)

theorem glue (x : ℝ) : glued (square K b w x) := fun i =>
  congrArg (fun ν => mean ν (fun z => gapU z^2))
    (Pair.glued_joint (v := freeze w x) P H (valid H _ _) i)

theorem bounded (x : ℝ) : BoundedAbove (square K b w x) := by
  refine ⟨4*ceiling 2,fun i t ht => ?_⟩
  have G : (freeze w x).path.Valid := valid H _ _
  have hu := Pair.first P H G i ht
  have hv := Pair.second P H G i ht
  have hf := Pair.full P H G i ht
  have ha := (Moderate.identity (E := Duo)).fst.comp (probeU.basic.pow 2)
  have hb := (Moderate.identity (E := Duo)).snd.comp (probeU.basic.pow 2)
  have hh := hf.mono ((Probe.linear_bound gapU).pow 2)
    ((Moderate.const (2:ℝ)).mul (ha.add hb)) (fun z => by
      rw [gapU_apply]; nlinarith only [sq_nonneg (U z.1+U z.2)])
  rw [mean_mul,hf.add ha hb,mean_preserved hu (probeU.basic.pow 2).cont,
    mean_preserved hv (probeU.basic.pow 2).cont] at hh
  have h₁ := (w.costs P H i ht).voltage 2
  have h₂ := ((freeze w x).costs P G i ht).voltage 2
  simp only [sq_abs] at h₁ h₂
  exact hh.trans (by linarith only [h₁,h₂])

theorem comparison (E : Exact K b w x) (hc : Centered (w.law K b)) (ht : t ∈ seg)
    (hm : |w.input.x i t| ≤ B) (hx : |x| ≤ B) (hσ : |w.input.σ| ≤ 1)
    (hV : mean (w.law K b i t) (fun p => V p^2) ≤ C) :
    change K b w x i t ≤ -200*square K b w x i t +
      w.input.r^2*(C/4)+2*(w.input.x i t-x)^2*loss B := by
  have G : (freeze w x).path.Valid := valid H _ _
  have hu := Pair.first P H G i ht
  have hv := Pair.second P H G i ht
  have hf := Pair.full P H G i ht
  refine rate_le P.strong hf ?_ (slow_sq hu hV _) (correction_sq hm hx hσ hf
    ((freeze w x).costs P G i ht) hv) _
  have ha := (Moderate.identity (E := Duo)).fst.comp probeU.basic
  have hb := (Moderate.identity (E := Duo)).snd.comp probeU.basic
  rw [show ⇑gapU = fun z => U z.1-U z.2 from rfl,hf.sub ha hb,
    mean_preserved hu probeU.basic.cont,mean_preserved hv probeU.basic.cont,
    (hc i t ht).1,E.center _ _ ht,sub_zero]

end Static
end KineticCanards.Response
