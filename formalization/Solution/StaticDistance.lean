module
public import Solution.StaticBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A past estimate evaluated at the instantaneous voltage. -/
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

variable {W T : Signal ℝ} {L : ℝ}

def coefficient (B C L : ℝ) := (C+2*loss B)*(1+L^2)

theorem coefficient_pos (hC : 0 < C) (B L : ℝ) : 0 < coefficient B C L := by
  have := loss_pos B
  unfold coefficient; positivity

theorem instant (P : Params K b) (H : w.path.Valid) (hl : Long w.input.c)
    (hw : Weight w.input.c W)
    (hg : glued w.input.x) (he : ∀ i, Runs (w.input.c i) (w.input.x i) (T i))
    (ht : ∀ i, ∀ t ∈ seg, |T i t| ≤ L*W i t)
    (hc : Centered (w.law K b))
    (hm : ∀ i, ∀ t ∈ seg, |w.input.x i t| ≤ B) (hσ : |w.input.σ| ≤ 1)
    (hV : ∀ i, ∀ t ∈ seg, mean (w.law K b i t) (fun p => V p^2) ≤ C) (hC : 0 < C)
    (hs : t ∈ seg) (E : Exact K b w (w.input.x i t)) :
    square K b w (w.input.x i t) i t ≤ coefficient B C L*(w.input.r+W i t)^2 := by
  let x := w.input.x i t
  have hp := loss_pos B
  have hh : ∀ j, ∀ s ∈ seg, change K b w x j s ≤
      -200*square K b w x j s+(C+2*loss B)*(w.input.r^2+(w.input.x j s-x)^2) := by
    intro j s hj
    refine (comparison P H E hc hj (hm j s hj) (hm i t hs) hσ (hV j s hj)).trans ?_
    change _+2*(w.input.x j s-x)^2*loss B ≤ _
    linarith only [show 0 ≤ w.input.r^2*C by positivity,
      show 0 ≤ (w.input.x j s-x)^2*C by positivity,
      show 0 ≤ w.input.r^2*loss B by positivity]
  have ha := barrier hl hw (show 0 ≤ C+2*loss B by positivity) hg he ht
    (bounded P H x) (glue P H x) (runs P H x) hh i t hs
  refine ha.trans ?_
  rw [major,coefficient,show w.input.x i t-x = 0 from sub_self _,
    zero_pow (by decide : 2 ≠ 0),add_zero,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : 0 ≤ w.input.r := (H.offset w.skip).small.1
  have hq := hw.pos i hs
  nlinarith only [show 0 ≤ L^2*w.input.r^2 by positivity,
    show 0 ≤ (1+L^2)*w.input.r*W i t by positivity]

def calibrated (K b : ℝ) (w : Slice) (i : ℕ) (t : ℝ) :=
  let x := w.input.x i t
  project (w.law K b i t) w.input.σ w.input.r x (Tilt.graph K (w.input.σ^2) x)

theorem distance (P : Params K b) (H : w.path.Valid) (ht : t ∈ seg)
    (E : Exact K b w (w.input.x i t)) (hd : 0 < w.input.σ^2) :
    (W₂ (calibrated K b w i t) (Gibbs.base P.strong hd (w.input.x i t)))^2 ≤
      w.input.σ^2*square K b w (w.input.x i t) i t +
        (w.input.σ*w.input.r)^2 * mean (w.law K b i t) (fun z => V z^2) := by
  let x := w.input.x i t
  have G : (freeze w x).path.Valid := valid H _ _
  have hu := Pair.first P H G i ht
  have hv := Pair.second P H G i ht
  have hf := Pair.full P H G i ht
  have ha := (w.costs P H i ht).full
  have hb := ((freeze w x).costs P G i ht).full
  rw [← E.base i t ht P.strong hd]
  let σ := w.input.σ
  let r := w.input.r
  let n := Tilt.graph K (σ^2) x
  have hh := hf.w₂_square (Moderate.identity.fst.comp (frame_mod ..))
    (Moderate.identity.snd.comp (frame_mod ..)) (ha.project_map hu σ r x n) (hb.project_map hv σ 0 x n)
  simp only [frame_zero,frame_one,add_sub_add_left_eq_sub,← mul_sub,mul_zero,zero_mul,sub_zero,
    mul_pow,mean_mul,mean_preserved hu (probeV.basic.pow 2).cont] at hh
  simpa only [mul_pow] using! hh

end Static
end KineticCanards.Response
