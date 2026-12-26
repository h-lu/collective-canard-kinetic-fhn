module
public import Solution.PastDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A dual maximum principle for the dissipative voltage generator on the entire past. -/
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


variable {c w : Signal ℝ} {Y Z : Signal Action} {a₀ : Signal (ℝ → ℝ)} {S R A : ℝ} {D : Frame}

def Envelope (D : Frame) (Y : Signal Action) (w : Signal ℝ) (S : ℝ) :=
  0 ≤ S ∧ ∀ i, ∀ t ∈ seg, ∀ f ∈ D.ball, Y i t f ≤ S*w i t

structure Propagation (D : Frame) (c w : Signal ℝ) (a₀ : Signal (ℝ → ℝ))
    (Y Z : Signal Action) (A R : ℝ) : Prop where
  long : Long c
  weight : Weight c w
  mass : ∀ i, ∀ t ∈ seg, ZeroMass (Y i t)
  field : ∀ i, ∀ t ∈ seg, Nice (a₀ i t) ∧ ∃ K x σ, Field (a₀ i t) K x σ
  glue : ∀ f ∈ D.ball, glued (fun i t => Y i t f)
  flow : ∀ f ∈ D.ball, ∀ i, Runs (c i) (fun t => Y i t f)
    (fun t => Y i t (oper (a₀ i t) f)+Z i t f)
  bounded : ∃ M, ∀ i, ∀ t ∈ seg, ∀ f ∈ D.ball, Y i t f ≤ M
  source : ∀ i, ∀ t ∈ seg, ∀ f ∈ D.ball, Z i t f ≤ A*w i t
  residual : ∀ i, ∀ t ∈ seg, ∀ f ∈ D.ball, ∀ h, Short h → |Y i t (error h (a₀ i t) f)| ≤ R*w i t
  pos : 0 ≤ A ∧ 0 ≤ R

namespace Propagation
variable (H : Propagation D c w a₀ Y Z A R)
include H

theorem exists_bound : ∃ S, Envelope D Y w S := by
  obtain ⟨M,hM⟩ := H.bounded
  obtain ⟨m,hm,h⟩ := H.weight.long
  exact ⟨|M|/m,by positivity,fun i t ht f hf => (hM i t ht f hf).trans <|
    (le_abs_self M).trans <| (div_mul_cancel₀ _ hm.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (h i t ht) (by positivity))⟩

theorem least : ∃ S, Envelope D Y w S ∧ ∀ T, Envelope D Y w T → S ≤ T := by
  let s := {z | Envelope D Y w z}
  have hb : BddBelow s := ⟨0,fun _ h => h.1⟩
  have hn : s.Nonempty := H.exists_bound
  refine ⟨sInf s,⟨le_csInf hn (fun _ h => h.1),?_⟩,fun _ h => csInf_le hb h⟩
  intro i t ht f hf
  rw [← div_le_iff₀ (H.weight.pos i ht)]
  exact le_csInf hn fun z hz => (div_le_iff₀ (H.weight.pos i ht)).mpr (hz.2 i t ht f hf)

theorem improved (hh : Short h) (hs : Envelope D Y w S) :
    Envelope D Y w (reduce h S (A+2*h*R)) := by
  have ht := tick_pos hh
  have hh' := hh.1
  have ha := H.pos.1
  have hr := H.pos.2
  have hj : 0 ≤ A+2*h*R := by positivity
  refine ⟨reduce_nonneg hh hs.1 hj,?_⟩
  intro i t ht' f hf
  obtain ⟨M,hM⟩ := H.bounded
  refine H.weight.reduce_bound (y := fun i t => Y i t f) H.long hh hs.1 hj
    (fun i => (H.flow f hf i).cont) (H.glue f hf)
    ⟨M,fun i t ht => hM i t ht f hf⟩ (fun i t ht => hs.2 i t ht f hf) ?_ i t ht'
  intro j s hu
  have hv := Ioo_subset_Icc_self hu
  obtain ⟨hn,K,x,σ,ha⟩ := H.field j s hv
  have he := (H.mass j s hv).dissipation ha hn hh hf (hs.2 j s hv) (H.residual j s hv f hf h hh)
  refine ⟨_,(H.flow f hf j).deriv s hu,?_⟩
  have hi := mul_le_mul_of_nonneg_left (H.source j s hv f hf) ht.le
  unfold tick at *
  linarith only [hi,he]

theorem estimate (i : ℕ) (ht : t ∈ seg) (hf : Nice f) (hg : Fits D f) :
    |Y i t f| ≤ A*w i t := by
  obtain ⟨S,hs,hS⟩ := H.least
  suffices he : S ≤ A by
    exact ((H.mass i t ht).bound hf hg (hs.2 i t ht)).trans
      (mul_le_mul_of_nonneg_right he (H.weight.pos i ht).le)
  have he (h : ℝ) (hh : Short h) : 20*S ≤ A+2*h*R := by
    have hu := hS _ (H.improved hh hs)
    apply le_of_mul_le_mul_left _ (tick_pos hh)
    unfold reduce discount at hu
    linarith
  by_contra! ha
  let v := min (1/32) ((S-A)/(4*(R+1)))
  have hp := H.pos.2
  have hv : Short v := ⟨by unfold v; have := sub_pos.mpr ha; positivity,min_le_left _ _⟩
  have hh := (le_div_iff₀ (by positivity : 0 < 4*(R+1))).mp (min_le_right (1/32:ℝ) ((S-A)/(4*(R+1))))
  change v*(4*(R+1)) ≤ S-A at hh
  linarith [he v hv,hv.1,hs.1]

end Propagation
end Tests
end KineticCanards.Response
