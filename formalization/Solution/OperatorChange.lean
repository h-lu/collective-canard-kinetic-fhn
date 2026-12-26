module
public import Solution.TestChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Subtract the equations before propagation to compare paths with different clocks. -/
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
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}


theorem OnTests.generator_change (H : OnTests l A w) (ha : ∀ᶠ i in l, Acts (A i))
    (hf : ∀ᶠ i in l, Nice (φ i) ∧ Nice (ψ i)) (hg : Changed l d φ ψ) :
    OnTests l (fun i f => A i (Tests.oper (φ i) f)-A i (Tests.oper (ψ i) f)) (fun i => w i*d i) := by
  obtain ⟨ξ,⟨s,hs,hh⟩,he⟩ := hg
  intro u hu
  have hq : Bundle (fun p : s × u => fun x => p.1.val x * deriv p.2.val x) :=
    (Bundle.reindex hs Prod.fst).mul (Bundle.reindex hu Prod.snd).slope
  obtain ⟨C,hc,hC⟩ := H _ hq.range
  refine ⟨C,hc,?_⟩
  filter_upwards [ha,hf,hh,he,hC] with i ha hf hi hd hC
  intro f hj
  have hn := hu.nice hj
  have hp := (hs.nice hi).mul hn.slope
  have hm : (fun x => Tests.oper (φ i) f x-Tests.oper (ψ i) f x) =
      fun x => d i*(ξ i x*deriv f x) := by
    funext x; unfold Tests.oper; rw [← mul_assoc,← hd]; ring
  rw [← ha.sub (hf.1.oper hn) (hf.2.oper hn),hm,ha.cmul _ hp,abs_mul,abs_mul,mul_comm |d i|,
    ← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (hC _ ⟨(⟨_,hi⟩,⟨_,hj⟩),rfl⟩) (abs_nonneg _)

theorem Close.L_change (H : Close l K b X Y d) (h : OnTests (zone l) M W)
    (hm : ∀ᶠ p in zone l, Acts (M p)) :
    OnTests (zone l) (fun p f => L K X M p f-L K Y M p f) (fun p => W p*lift d p) := by
  have ha := Poisson.regular_A H.params.strong
  exact h.generator_change hm (Eventually.of_forall fun _ => ⟨nice_regular ha _,nice_regular ha _⟩)
    (regular_change ha H.env)

theorem Close.generator (H : Close l K b X Y d) (h : Similar (zone l) (lift d) M N W)
    (hm : ∀ᶠ p in zone l, Acts (N p)) :
    Similar (zone l) (lift d) (L K X M) (L K Y N) W :=
  ⟨h.fst.oper H.fst.field_box,h.snd.oper H.snd.field_box,
    ((h.diff.oper H.fst.field_box).add (H.L_change h.snd hm)).congr
      (Eventually.of_forall fun _ _ _ => by unfold L; ring)⟩

theorem Along.difference (H : Along l X M N) (G : Along l Y P Q)
    (hx : ∀ᶠ p in zone l, 0 < clock X p) :
    Along l X (fun p f => M p f-P p f) (fun p f => N p f-ratio X Y p*Q p f) := by
  filter_upwards [H,G,zone_iff.mp hx] with y hy hq hc
  intro f hf
  obtain ⟨hg,he⟩ := hy f hf
  obtain ⟨hg',he'⟩ := hq f hf
  refine ⟨fun i => congrArg₂ (· - ·) (hg i) (hg' i),fun i =>
    ⟨(he i).cont.sub (he' i).cont,fun t ht => ?_⟩⟩
  refine (((he i).deriv t ht).sub ((he' i).deriv t ht)).congr_deriv ?_
  have hp : (X y).input.c i t ≠ 0 := (hc i t (Ioo_subset_Icc_self ht)).ne'
  simp only [ratio,clock,readAt]
  field_simp

theorem ZeroMass.diff {A B : Action} (ha : ZeroMass A) (hb : ZeroMass B) :
    ZeroMass (fun f => A f-B f) := by
  refine ⟨⟨fun hf hg => ?_,fun c _ hf => ?_⟩,fun c => by rw [ha.kill,hb.kill,sub_zero]⟩
  · rw [ha.add hf hg,hb.add hf hg]; ring
  rw [ha.cmul _ hf,hb.cmul _ hf]; ring

theorem Local.diff (H : Local l M) (G : Local l N) : Local l (fun p f => M p f-N p f) := by
  obtain ⟨d,hd⟩ := H
  obtain ⟨e,he⟩ := G
  refine ⟨fun y => |d y|+|e y|,(hd.trans (IsBigO.by_abs ?_)).sub (he.trans (IsBigO.by_abs ?_))⟩
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_right (abs_nonneg _)
  exact Eventually.of_forall fun _ => le_add_of_nonneg_left (abs_nonneg _)

end KineticCanards.Response
