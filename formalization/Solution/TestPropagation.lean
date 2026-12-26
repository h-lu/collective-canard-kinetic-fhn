module
public import Solution.FrozenTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform past propagation of smallness for the centered voltage hierarchy. -/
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


def series (M : Zone ι → E) (y : ι) : Signal E := fun i t => M (y,i,t)
def Weighted (l : Filter ι) (X : ι → Slice) (W : Zone ι → ℝ) :=
  ∀ᶠ y in l, Weight (X y).input.c (series W y)
def Local (l : Filter ι) (M : Zone ι → Action) :=
  ∃ d : ι → ℝ, OnTests (zone l) M (lift d)
def Along (l : Filter ι) (X : ι → Slice) (M N : Zone ι → Action) :=
  ∀ᶠ y in l, ∀ f, Nice f →
    glued (fun i t => M (y,i,t) f) ∧
    ∀ i, Runs ((X y).input.c i) (fun t => M (y,i,t) f) (fun t => N (y,i,t) f)

def L (K : ℝ) (X : ι → Slice) (M : Zone ι → Action) (p : Zone ι) (f : ℝ → ℝ) :=
  M p (oper (Response.field K X p) f)

theorem Weighted.pos (H : Weighted l X W) : ∀ᶠ p in zone l, 0 < W p :=
  zone_iff.mpr (H.mono fun _ hy i _ ht => hy.pos i ht)

theorem OnTests.local_one (H : OnTests (zone l) M (fun _ => 1)) : Local l M :=
  ⟨fun _ => 1,H⟩

theorem Local.bounded (H : Local l M) {s : Set (ℝ → ℝ)} (hs : Box s) :
    ∀ᶠ y in l, ∃ B ≥ 0, ∀ i, ∀ t ∈ seg, ∀ f ∈ s, |M (y,i,t) f| ≤ B := by
  obtain ⟨d,H⟩ := H
  obtain ⟨C,hc,hh⟩ := H s hs
  exact (zone_iff.mp hh).mono fun y h => ⟨C*|d y|,by positivity,h⟩

theorem Good.residual (H : Good l K b X) (h : Local l M) (hw : Weighted l X W)
    (D : Frame) :
    ∀ᶠ y in l, ∃ R ≥ 0, ∀ i, ∀ t ∈ seg, ∀ f ∈ D.ball, ∀ r, Short r →
      |M (y,i,t) (error r (Response.field K X (y,i,t)) f)| ≤ R * W (y,i,t) := by
  obtain ⟨s,hs,he⟩ := H.field_box
  let J := {g : ℝ → ℝ // g ∈ s ∧ ∃ K x σ, Tests.Field g K x σ}
  choose K₀ x₀ σ₀ ha using (fun j : J => j.property.2)
  let I := J × {r // Short r} × D.ball
  have hb : Bundle (fun z : I => error z.2.1.val z.1.val z.2.2.val) :=
    error_bundle (hs.bundle (fun z : I => z.1.property.1)) (fun z => ha _)
      (fun z => z.2.1.property) (D.box.bundle (fun z => z.2.2.property))
  filter_upwards [zone_iff.mp he,zone_iff.mp H.field,h.bounded hb.range,hw] with y hi hj hm hw
  obtain ⟨m,hp,hm⟩ := hm
  obtain ⟨a,hq,hh⟩ := hw.long
  refine ⟨m/a,by positivity,fun i t ht f hf r hr => ?_⟩
  let b : I := (⟨_,hi i t ht,_,_,_,hj i t ht⟩,⟨r,hr⟩,⟨f,hf⟩)
  exact (hm i t ht _ ⟨b,rfl⟩).trans ((div_mul_cancel₀ _ hq.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (hh i t ht) (by positivity)))

theorem propagate (H : Good l K b X) (hw : Weighted l X W) (h : Local l M)
    (h0 : ∀ᶠ p in zone l, ZeroMass (M p)) (he : Along l X M N)
    (hF : OnTests (zone l) (fun p f => N p f-L K X M p f) (fun p => W p*lift d p)) :
    OnTests (zone l) M (fun p => W p*lift d p) := by
  intro s hs
  obtain ⟨D,hD⟩ := Bundle.frame hs
  obtain ⟨A,hA,hf⟩ := hF _ D.box
  refine ⟨A,hA,zone_iff.mpr ?_⟩
  filter_upwards [H.long,hw,zone_iff.mp h0,zone_iff.mp H.field,he,h.bounded D.box,
    zone_iff.mp hf,H.residual h hw D] with y hl hw h₀ ha hg hb hq hr
  obtain ⟨B,_,hb⟩ := hb
  obtain ⟨R,hR,hr⟩ := hr
  let Z (p : Zone ι) (f : ℝ → ℝ) := N p f-L K X M p f
  have hP : Propagation D (X y).input.c (series W y) (series (Response.field K X) y)
      (series M y) (series Z y) (A*|d y|) R := by
    refine ⟨hl,hw,h₀,fun i t ht => ⟨nice_regular (Poisson.regular_A H.params.strong) _,_,_,_,ha i t ht⟩,
      fun f hf => (hg f (D.box.nice hf)).1,?_,⟨B,fun i t ht f hf =>
        (le_abs_self _).trans (hb i t ht f hf)⟩,?_,hr,by positivity,hR⟩
    · intro f hf i
      simpa only [series,Z,L,add_sub_cancel] using (hg f (D.box.nice hf)).2 i
    intro i t ht f hf
    have hh := hq i t ht f hf
    have hp : 0 < W (y,i,t) := hw.pos _ ht
    rw [abs_mul,abs_of_pos hp,mul_comm (W _),← mul_assoc] at hh
    exact (le_abs_self _).trans hh
  intro i t ht f hf
  have hp : 0 < W (y,i,t) := hw.pos _ ht
  rw [abs_mul,abs_of_pos hp,mul_comm (W _),← mul_assoc]
  exact hP.estimate i ht (hs.nice hf) (hD ⟨f,hf⟩)

end KineticCanards.Response
