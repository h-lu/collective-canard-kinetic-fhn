module
public import Solution.MixedGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Differentiation of glued time-dependent scalar and test expectations in physical clocks. -/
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


variable {F₀ G₀ H₀ I₀ : Zone ι → ℝ}

def Moving (l : Filter ι) (X : ι → Slice) (F G : Zone ι → ℝ) :=
  ∀ᶠ y in l, glued (series F y) ∧
    ∀ i, Runs ((X y).input.c i) (series F y i) (series G y i)

theorem Moving.const (c : ℝ) : Moving l X (fun _ => c) (fun _ => 0) :=
  Eventually.of_forall fun _ => ⟨fun _ => rfl,fun _ => ⟨continuousOn_const,fun s _ => by
    rw [series,mul_zero]; exact hasDerivAt_const _ _⟩⟩

theorem Moving.base (d : ι → ℝ) : Moving l X (lift d) (fun _ => 0) :=
  Eventually.of_forall fun y => ⟨fun _ => rfl,fun _ => ⟨continuousOn_const (c := d y),fun s _ => by
    simp only [series,mul_zero]; exact hasDerivAt_const s (d y)⟩⟩

theorem Moving.congr (H : Moving l X F₀ G₀) (he : F₀ =ᶠ[zone l] H₀) (hg : G₀ =ᶠ[zone l] I₀) :
    Moving l X H₀ I₀ := by
  filter_upwards [H,zone_iff.mp he,zone_iff.mp hg] with y hy hf hq
  refine ⟨fun i => (hf _ _ (by simp : (1:ℝ) ∈ seg)).symm.trans
    ((hy.1 i).trans (hf _ _ (by simp : (0:ℝ) ∈ seg))),?_⟩
  intro i
  refine ⟨(hy.2 i).cont.congr (fun s hs => (hf i s hs).symm),fun s hs => ?_⟩
  have ht : series H₀ y i =ᶠ[𝓝 s] series F₀ y i :=
    Eventually.mono (Icc_mem_nhds hs.1 hs.2 : ∀ᶠ t in 𝓝 s, t ∈ seg) fun t ht => (hf i t ht).symm
  exact (((hy.2 i).deriv s hs).congr_of_eventuallyEq ht).congr_deriv
    (congrArg (_ * ·) (hq _ _ (Ioo_subset_Icc_self hs)))

theorem Moving.add (H : Moving l X F₀ G₀) (G : Moving l X H₀ I₀) :
    Moving l X (fun p => F₀ p+H₀ p) (fun p => G₀ p+I₀ p) := by
  filter_upwards [H,G] with y hy hg
  refine ⟨fun i => congrArg₂ (· + ·) (hy.1 i) (hg.1 i),fun i =>
    ⟨(hy.2 i).cont.add (hg.2 i).cont,fun s hs => ?_⟩⟩
  exact (((hy.2 i).deriv s hs).add ((hg.2 i).deriv s hs)).congr_deriv (mul_add ..).symm

theorem Moving.sub (H : Moving l X F₀ G₀) (G : Moving l X H₀ I₀) :
    Moving l X (fun p => F₀ p-H₀ p) (fun p => G₀ p-I₀ p) := by
  filter_upwards [H,G] with y hy hg
  refine ⟨fun i => congrArg₂ (· - ·) (hy.1 i) (hg.1 i),fun i =>
    ⟨(hy.2 i).cont.sub (hg.2 i).cont,fun s hs => ?_⟩⟩
  exact (((hy.2 i).deriv s hs).sub ((hg.2 i).deriv s hs)).congr_deriv (mul_sub ..).symm

theorem Moving.mul (H : Moving l X F₀ G₀) (G : Moving l X H₀ I₀) :
    Moving l X (fun p => F₀ p*H₀ p) (fun p => G₀ p*H₀ p+F₀ p*I₀ p) := by
  filter_upwards [H,G] with y hy hg
  refine ⟨fun i => congrArg₂ (· * ·) (hy.1 i) (hg.1 i),fun i =>
    ⟨(hy.2 i).cont.mul (hg.2 i).cont,fun s hs => ?_⟩⟩
  exact (((hy.2 i).deriv s hs).mul ((hg.2 i).deriv s hs)).congr_deriv (by unfold series; ring)

theorem Moving.left (H : Moving l X F₀ G₀) (d : ι → ℝ) :
    Moving l X (fun p => lift d p*F₀ p) (fun p => lift d p*G₀ p) := by
  simpa only [zero_mul,zero_add] using (Moving.base d).mul H

theorem along_iff : Along l X M N ↔
    ∀ᶠ y in l, ∀ f, Nice f → glued (series (fun p => M p f) y) ∧
      ∀ i, Runs ((X y).input.c i) (series (fun p => M p f) y i) (series (fun p => N p f) y i) := Iff.rfl

theorem Along.eval (H : Along l X M N) (hf : Nice f) :
    Moving l X (fun p => M p f) (fun p => N p f) := H.mono fun _ hi => hi f hf

theorem Good.along (G : Good l K b X) (n : ℕ) : Along l X (mix K b X n) (dotMix K b X n) := by
  filter_upwards [G.saturated,zone_iff.mp G.equation] with y hy he
  intro f hf
  refine ⟨fun i => congrArg (fun μ => mean μ (test n f)) (hy.glue i),fun i => ?_⟩
  have hh := hy.eqn i _ (probe_test n hf)
  exact ⟨hh.cont,fun t ht => (hh.deriv t ht).congr_deriv
    (congrArg (_ * ·) (he i t (Ioo_subset_Icc_self ht) n f hf))⟩

end KineticCanards.Response
