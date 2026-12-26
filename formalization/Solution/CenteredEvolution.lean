module
public import Solution.ProbeAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The single centered equation in each physical clock, with a bounded feedback to be removed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}


def infinitesimal (K b r σ x j : ℝ) (f : Plane → ℝ) (p : Plane) :=
  D₁ f p (drift K b r σ x j p)+D₂ f p (point 1 0)

theorem drift_bound (K b r σ x j : ℝ) : Moderate (drift K b r σ x j) := by
  have he : drift K b r σ x j = corrected K b r σ (1,x,j) 0 := by
    ext p i
    simp [drift,corrected]
  rw [he]
  exact corrected_bound _ _ _ _ (Moderate.const _) Moderate.identity (Moderate.const _)

theorem gen_bound (K b r σ x j : ℝ) {f : Plane → ℝ} (hf : Probe f) :
    Moderate (infinitesimal K b r σ x j f) :=
  (hf.lift₁ Moderate.identity (drift_bound ..)).add (hf.lift₂ Moderate.identity (Moderate.const _))

abbrev Track := Signal (ProbabilityMeasure Plane)

def input (w : Path) (μ : Track) (i : ℕ) (t : ℝ) := feedbackLaw w.σ (w.x i t) (μ i t)
def generator (K b : ℝ) (w : Path) (μ : Track) (i : ℕ) (t : ℝ) :=
  infinitesimal K b w.r w.σ (w.x i t) (input w μ i t)

structure Evolves (K b : ℝ) (u : Path) (μ : Track) : Prop where
  params : Params K b
  path : u.Valid
  glue : glued μ
  cost : ∀ i, ∀ t ∈ seg, Costs u.r (μ i t)
  eqn : ∀ i, ∀ f, Probe f → Runs (u.c i) (fun t => mean (μ i t) f)
    (fun t => mean (μ i t) (generator K b u μ i t f))

theorem noise_eq (c : ℝ) : noise c = √(2*c) • point 1 0 := by
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with hi|hi <;> subst i <;> simp [noise]

theorem Slice.saturated (P : Params K b) {u : Slice} (H : u.path.Valid) :
    Evolves K b u.input (u.law K b) := by
  refine ⟨P,H.offset u.skip,u.glued_law P H,fun i _ ht => u.costs P H i ht,?_⟩
  intro i f hf
  let T := ContinuousLinearMap.fst ℝ Plane Plane
  have hm (s : ℝ) (hs : s ∈ seg) : MeasurePreserving T
      (Pair.law K b u u i s).toMeasure (u.law K b i s).toMeasure :=
    Pair.first P H H _ hs
  have h₁ (s : ℝ) (hs : s ∈ seg) := mean_preserved (hm s hs) hf.basic.cont
  have he := Pair.identity P H H i (hf.comp T)
  refine ⟨he.cont.congr (fun s hs => (h₁ s hs).symm),fun t ht => ?_⟩
  have ho (s : ℝ) (hs : s ∈ seg) : 0 < u.input.c i s := (H.offset u.skip).pos i s hs
  have hv := Ioo_subset_Icc_self ht
  have hf' : ∀ᶠ s in 𝓝 t, mean (u.law K b i s) f =
      mean (Pair.law K b u u i s) (fun p => f (T p)) :=
    Eventually.mono (Icc_mem_nhds ht.1 ht.2 : ∀ᶠ s in 𝓝 t, s ∈ seg) fun s hs => (h₁ s hs).symm
  refine ((he.deriv t ht).congr_of_eventuallyEq hf').congr_deriv ?_
  rw [one_mul]
  have hg : Continuous (generator K b u.input (u.law K b) i t f) := (gen_bound _ _ _ _ _ _ hf).cont
  rw [← mean_preserved (hm t hv) hg,mean,mean,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    rw [Pair.flux,gen,hf.comp_one,hf.comp_two]
    change D₁ f p.1 (Pair.vector K b u i t p.1)+D₂ f p.1 (noise (u.input.c i t))/2 =
      u.input.c i t * infinitesimal K b u.input.r u.input.σ (u.input.x i t)
        (Response.input u.input (u.law K b) i t) f p.1
    rw [Pair.vector,D₁_smul,noise_eq,D₂_smul,sq_sqrt (mul_nonneg two_pos.le (ho t hv).le)]
    unfold infinitesimal Response.input
    ring

theorem Path.saturated (P : Params K b) {u : Path} (H : u.Valid) :
    Evolves K b u (u.law K b) := Slice.saturated (u := ⟨u,0⟩) P H

end KineticCanards.Response
