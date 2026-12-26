module
public import Solution.ParameterTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moment rules for a time-dependent nonlinear observation in a physical clock. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open scoped ENNReal
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {μ : ProbabilityMeasure E} {ν : ι → ProbabilityMeasure E} {f g : E → ℝ} {B : ℝ}

variable {Y : ι → ProbabilityMeasure E} {X Z : ι → E → ℝ} {d e a w : ι → ℝ}

variable [NormedSpace ℝ E] {P : ℝ → ProbabilityMeasure E}
variable {A B : ℝ → E → ℝ} {L : E →L[ℝ] ℝ} {s : ℝ}


omit [NormedSpace ℝ E] in
theorem Near.pow (H : Near l Y X f) (n : ℕ) :
    Near l Y (fun i z => X i z^n) (fun z => f z^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Near.stable (Scale.scalar H.bound.full (isBigO_refl ..))
  | succ n ih => simp only [pow_succ]; exact ih.mul H

section
omit [MeasurableSpace E] [BorelSpace E]

theorem Probe.pow_one (hf : Probe f) (n : ℕ) (p v : E) :
    D₁ (fun p => f p^(n+1)) p v = ((n:ℝ)+1)*f p^n*D₁ f p v := by
  apply once (hf.pow _).smooth
  simpa using! (hf.along p v 0).pow (n+1)

theorem Probe.pow_two (hf : Probe f) (n : ℕ) (p v : E) :
    D₂ (fun p => f p^(n+2)) p v =
      ((n:ℝ)+2)*(((n:ℝ)+1)*f p^n*(D₁ f p v)^2+f p^(n+1)*D₂ f p v) := by
  apply twice (hf.pow _).smooth
  simp only [hf.pow_one]
  have hh := ((hf.along p v 0).pow (n+1)).const_mul (↑(n+1:ℕ)+1:ℝ)
  refine (hh.mul (hf.along₂ p v 0)).congr_deriv ?_
  simp; ring

theorem Probe.pow_gen (hf : Probe f) (n : ℕ) (p v a : E)
    {c i j w : ℝ} (hc : 0 < c)
    (he : gen f p v a+w = c*i) (hg : D₁ f p a = √c*j) :
    gen (fun p => f p^(n+2)) p v a+((↑(n+1:ℕ):ℝ)+1)*f p^(n+1)*w =
      c*momentRate n (f p) i j := by
  rw [gen,hf.pow_one,hf.pow_two,hg,mul_pow,sq_sqrt hc.le]
  rw [gen] at he
  rw [momentRate,source,show w = c*i-(D₁ f p v+D₂ f p a/2) by linarith]
  push_cast; ring

end

structure Motion (P : ℝ → ProbabilityMeasure E) (D : ℝ → E → E) (J : ℝ → E)
    extends Curve P where
  drift : ∀ t ∈ middle, Moderate (D t)
  deriv : ∀ t ∈ middle, ∀ f, Probe f → HasDerivAt (fun s => mean (P s) f)
    (mean (P t) (fun z => gen f z (D t z) (J t))) t

variable {D : ℝ → E → E} {J : ℝ → E} {c : ℝ → ℝ} {I Q : ℝ → E → ℝ}

structure Travels (P : ℝ → ProbabilityMeasure E) (A B : ℝ → E → ℝ) : Prop where
  test : ∀ t, Probe (A t)
  near : ∀ t ∈ seg, Near (𝓝[seg] t) P A (A t)
  dot : ∀ t ∈ middle, Tangent P A t (B t)

theorem Travels.sub {A' B' : ℝ → E → ℝ} (H : Travels P A B) (G : Travels P A' B') :
    Travels P (fun t z => A t z-A' t z) (fun t z => B t z-B' t z) :=
  ⟨fun _ => (H.test _).sub (G.test _),fun _ h => (H.near _ h).sub (G.near _ h),
    fun _ h => (H.dot _ h).sub (G.dot _ h)⟩

theorem Motion.moments (H : Motion P D J) (hA : Travels P A B)
    (hc : ∀ t ∈ middle, 0 < c t)
    (he : ∀ t ∈ middle, ∀ z, gen (A t) z (D t z) (J t)+B t z = c t*I t z)
    (hg : ∀ t ∈ middle, ∀ z, D₁ (A t) z (J t) = √(c t)*Q t z) (n : ℕ) :
    Runs c (fun t => mean (P t) (fun z => A t z^(n+2)))
      (fun t => mean (P t) (fun z => momentRate n (A t z) (I t z) (Q t z))) := by
  constructor
  · exact fun t ht => ((hA.near t ht).pow _).avg (H.tends ht le_rfl ((hA.test t).pow _))
  intro t ht
  have hf := (hA.test t).pow (n+2)
  have hh := (hA.dot t ht).power (hA.test t) (n+1)
  refine (hh.deriv H.toCurve ht (H.deriv t ht _ hf)).congr_deriv ?_
  have hm : Moderate (fun z => gen (fun z => A t z^(n+2)) z (D t z) (J t)) := by
    simp only [gen,div_eq_mul_inv]
    exact (hf.lift₁ Moderate.identity (H.drift t ht)).add
      ((hf.lift₂ Moderate.identity (Moderate.const (J t))).mul (Moderate.const _))
  erw [← (H.full t (Ioo_subset_Icc_self ht)).add hm hh.probe.basic,← mean_mul]
  exact mean_congr _ fun z => (hA.test t).pow_gen n _ _ _ (hc t ht) (he t ht z) (hg t ht z)
end KineticCanards.Response
