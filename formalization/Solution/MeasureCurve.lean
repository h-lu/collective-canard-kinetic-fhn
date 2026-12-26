module
public import Solution.MovingTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weak differentiation against moving tests with convergence in all moment orders. -/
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


structure Curve (P : ℝ → ProbabilityMeasure E) : Prop where
  full : ∀ t ∈ seg, Full (P t)
  cont : ∀ f, Probe f → ContinuousOn (fun t => mean (P t) f) seg

variable {L₀ : Filter ℝ}
omit [BorelSpace E] in
theorem Curve.tends (H : Curve P) (hs : s ∈ seg) (hl : L₀ ≤ 𝓝[seg] s) (hf : Probe f) :
    Tendsto (fun t => mean (P t) f) L₀ (𝓝 (mean (P s) f)) :=
  (H.cont f hf s hs).tendsto.mono_left hl

theorem Curve.scale (H : Curve P) (hs : s ∈ seg) (hl : L₀ ≤ 𝓝[seg] s) (hf : Probe f) :
    Scale L₀ P (fun _ => f) (fun _ => 1) := by
  apply Scale.of_even ((mem_of_superset (hl self_mem_nhdsWithin)
    (fun t ht => H.full t ht)) : ∀ᶠ t in L₀, Full (P t)) (Eventually.of_forall fun _ => hf.basic)
  intro n
  simp only [one_pow]
  exact (H.tends hs hl (hf.pow _)).isBigO_one _

theorem punctured (hs : s ∈ middle) : 𝓝[≠] s ≤ 𝓝[seg] s := by
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)]
  exact nhdsWithin_le_nhds

structure Tangent (P : ℝ → ProbabilityMeasure E) (A : ℝ → E → ℝ) (s : ℝ) (f : E → ℝ) : Prop where
  probe : Probe f
  near : Near (𝓝[≠] s) P A (A s)
  rate : Near (𝓝[≠] s) P (fun t z => (A t z-A s z)/(t-s)) f

namespace Tangent

theorem stable (H : Curve P) (hs : s ∈ middle) (hf : Probe f) :
    Tangent P (fun _ => f) s (fun _ => 0) := by
  have h {g : E → ℝ} (hg : Probe g) := H.scale (Ioo_subset_Icc_self hs) (punctured hs) hg
  exact ⟨Probe.const _,Near.stable (h hf),by
    simp only [sub_self,zero_div]; exact Near.stable (h (Probe.const _))⟩

theorem sub (H : Tangent P A s f) (G : Tangent P B s g) :
    Tangent P (fun t z => A t z-B t z) s (fun z => f z-g z) :=
  ⟨H.probe.sub G.probe,H.near.sub G.near,(H.rate.sub G.rate).congr
    (Eventually.of_forall fun _ _ => by ring) (fun _ => rfl)⟩

theorem mul (H : Tangent P A s f) (G : Tangent P B s g) (ha : Probe (A s)) (hb : Probe (B s)) :
    Tangent P (fun t z => A t z*B t z) s (fun z => f z*B s z+A s z*g z) := by
  have ht := (H.rate.mul G.near).add ((Near.stable H.near.base).mul G.rate)
  refine ⟨?_,H.near.mul G.near,ht.congr (Eventually.of_forall fun _ _ => by ring) (fun _ => rfl)⟩
  simpa only [neg_one_mul,sub_neg_eq_add] using
    (H.probe.mul hb).sub ((Probe.const (-1)).mul (ha.mul G.probe))

theorem power (H : Tangent P A s f) (ha : Probe (A s)) (n : ℕ) :
    Tangent P (fun t z => A t z^(n+1)) s (fun z => ((n:ℝ)+1)*A s z^n*f z) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hh := ih.mul H (ha.pow _) ha
    rw [show (fun z => ((↑(n+1:ℕ):ℝ)+1)*A s z^(n+1)*f z) =
        (fun z => ((n:ℝ)+1)*A s z^n*f z*A s z+A s z^(n+1)*f z) by
      funext z; push_cast; ring]
    simp only [pow_succ _ (n+1)]
    exact hh

theorem deriv (H : Tangent P A s f) (G : Curve P) (hs : s ∈ middle)
    (hd : HasDerivAt (fun t => mean (P t) (A s)) x s) :
    HasDerivAt (fun t => mean (P t) (A t)) (x+mean (P s) f) s := by
  have hh := H.rate.avg (G.tends (Ioo_subset_Icc_self hs) (punctured hs) H.probe)
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  apply (hd.add hh).congr'
  filter_upwards [H.near.bound.full,H.near.bound.regular,H.near.base.regular] with t ht ha hb
  simp only [slope_def_field,mean_div,ht.sub ha hb]
  ring

end Tangent
end KineticCanards.Response
