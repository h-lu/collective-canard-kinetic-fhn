module
public import Solution.MeasureCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Differentiation of regular frozen observables along the voltage parameter. -/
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

variable {F₀ : ((ℝ × ℝ) × ℝ) → ℝ} {a₀ : ℝ → ℝ} {L₀ : Filter ℝ}


theorem scale_shift (hf : Poisson.Regular F₀) (σ x : ℝ) :
    ∃ n : ℕ, ∃ C > 0, ∀ y, |y-x| ≤ 1 → ∀ u,
      |F₀ ((σ,y),u)-F₀ ((σ,x),u)-(y-x)*Poisson.shiftDir F₀ ((σ,x),u)| ≤
        C*(1+|u|)^n*(y-x)^2 := by
  obtain ⟨n,C,hc,hb⟩ := hf.shift.shift.growth _
    (isCompact_singleton (x := σ) |>.prod (isCompact_Icc (a := x-1) (b := x+1)))
  refine ⟨n,C,hc,fun y hy u => ?_⟩
  have hd : deriv (fun z => F₀ ((σ,z),u)) = fun z => Poisson.shiftDir F₀ ((σ,z),u) :=
    funext fun z => (Poisson.shift_deriv hf _ _ _).deriv
  have hs : ContDiff ℝ ∞ (fun z => F₀ ((σ,z),u)) :=
    hf.smooth.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have hh := Tests.scalar_two hs (by positivity : 0 ≤ C*(1+|u|)^n)
    (u := x) (h := y-x) (fun z hz => by
      rw [hd,(Poisson.shift_deriv hf.shift _ _ _).deriv]
      have hm := abs_le.mp (hz.trans hy)
      exact hb (σ,x+z) ⟨rfl,by constructor <;> linarith⟩ _)
  rwa [hd,add_sub_cancel,sq_abs] at hh

theorem Curve.near (H : Curve P) (hs : s ∈ seg) (hl : L₀ ≤ 𝓝[seg] s) (L : E →L[ℝ] ℝ)
    (hf : Poisson.Regular F₀) (σ : ℝ) (ha : Tendsto a₀ L₀ (𝓝 (a₀ s))) :
    Near L₀ P (fun t z => F₀ ((σ,a₀ t),L z)) (fun z => F₀ ((σ,a₀ s),L z)) := by
  have h := H.scale hs hl (Probe.linear L)
  have ht := (Twin.const σ).pair (Twin.one (ha.isBigO_one _) (isBigO_const_one ℝ (a₀ s) L₀)
    (isBigO_refl (fun t => a₀ t-a₀ s) _))
  refine ⟨h.regular_test hf ht.fst,?_⟩
  exact ⟨_,by simpa using ha.sub_const (a₀ s),
    h.regular_diff h (by simp only [sub_self]; exact Scale.scalar h.full (isBigO_zero ..)) hf ht⟩

theorem Curve.tangent (H : Curve P) (hs : s ∈ middle) (L : E →L[ℝ] ℝ)
    (hf : Poisson.Regular F₀) (σ : ℝ) (ha : HasDerivAt a₀ x s) :
    Tangent P (fun t z => F₀ ((σ,a₀ t),L z)) s (fun z => x*Poisson.shiftDir F₀ ((σ,a₀ s),L z)) := by
  have hg := Ioo_subset_Icc_self hs
  have ht := punctured hs
  have h := H.scale hg ht (Probe.linear L)
  have hv := ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
  have hn := H.near hg ht L hf σ hv
  have hf' := (nice_regular hf.shift (σ,a₀ s)).probe.comp L
  have hd := hasDerivAt_iff_tendsto_slope.mp ha
  have hi := (Near.scalar h.full hd).mul (Near.stable (H.scale hg ht hf'))
  refine ⟨(Probe.const _).mul hf',hn,?_⟩
  let d (t : ℝ) := a₀ t-a₀ s
  let e (t : ℝ) (z : E) := F₀ ((σ,a₀ t),L z)-F₀ ((σ,a₀ s),L z)-
    d t*Poisson.shiftDir F₀ ((σ,a₀ s),L z)
  obtain ⟨n,C,hc,hb⟩ := scale_shift hf σ (a₀ s)
  have hu : Tendsto d (𝓝[≠] s) (𝓝 0) := by simpa using hv.sub_const (a₀ s)
  have hq : Scale (𝓝[≠] s) P e (fun t => d t^2) := by
    have hu' := (((Scale.scalar h.full (isBigO_const_one ℝ 1 _)).add h.abs).bpow n).const_mul C
    refine (hu'.factor (Scale.scalar h.full (isBigO_refl ..))).mono
      (Eventually.of_forall fun t => (((nice_regular hf (σ,a₀ t)).probe.comp L).basic.sub
        ((nice_regular hf (σ,a₀ s)).probe.comp L).basic).sub ((Moderate.const _).mul hf'.basic)) ?_
    filter_upwards [hu.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with t ht'
    exact fun z => (hb _ ht'.le _).trans (le_abs_self _)
  have he : Vanish (𝓝[≠] s) P (fun t z => e t z/(t-s)) := by
    refine ⟨fun t => d t*slope a₀ s t,by simpa using hu.mul hd,?_⟩
    have hz : ∀ᶠ t in 𝓝[≠] s, t-s ≠ 0 := Eventually.mono self_mem_nhdsWithin fun _ h => sub_ne_zero.mpr h
    apply Scale.divide _ hz
    refine hq.trans ((isBigO_refl ..).congr' .rfl ?_)
    filter_upwards [hz] with t ht'
    rw [slope_def_field]
    unfold d
    field_simp
  exact (Near.add hi (show Near (𝓝[≠] s) P _ (fun _ => 0) from
    ⟨he.bound,by simpa only [sub_zero] using he⟩)).congr
    (Eventually.of_forall fun t z => by simp only [slope_def_field,e,d]; ring) (fun _ => add_zero _)
end KineticCanards.Response
