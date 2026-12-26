module
public import Solution.FrozenGaussian
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Differentiating frozen expectations to arbitrary order. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

open ContinuousLinearMap (toSpanSingletonLIE)

theorem smooth_step {f g h : Base → ℝ} {n : ℕ}
    (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h)
    (h₁ : ∀ p : Base, HasDerivAt (fun r => f (r,p.2)) (g p) p.1)
    (h₂ : ∀ p : Base, HasDerivAt (fun r => f (p.1,r)) (h p) p.2) :
    ContDiff ℝ ((n : ℕ∞ω)+1) f := by
  let T := toSpanSingletonLIE ℝ ℝ
  let L := fun p => (T (g p)).coprod (T (h p))
  have ht : ContDiff ℝ n T := T.toContinuousLinearEquiv.contDiff
  have hl : ContDiff ℝ n L :=
    ((ht.comp hg).clm_comp (contDiff_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    ((ht.comp hh).clm_comp (contDiff_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))
  have hd (p : Base) : HasFDerivAt f (L p) p :=
    (hasStrictFDerivAt_uncurry_coprod (f := fun a b => f (a,b)) (u := p)
      (f₁ := fun a b => T (g (a,b))) (f₂ := fun a b => T (h (a,b)))
      (Eventually.of_forall fun v => (h₁ v).hasFDerivAt)
      (Eventually.of_forall fun v => (h₂ v).hasFDerivAt)
      (ht.comp hg).continuous.continuousAt (ht.comp hh).continuous.continuousAt).hasFDerivAt
  rw [contDiff_succ_iff_fderiv,show fderiv ℝ f = L from funext fun p => (hd p).fderiv]
  exact ⟨fun p => (hd p).differentiableAt,by simp,hl⟩

theorem raw_cont (hK : 128 ≤ K) (h : Regular F) (s : Set ℝ) : Continuous (raw K s F) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨m,hi,hm⟩ := major_all hK h.growth (isCompact_closedBall p 1)
  refine continuousAt_of_dominated (F := weight K F) (μ := volume.restrict s)
    (Eventually.of_forall fun _ => (weight_cont hK h _).aestronglyMeasurable)
    ?_ hi.integrableOn ?_
  · exact eventually_of_mem (Metric.closedBall_mem_nhds _ one_pos) fun _ hp =>
      ae_of_all _ (hm _ hp)
  exact ae_of_all _ fun u =>
    ((h.smooth.continuous.mul (ρ_smooth hK).continuous).comp
      (continuous_id.prodMk (continuous_const (y := u)))).continuousAt

theorem raw_smooth (hK : 128 ≤ K) (h : Regular F) (s : Set ℝ) : ContDiff ℝ ∞ (raw K s F) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => simpa using raw_cont hK h s
  | succ n ih =>
    rw [Nat.cast_succ]
    refine smooth_step (ih (regular_adjust hK h (1,0))) (ih (regular_adjust hK h (0,1))) ?_ ?_
    · exact fun p => raw_deriv hK h s (p := fun t => (t,p.2))
        (fun r => (hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)) _
    · exact fun p => raw_deriv hK h s (p := fun t => (p.1,t))
        (fun r => (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)) _

def Z (K : ℝ) := Tilt.centered K 0
def E (K : ℝ) (F : TestFn) (p : Base) := raw K univ F p/Z K p
def center (K : ℝ) (F : TestFn) (y : Point) := F y - E K F y.1

theorem Z_pos (hK : 128 ≤ K) (p : Base) : 0 < Z K p := Tilt.centered_pos hK p

theorem Z_eq (K : ℝ) (p : Base) : Z K p = ∫ t, ρ K (p,t) := by
  simp [Z,Tilt.centered,Tilt.moment,Tilt.term,ρ,potential,Tilt.density]

theorem ρ_integrable (hK : 128 ≤ K) (p : Base) : Integrable (fun t => ρ K (p,t)) :=
  Tilt.integrable_density hK (p,Tilt.center K p)

theorem E_smooth (hK : 128 ≤ K) (h : Regular F) : ContDiff ℝ ∞ (E K F) :=
  (raw_smooth hK h univ).div (Tilt.centered_smooth hK 0) fun p => (Z_pos hK p).ne'

theorem regular_center (hK : 128 ≤ K) (h : Regular F) : Regular (center K F) :=
  h.sub (regular_param (E_smooth hK h))

def Vanishes (K : ℝ) (F : TestFn) : Prop := ∀ p, raw K univ F p = 0

theorem center_zero (hK : 128 ≤ K) (h : Regular F) : Vanishes K (center K F) := by
  intro p
  have hi := (ρ_integrable hK p).const_mul (E K F p)
  simp only [raw,Measure.restrict_univ,weight,center,sub_mul]
  have hf : Integrable (fun t => F (p,t)*ρ K (p,t)) := integrable hK h p
  rw [integral_sub hf hi,integral_const_mul,← Z_eq,E,raw,Measure.restrict_univ]
  rw [div_mul_cancel₀ _ (Z_pos hK p).ne']
  exact sub_self _

end KineticCanards.Poisson
