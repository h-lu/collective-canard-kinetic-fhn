module
public import Solution.PairControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Coherence under deletion or repetition of equal inputs in the past. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Mesh
variable {X Y : ι → Slice} {d e : ι → ℝ} {i : ℕ}


theorem equal_marginals {μ : ProbabilityMeasure Duo} {a b : ProbabilityMeasure Plane}
    (h : Full μ) (h₁ : MeasurePreserving Prod.fst μ.toMeasure a.toMeasure)
    (h₂ : MeasurePreserving Prod.snd μ.toMeasure b.toMeasure) (hr : 0 < r)
    (hu : mean μ (fun z => gapU z^2) = 0) (hv : mean μ (fun z => gapV r z^2) = 0) : a = b := by
  have aux (L : Duo →L[ℝ] ℝ) (hl : mean μ (fun z => L z^2) = 0) :
      ∀ᵐ z ∂μ.toMeasure, L z^2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (L z))
      (h.val ((Probe.linear_bound L).pow 2))).mp hl
  apply ProbabilityMeasure.toMeasure_injective
  rw [← h₁.map_eq,← h₂.map_eq]
  apply Measure.map_congr
  filter_upwards [aux _ hu,aux _ hv] with z hx hy
  have hx : U z.1 = U z.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hy : V z.1 = V z.2 := sub_eq_zero.mp
    ((mul_eq_zero.mp (sq_eq_zero_iff.mp hy)).resolve_left (by positivity : r/8 ≠ 0))
  ext i
  rcases (show i = 0 ∨ i = 1 by omega) with hi|hi
  · subst i; exact hx
  subst i; exact hy

theorem Close.identical (H : Close l K b X Y d) :
    ∀ᶠ y in l, d y = 0 → ∀ i, ∀ s ∈ seg, (X y).law K b i s = (Y y).law K b i s := by
  have hh : ∀ᶠ p in zone l, lift d p = 0 → marginal K b X p = marginal K b Y p := by
    filter_upwards [H.first,H.second,H.full,(initial l).eventually H.fst.positive,
      H.voltage.sq.eq_zero_imp,H.recovery.sq.eq_zero_imp] with p h₁ h₂ h₃ hr hu hv
    intro hd
    have he : lift d p^2 = 0 := by rw [hd]; norm_num
    exact equal_marginals h₃ h₁ h₂ hr (hu he) (hv he)
  exact (zone_iff.mp hh).mono fun _ h he i s hs => h i s hs he

theorem Good.agree (H : Good l K b X) (G : Good l K b Y)
    (hr : root X =ᶠ[l] root Y) (hs : sigma X =ᶠ[l] sigma Y)
    (hc : clock X =ᶠ[zone l] clock Y) (hx : stateX X =ᶠ[zone l] stateX Y) :
    ∀ᶠ y in l, ∀ i, ∀ s ∈ seg, (X y).law K b i s = (Y y).law K b i s := by
  have he : Close l K b X Y (fun _ => 0) := by
    refine ⟨H,G,hr,IsBigO.by_abs ?_,IsBigO.by_abs ?_,IsBigO.by_abs ?_⟩
    · exact hs.mono fun _ h => by simp [h]
    · exact hx.mono fun _ h => by simp [h,lift]
    filter_upwards [hc,H.pos] with p hp hq
    simp [ratio,← hp,div_self hq.ne',lift]
  exact he.identical.mono fun _ h => h rfl

end KineticCanards.Response
