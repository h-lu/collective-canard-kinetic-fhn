module
public import Solution.FrozenUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Composing moment bounds with scalar tests and differencing on a coupling. -/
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

open Tests
variable {φ : ι → ℝ → ℝ}

namespace Scale

theorem factor (H : Scale l Y X (fun _ => 1)) (G : Scale l Y Z d) :
    Scale l Y (fun i z => X i z*Z i z) d := by simpa using H.mul G
theorem coef (H : Scale l Y X w) (hd : d =O[l] fun _ => (1:ℝ)) :
    Scale l Y (fun i z => d i*X i z) w := by simpa using H.left hd

theorem eval (H : Scale l Y X (fun _ => 1)) (hf : InBox l φ) :
    Scale l Y (fun i z => φ i (X i z)) (fun _ => 1) := by
  obtain ⟨s,hs,he⟩ := hf
  obtain ⟨m,C,hc,hh⟩ := Bundle.poly hs
  have hg := (((Scale.scalar H.full (isBigO_const_one ℝ 1 l)).add H.abs).bpow m).const_mul C
  refine hg.mono ?_ ?_
  · filter_upwards [he,H.regular] with i hi hh
    exact hh.comp (hs.nice hi).moderate
  exact he.mono fun i hi z => (hh ⟨_,hi⟩ _).trans (le_abs_self _)

theorem bundled (H : Scale l Y X (fun _ => 1)) (hf : Bundle φ) :
    Scale l Y (fun i z => φ i (X i z)) (fun _ => 1) :=
  H.eval ⟨_,hf.range,Eventually.of_forall fun i => ⟨i,rfl⟩⟩

theorem change (H : Scale l Y X (fun _ => 1)) (G : Scale l Y Z (fun _ => 1))
    (hd : Scale l Y (fun i z => X i z-Z i z) d) (hf : InBox l φ) :
    Scale l Y (fun i z => φ i (X i z)-φ i (Z i z)) d := by
  obtain ⟨s,hs,he⟩ := hf
  obtain ⟨m,C,hc,hh⟩ := (Bundle.slope hs).poly
  have hg := ((((Scale.scalar H.full (isBigO_const_one ℝ 1 l)).add
    (G.abs.add (H.sub G).abs)).bpow m).const_mul C).factor hd
  refine hg.mono ?_ ?_
  · filter_upwards [he,H.regular,G.regular] with i hi hu hv
    exact (hu.comp (hs.nice hi).moderate).sub (hv.comp (hs.nice hi).moderate)
  filter_upwards [he] with i hi
  intro z
  have ha : ∀ u, |u| ≤ |X i z-Z i z| → |deriv (φ i) (Z i z+u)| ≤
      C*(1+(|Z i z|+|X i z-Z i z|))^m := by
    intro u hu
    exact (hh ⟨_,hi⟩ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
        ((abs_add_le ..).trans (add_le_add le_rfl hu))) _) hc.le)
  have hx := scalar_one ((hs.nice hi).smooth.differentiable (by simp)) ha
  rw [add_sub_cancel] at hx
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ C*(1+(|Z i z|+|X i z-Z i z|))^m)]
  exact hx

theorem regular_test {F₀ : (ℝ × ℝ) × ℝ → ℝ} {p : ι → ℝ × ℝ}
    (H : Scale l Y X (fun _ => 1)) (hf : Poisson.Regular F₀)
    (hp : p =O[l] fun _ => (1:ℝ)) :
    Scale l Y (fun i z => F₀ (p i,X i z)) (fun _ => 1) :=
  H.eval (inBox_regular hf hp)

theorem regular_diff {F₀ : (ℝ × ℝ) × ℝ → ℝ} {p q : ι → ℝ × ℝ}
    (H : Scale l Y X (fun _ => 1)) (G : Scale l Y Z (fun _ => 1))
    (hd : Scale l Y (fun i z => X i z-Z i z) d) (hf : Poisson.Regular F₀)
    (hp : Twin l d p q (fun _ => 1)) :
    Scale l Y (fun i z => F₀ (p i,X i z)-F₀ (q i,Z i z)) d := by
  obtain ⟨ξ,hξ,he⟩ := regular_change hf hp
  have hu := H.change G hd (inBox_regular hf hp.fst)
  have hv := (Scale.scalar H.full (isBigO_refl d l)).times (G.eval hξ)
  refine (hu.add hv).congr ?_
  filter_upwards [he] with i hi
  exact fun z => by rw [← hi]; ring

end Scale
end KineticCanards.Response
