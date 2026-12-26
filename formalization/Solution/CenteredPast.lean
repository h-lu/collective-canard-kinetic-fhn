module
public import Solution.MeanCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Zero means on the entire past follow from the dissipative two-dimensional moment system. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable {w : Path} {μ : Track} {i : ℕ}


def Centered (μ : Track) := ∀ i, ∀ t ∈ seg, mean (μ i t) U = 0 ∧ mean (μ i t) V = 0

theorem Evolves.centered (H : Evolves K b w μ) (h : Uncut w μ) (hr : 0 < w.r)
    (hl : Long w.c) : Centered μ := by
  have hb := H.params.coupling
  have hp : 0 < b := by linarith [hb.1]
  have ha : w.r^2*b ≤ 1 :=
    (mul_le_of_le_one_left hp.le (pow_le_one₀ hr.le H.path.small.2)).trans hb.2
  have h₁ : Piecewise (energy μ) := fun i =>
    ((H.first h i).cont.pow 2).add ((H.second i).cont.pow 2)
  have h₂ : glued (energy μ) := fun i => by simp only [energy,A₀,A₁,H.glue i]
  have he (i : ℕ) (t : ℝ) (ht : t ∈ middle) (_ : 0 < energy μ i t) :
      ∃ v, HasDerivAt (energy μ i) (w.c i t*v) t ∧ v ≤ -(w.r^2*b)*(energy μ i t-0) := by
    refine ⟨-2*(K-1+w.x i t^2)*A₀ μ i t^2-2*w.r^2*b*A₁ μ i t^2,?_,?_⟩
    · refine ((((H.first h i).deriv t ht).pow 2).add
        (((H.second i).deriv t ht).pow 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      ring
    have hg : w.r^2*b ≤ 2*(K-1+w.x i t^2) := by linarith [H.params.strong,sq_nonneg (w.x i t)]
    unfold energy
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (A₀ μ i t)),
      mul_nonneg (mul_pos (sq_pos_of_pos hr) hp).le (sq_nonneg (A₁ μ i t))]
  intro i t ht
  have hz := past_barrier hl h₁ h₂ (H.energy_bound hr) (mul_pos (sq_pos_of_pos hr) hp) he i ht
  change A₀ μ i t = 0 ∧ A₁ μ i t = 0
  unfold energy at hz
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (A₁ μ i t)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (A₀ μ i t)])⟩

theorem Path.centered_small (B : ℝ) (P : Params K b) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ w : Path, w.Valid → w.σ = σ → 0 < w.r → Long w.c →
      (∀ i, ∀ s ∈ seg, |w.x i s| ≤ B) →
      Evolves K b w (w.law K b) ∧ Uncut w (w.law K b) ∧ Centered (w.law K b) := by
  filter_upwards [uncut_small B] with σ hσ
  intro u hu he hr hl h
  have H := Path.saturated P hu
  subst σ
  have hc : Uncut u (u.law K b) := fun i s hs => hσ _ (h _ _ hs) _ _ (H.cost _ _ hs)
  exact ⟨H,hc,H.centered hc hr hl⟩

end KineticCanards.Response
