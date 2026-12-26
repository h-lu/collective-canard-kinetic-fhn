module
public import Solution.VarianceResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The voltage lag expansion with an error bounded in the acceleration weight. -/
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

variable {v₀ v₁ W₀ : Zone ι → ℝ} {R : ι → ℝ}

variable {v₂ a₀ a₁ W₁ W₂ : Zone ι → ℝ}

open Poisson
variable {F₀ G₀ : TestFn}


def lagResidual (K b : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (p : Zone ι) :=
  lag K b X p-v₀ p*Poisson.A₁ K (env X p)-radial X p^2*
    (Poisson.C₀ K (env X p)+Poisson.C₁ K (env X p)*mass K b X 2 p)

theorem Good.lag_residual (G : Good l K b X) (v₀ : Zone ι → ℝ) :
    ∀ᶠ p in zone l,
      (evaluate X (dotEta K b X v₀ 0) (solve K Poisson.H) p+
        lagForce K b X p*evaluate X (eta K b X 0) (kH K) p+
        radial X p*nuResidual K b X (kH K) p)/dH K (env X p) =
      lagResidual K b X v₀ p := by
  filter_upwards [G.inverse regular_H 0,G.dot_mass 0] with p hp hq
  have hK := G.params.strong
  have he : evaluate X (dotEta K b X v₀ 0) (solve K Poisson.H) p =
      evaluate X (dotMix K b X 0) (solve K Poisson.H) p-
      v₀ p*(-Poisson.E K (shiftDir (solve K Poisson.H)) (env X p)) := by
    rw [evaluate,dotEta,hq,mass_zero,ref₁,dx_zero hK (regular_solve hK regular_H)
      (solve_zero hK regular_H)]
    simp only [Nat.cast_zero,zero_mul,sub_zero,one_mul,zero_add,evaluate]
  change lag K b X p = _ at hp
  simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero] at hp
  rw [he,eta_eq,mass_zero,nuResidual,lagResidual,Poisson.A₁,Poisson.C₀,Poisson.C₁]
  have hd := (dH_pos hK (env X p)).ne'
  field_simp
  unfold dH
  rw [show (env X p).1 = lift (sigma X) p from rfl]
  unfold Poisson.M kH
  rw [show evaluate X (dotMix K b X 0) (solve K Poisson.H) p = _ from
    eq_sub_of_add_eq (eq_sub_of_add_eq hp.symm)]
  unfold lagForce
  ring

theorem Accelerating.lag_expansion (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R) :
    Twin (zone l) (lift d) (lagResidual K b X v₀) (lagResidual K b Y v₁) W₀ := by
  have hK := H.close.params.strong
  have h₁ := H.derivative_loop.bounds.1.regular
    ((H.close.snd.dot_zero 0 v₁).mono fun _ h => h.toActs) (regular_solve hK regular_H) H.close.env
  have h₂ := (H.drift.mul (H.centered (regular_kH hK) H.loop.bounds.1)).trans H.square
  have h₃ := (H.close.radii.mul (H.nu_expansion (regular_kH hK))).trans H.to_small
  have hd := H.close.env.smooth (dH_smooth hK)
  have ht := H.close.env.smooth_away (dH_smooth hK).continuous (dH_pos hK)
  exact ((((h₁.add h₂).add h₃).div_bdd hd ht.1 ht.2)).congr
    (H.close.fst.lag_residual v₀) (H.close.snd.lag_residual v₁)
end KineticCanards.Response
