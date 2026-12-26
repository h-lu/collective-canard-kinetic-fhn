module
public import Solution.InducedLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A signed comparison over the past without a nonzero-distance hypothesis. -/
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


variable {y g₀ y' g₁ : Zone ι → ℝ}

theorem Moving.difference (H : Moving l X y g₀) (G : Moving l Y y' g₁)
    (hx : ∀ᶠ p in zone l, 0 < clock X p) :
    Moving l X (fun p => y p-y' p) (fun p => g₀ p-ratio X Y p*g₁ p) := by
  have hm : Along l X (fun p _ => y p) (fun p _ => g₀ p) := H.mono fun _ h _ _ => h
  have hn : Along l Y (fun p _ => y' p) (fun p _ => g₁ p) := G.mono fun _ h _ _ => h
  exact (hm.difference hn hx).eval (Nice.const 0)

theorem Strand.signed (S : Strand l K b X v₀ W R) (hy : Moving l X y g₀)
    (hf : y =O[zone l] fun _ => (1:ℝ))
    (ha : ∀ᶠ p in zone l, 1/4 ≤ a₀ p)
    (hg : (fun p => g₀ p+radial X p^2*a₀ p*y p) =O[zone l] fun p => W p*lift d p) :
    y =O[zone l] lift d := by
  let F (z : ι) : Signal ℝ := fun i t => |y (z,i,t)|
  let B (z : ι) := high (F z)
  have hb : ∀ᶠ z in l, 0 ≤ B z ∧ ∀ i, ∀ s ∈ seg, |y (z,i,s)| ≤ B z := by
    filter_upwards [(FinitePast.of_bound hf).bounded] with z hz
    obtain ⟨C,_,hC⟩ := hz
    have hh : BoundedAbove (F z) := ⟨C,hC⟩
    exact ⟨(abs_nonneg _).trans (hh.le 0 (by simp : (0:ℝ) ∈ seg)),fun _ _ h => hh.le _ h⟩
  obtain ⟨C,hc,hC⟩ := hg.exists_pos
  have hh : (fun p => y p*y p) =O[zone l] lift (fun z => |d z| *B z) := by
    refine S.drain (hy.mul hy) (FinitePast.of_bound (hf.mul_const_order hf))
      (Eventually.of_forall fun _ => mul_self_nonneg _) le_rfl
      ((isBigO_refl _ _).const_mul_left (2*C)) ?_
    filter_upwards [(initial l).eventually hb,hC.bound,here l,S.weighted.pos,ha] with p hp hq ht hw ha
    have hu : |y p| ≤ B p.1 := hp.2 _ _ ht
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos hw] at hq
    have hm := le_abs_self ((g₀ p+radial X p^2*a₀ p*y p)*y p)
    rw [abs_mul] at hm
    have hd := hm.trans (mul_le_mul hq hu (abs_nonneg _) (by positivity))
    have hv := mul_le_mul_of_nonneg_left ha (sq_nonneg (radial X p*y p))
    unfold lift at *
    linarith only [hd,hv,sq_nonneg (radial X p*y p)]
  obtain ⟨D,hD,hg⟩ := hh.exists_pos
  refine isBigO_iff.mpr ⟨D,zone_iff.mpr ?_⟩
  filter_upwards [hb,zone_iff.mp hg.bound] with z hb hg
  have hq : B z ≤ √(D*(|d z| *B z)) := by
    refine high_le (fun i t ht => ?_)
    have he := hg i t ht
    simp only [lift,Real.norm_eq_abs,← sq,abs_of_nonneg (sq_nonneg (y (z,i,t))),abs_mul,abs_abs,
      abs_of_nonneg hb.1] at he
    exact abs_le_sqrt he
  have he := sq_le_sq₀ hb.1 (sqrt_nonneg _) |>.mpr hq
  rw [sq_sqrt (mul_nonneg hD.le (mul_nonneg (abs_nonneg _) hb.1)),← mul_assoc,sq] at he
  have hi : B z ≤ D*|d z| := by
    rcases hb.1.eq_or_lt with hz|hz
    · rw [← hz]; positivity
    exact le_of_mul_le_mul_right he hz
  exact fun i t ht => (hb.2 _ _ ht).trans hi
end KineticCanards.Response
