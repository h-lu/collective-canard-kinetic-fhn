module
public import Solution.RecoveryMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The stationary comparison for the full hierarchy of mixed moments. -/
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


theorem Similar.congr {A' B' : ι → Action} (H : Similar l d A B w)
    (h : ∀ᶠ i in l, ∀ f, Nice f → A i f = A' i f)
    (g : ∀ᶠ i in l, ∀ f, Nice f → B i f = B' i f) : Similar l d A' B' w :=
  ⟨H.fst.congr h,H.snd.congr g,H.diff.congr ((h.and g).mono fun _ hi f hf =>
    congrArg₂ (· - ·) (hi.1 f hf) (hi.2 f hf))⟩

theorem Similar.neg (H : Similar l d A B w) :
    Similar l d (fun i f => -A i f) (fun i f => -B i f) w :=
  ⟨H.fst.neg,H.snd.neg,H.diff.neg.congr (Eventually.of_forall fun _ _ _ => by ring)⟩

theorem Similar.zero : Similar l d (fun _ _ => 0) (fun _ _ => 0) w :=
  ⟨OnTests.zero,OnTests.zero,by simp only [sub_zero]; exact OnTests.zero⟩

def extra (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :=
  -(lagForce K b X p*mix K b X n p (deriv f))-radial X p*mix K b X (n+1) p (deriv f)+
    n*radial X p*mix K b X (n-1) p (fun u => u*f u)-n*radial X p^2*b*mix K b X n p f

theorem extra_eq (hK : 128 ≤ K) (b : ℝ) (X : ι → Slice) (p : Zone ι) (n : ℕ) (hf : Nice f) :
    dotMix K b X n p f = L K X (eta K b X n) p f+extra K b X n p f := by
  rw [L_eta hK _ _ _ _ hf]
  unfold L extra radial dotMix
  dsimp; ring

theorem extra_centered (hK : 128 ≤ K) (b : ℝ) (X : ι → Slice) (p : Zone ι)
    (v : Zone ι → ℝ) (n : ℕ) (hf : Nice f) :
    extra K b X n p f-(dotMass K b X n p*ref K X p f+
      mass K b X n p*(v p*ref₁ K X p f)) =
    forcing K X (eta K b X n) (dotEta K b X v n) p f := by
  rw [forcing,dotEta,extra_eq hK _ _ _ _ hf]
  ring

theorem Strand.r_square (S : Strand l K b X v₀ W R) :
    (fun p => radial X p^2) =O[zone l] W :=
  IsBigO.by_pos (S.floor.mono fun _ h => ⟨sq_nonneg _,h⟩)

theorem Strand.weight_size (S : Strand l K b X v₀ W R) : W =O[zone l] Response.wide X W :=
  IsBigO.by_pos ((S.weighted.pos.and S.good.radial_pos).mono fun _ h =>
    ⟨h.1.le,le_add_of_nonneg_left h.2.le⟩)

theorem Strand.budget (S : Strand l K b X v₀ W R) : budgetRate X W =O[zone l] W := by
  have hh := S.good.radial_bound.mul_const_order (isBigO_refl W (zone l))
  exact (S.r_square.add hh).congr (fun _ => by unfold budgetRate Response.wide; ring) fun _ => rfl

namespace Parallel
variable (H : Parallel l K b X Y d v₀ v₁ W R)
include H

theorem wide_force : Twin (zone l) (lift d) (lagForce K b X) (lagForce K b Y) (Response.wide X W) :=
  H.close.amplitudes.times H.lag_wide

theorem eps : Twin (zone l) (lift d) (fun p => radial X p^2) (fun p => radial Y p^2) W :=
  (H.close.radii.pow 2).trans H.left.r_square

theorem extra_bound (n : ℕ) : Similar (zone l) (lift d)
    (extra K b X n) (extra K b Y n) (Response.wide X W) := by
  have hr := H.close.radii.trans H.left.root_order
  have hs := H.eps.trans H.left.weight_size
  exact (((((H.mix n).slope.mul H.wide_force).neg.sub ((H.mix (n+1)).slope.mul hr)).add
    ((H.mix (n-1)).coord.mul (hr.const_mul n))).sub
    ((H.mix n).mul ((hs.const_mul n).mul_const b)))

theorem dot_mass (n : ℕ) : Twin (zone l) (lift d)
    (dotMass K b X n) (dotMass K b Y n) (radial X) := by
  have hr := H.close.radii
  have hs := (hr.pow 2).trans (show (fun p => radial X p^2) =O[zone l] radial X by
    simpa only [sq] using H.close.fst.radial_bound.mul_const_order (isBigO_refl (radial X) (zone l)))
  have hg := (hr.const_mul n).mul_bdd ((H.mix (n-1)).eval Nice.coord)
  exact (hg.sub (((hs.const_mul n).mul_const b).mul_bdd (H.mass n))).congr
    ((H.close.fst.dot_mass n).mono fun _ h => h.symm) ((H.close.snd.dot_mass n).mono fun _ h => h.symm)

theorem wide_hierarchy (n : ℕ) :
    Similar (zone l) (lift d) (Response.eta K b X n) (Response.eta K b Y n) (Response.wide X W) ∧
    Similar (zone l) (lift d) (dotEta K b X v₀ n) (dotEta K b Y v₁ n) (Response.wide X W) := by
  have hc := H.close
  have hK := hc.params.strong
  have ht := (hc.reference.mul ((H.dot_mass n).trans H.left.root_order)).add
    ((hc.reference₁.mul H.speed_wide).times (H.mass n))
  exact (hc.fst.balanced H.left.travel n).pair (hc.snd.balanced H.right.travel n) hc
    H.left.wide H.weighted (((H.extra_bound n).sub ht).congr
      (Eventually.of_forall fun _ _ hf => extra_centered hK _ _ _ _ _ hf)
      (Eventually.of_forall fun _ _ hf => extra_centered hK _ _ _ _ _ hf))

theorem wide_derivative (n : ℕ) :
    Similar (zone l) (lift d) (dotMix K b X n) (dotMix K b Y n) (Response.wide X W) := by
  have hK := H.close.params.strong
  have hh := H.close.generator (H.wide_hierarchy n).1
    ((H.close.snd.eta_mass n).mono fun _ h => h.toActs)
  exact (hh.add (H.extra_bound n)).congr
    (Eventually.of_forall fun _ _ hf => (extra_eq hK _ _ _ _ hf).symm)
    (Eventually.of_forall fun _ _ hf => (extra_eq hK _ _ _ _ hf).symm)

end Parallel
end KineticCanards.Response
