module
public import Solution.InnerTemperature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Replacing the varying coefficients by their values at the upward crossing. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}

variable {X Y : ι → Tape}

namespace Core
open Speed.Seam
variable {a a' c : ℝ} {D u v : ι → ℝ}


def level (X : ι → Tape) (i : ι × ℕ) := ((X i.1).σ, (0:ℝ))
def retained (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  r i.1^2*P.planarNext (level X i)-(X i.1).σ^2*P.solv (level X i) (crossing P ρ r X i)

theorem height_bound (S : Zoom l R r h) (ha : Band a) :
    height R =O[near l a] fun _ => (1:ℝ) := by
  refine (IsBigO.by_pos ?_).trans (bB S.bounded a)
  filter_upwards [(near_fst l a).eventually S.nonneg,mem l a] with p hp ht
  exact ⟨mul_nonneg hp (sub_nonneg.mpr ht.2.le),mul_le_of_le_one_right hp
    (sub_le_self _ (ha.mem ht).1.le)⟩

def solvGap (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (j : Stage) (p : Spot ι) :=
  scan j (next P ρ r X) p-P.solv (level X p.1) (crossing P ρ r X p.1)
def planGap (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (j : Stage) (p : Spot ι) :=
  P.planarNext (scan j (pointAt P ρ r X) p)-P.planarNext (level X p.1)

theorem switch_smooth {F : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => F ((p.1.1,p.2),p.1.2)) :=
  hf.comp (show ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((p.1.1,p.2),p.1.2)) by fun_prop)

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H

theorem plan (j : Stage) (ha : Band a) :
    Twin (near l a) (base d) (planGap P ρ r X j) (planGap P ρ r Y j) (height R) :=
  increment_zero P.next_smooth (H.noise.comp (near_fst l a)) (inner_z H.toCompared j ha).toTwin
    (height_bound H.left.zoom ha)

theorem solve (hj : j.rising = true) (ha : Band a) :
    Twin (near l a) (base d) (solvGap P ρ r X j) (solvGap P ρ r Y j) (height R) := by
  have hf : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => P.solv (p.1.1,p.2) p.1.2) :=
    switch_smooth (solv_smooth P)
  have hz := (inner_z H.toCompared j ha).toTwin
  have hh := height_bound H.left.zoom ha
  have hc := H.crossing.comp (near_rows l a)
  have hx := increment_zero hf ((H.noise.comp (near_fst l a)).pair hc) hz hh
  have hu := increment_at (solv_smooth P) (H.pt j ha) hc
    (u := scan j (temp P ρ r X)) (v := scan j (temp P ρ r Y))
    (near_t H.toCompared hj ha) hh
  refine (hu.add hx).congr (Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ?_) <;>
    simp only [next,solvGap,scan,pointAt,level,site,origin,place,shift,sub_add_sub_cancel]

theorem retain (hj : j.rising = true) (ha : Band a) :
    Twin (near l a) (base d)
      (fun p => scan j (current P ρ r X) p+retained P ρ r X p.1-scan j (rem P ρ r X) p)
      (fun p => scan j (current P ρ r Y) p+retained P ρ r Y p.1-scan j (rem P ρ r Y) p)
      (fun p => base D p*height R p) := by
  have hs := (H.noise_sq j ha).mul (H.solve hj ha)
  have hp := (Twin.same (bO H.scale a)).mul (H.plan j ha)
  refine (hs.sub hp).congr (Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ?_) <;>
    simp only [solvGap,planGap,scan,rem,noiseSq,retained,site,place,shift,base] <;> ring
end Study
end Core
end KineticCanards.Circuit
