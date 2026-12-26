module
public import Solution.InnerImprove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two improvements of the speed, retaining the first planar correction. -/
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

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H


theorem sharpen (hj : j.rising = true) (ha : a ∈ Ioo (3/4:ℝ) 1)
    (he : a < a') (hu : a' < 1) (hs : Size l r D w) (hw : D =O[l] w)
    (hm : ∀ j : Stage, j.rising = true →
      Estimate l d j a (misses P ρ r X) (misses P ρ r Y) (base w)) :
    Estimate l d j a' (err P ρ r X) (err P ρ r Y) (base (weight r w)) := by
  have hc : Band a := ⟨ha.1.le,ha.2⟩
  have hd := hc.smaller he hu
  have hb : Sources l P ρ R r d w X Y a 0 0 :=
    fun j hj => H.source_coarse hj hc hs hw (hm j hj)
  have ht := (H.improve hj ha he hs hb).add
    ((H.nuisance hj hd).trans (bO hs.boundary a'))
  have hz := (H.pt j hd).smooth P.mass_smooth
  have hx : (fun _ => (1:ℝ)) =O[near l a'] (fun i => P.m (scan j (pointAt P ρ r X) i)) :=
    IsBigO.by_pos (Eventually.of_forall fun _ => ⟨zero_le_one,P.mass_lower _⟩)
  have hy : (fun _ => (1:ℝ)) =O[near l a'] (fun i => P.m (scan j (pointAt P ρ r Y) i)) :=
    IsBigO.by_pos (Eventually.of_forall fun _ => ⟨zero_le_one,P.mass_lower _⟩)
  refine (ht.div_bdd hz hx hy).congr (Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ?_) <;>
    simp only [scan,decompose,sub_add_cancel,mul_div_cancel_left₀ _
      (zero_lt_one.trans_le (P.mass_lower _)).ne']

theorem shrink (hj : j.rising = true) :
    Estimate l d j (17/20) (misses P ρ r X) (misses P ρ r Y) (base D) := by
  have hr := H.left.zoom
  have h₁ : D =O[l] fun i => r i+D i :=
    IsBigO.by_pos ((hr.rnn.and H.dp).mono fun _ h => ⟨h.2.le,le_add_of_nonneg_left h.1⟩)
  have h₂ : r =O[l] fun i => r i+D i :=
    IsBigO.by_pos ((hr.rnn.and H.dp).mono fun _ h => ⟨h.1,le_add_of_nonneg_right h.2.le⟩)
  have h₃ : weight r D =O[l] D := hr.rb.mul_const_order (isBigO_refl ..)
  have h₄ : Size l r D (fun i => r i+D i) :=
    ⟨(hr.rnn.and H.dp).mono fun _ h => add_nonneg h.1 h.2.le,h₃.trans h₁⟩
  have hh := H.sharpen hj (a := 4/5) (by norm_num) (a' := 17/20) (by norm_num)
    (by norm_num) h₄ h₁ (fun _ h => (H.misses_order h (by constructor <;> norm_num)).trans (bO h₂ _))
  have h₅ : weight r (fun i => r i+D i) =O[l] D :=
    (H.scale.add h₃).congr' (Eventually.of_forall fun _ => by simp [weight,mul_add,sq]) .rfl
  have hc := ((Twin.same (bO H.scale (17/20))).mul_bdd
    ((H.pt j (a := 17/20) (by constructor <;> norm_num)).smooth P.B₁_smooth))
  refine ((hh.trans (bO h₅ _)).add hc).congr
    (Eventually.of_forall fun _ => ?_) (Eventually.of_forall fun _ => ?_) <;>
    simp only [scan,err,base,site,place,shift,sub_add_cancel]

theorem improved (hj : j.rising = true) :
    Estimate l d j (9/10) (err P ρ r X) (err P ρ r Y) (fun p => base r p*base D p) :=
  H.sharpen (w := D) hj (a := 17/20) (by norm_num) (a' := 9/10) (by norm_num)
    (by norm_num) ⟨H.dp.mono fun _ h => h.le,
      H.left.zoom.rb.mul_const_order (isBigO_refl ..)⟩ (isBigO_refl ..) (fun _ h => H.shrink h)
end Study
end Core
end KineticCanards.Circuit
