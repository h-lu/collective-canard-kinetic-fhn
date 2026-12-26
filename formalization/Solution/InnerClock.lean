module
public import Solution.InnerPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Relative bounds for the slow clock and the absolute voltage near the fold. -/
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


theorem adjust {x y : ι → ℝ} (H : Relative l d x y u) (hu : u =O[l] v) (hv : v =O[l] u) :
    Relative l d x y v :=
  ⟨H.toTwin.trans hu,hv.trans H.left,hv.trans H.right⟩

theorem rel_pos {x y : ι → ℝ} (H : Twin l d x y (fun _ => 1))
    (hx : ∀ᶠ i in l, 1 ≤ x i) (hy : ∀ᶠ i in l, 1 ≤ y i) :
    Relative l d x y (fun _ => 1) :=
  ⟨H,IsBigO.by_pos (hx.mono fun _ hi => ⟨zero_le_one,hi⟩),
    IsBigO.by_pos (hy.mono fun _ hi => ⟨zero_le_one,hi⟩)⟩

theorem inner_time (H : Compared l P A L ρ R r h d q X Y)
    (hj : j.rising = true) (ha : Band a) :
    Relative (near l a) (base d) (scan j (unit P ρ r X)) (scan j (unit P ρ r Y)) (base R) := by
  have ht := (H.times.mul (Relative.self (fun p => r p.1^2))).comp (near_site l j ha)
  have he : ∀ᶠ p in near l a, nominal R r (site j p)*r (site j p).1^2 ∈
      Icc (base R p) (2*base R p) := by
    filter_upwards [(near_fst l a).eventually H.left.zoom.rp,
      (near_fst l a).eventually H.left.zoom.pos,(near_fst l a).eventually
      (H.left.zoom.long.eventually (eventually_ge_atTop 1)),mem l a] with p hr hp hn hs
    have hg := ha.mem hs
    change 0 < r (site j p).1 at hr
    rw [time_id,div_mul_cancel₀ _ (sq_pos_of_pos hr).ne']
    simp only [site,place,shift,slowPace,idx_side,divisor,hj,↓reduceIte,div_div_eq_mul_div,
      div_one,root_root,base]
    have hx : max (1/√(count R r p.1.1)) p.2 ≤ 1 :=
      max_le ((div_le_one (sqrt_pos.mpr (zero_lt_one.trans_le hn))).mpr (one_le_sqrt.mpr hn)) hg.2.le
    have hy : 1/2 ≤ max (1/√(count R r p.1.1)) p.2 :=
      le_trans (by linarith [ha.1,hs.1]) (le_max_right ..)
    change 0 < R p.1.1 at hp
    constructor <;> nlinarith
  have hn : ∀ᶠ p in near l a, 0 ≤ base R p := (near_fst l a).eventually H.left.zoom.nonneg
  exact adjust ht (IsBigO.by_le two_pos.le ((he.and hn).mono fun _ h =>
      (abs_of_nonneg (h.2.trans h.1.1)).trans_le h.1.2))
    (IsBigO.by_pos ((he.and hn).mono fun _ h => ⟨h.2,h.1.1⟩))

theorem inner_z (H : Compared l P A L ρ R r h d q X Y) (j : Stage) (ha : Band a) :
    Relative (near l a) (base d) (scan j (zed P ρ r X)) (scan j (zed P ρ r Y)) (height R) := by
  have ht : Relative (near l a) (base d) (fun p => extent P ρ r X j p.1)
      (fun p => extent P ρ r Y j p.1) (base R) := by
    have hr : Relative (rows l) (row d) (extent P ρ r X j) (extent P ρ r Y j) (row R) :=
      ⟨H.coupled.endpt j,(H.coupled.common j).scale₁,(H.coupled.common j).scale₂⟩
    exact hr.comp (near_rows l a)
  have hh : Relative (near l a) (base d) (fun p => 1-p.2^2)
      (fun p => 1-p.2^2) (fun p => 1-p.2) := by
    refine adjust (Relative.self _) (IsBigO.by_le two_pos.le ?_) (IsBigO.by_pos ?_)
    · filter_upwards [mem l a] with p hp
      rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (ha.mem hp).1.le hp.2.le))]
      nlinarith [sq_nonneg (1-p.2)]
    filter_upwards [mem l a] with p hp
    exact ⟨sub_nonneg.mpr hp.2.le,by nlinarith [(ha.mem hp).1,hp.2]⟩
  have hs : Relative (near l a) (base d) (fun _ => j.sign) (fun _ => j.sign) (fun _ => 1) := by
    have he : (fun _ => (1:ℝ)) =O[near l a] fun _ => j.sign :=
      isBigO_iff.mpr ⟨1,Eventually.of_forall fun _ => by simp [Real.norm_eq_abs,j.abs_sign]⟩
    exact ⟨Twin.const _,he,he⟩
  exact ((hs.mul ht).mul hh).congr (Eventually.of_forall fun _ => (site_z j _).symm)
    (Eventually.of_forall fun _ => (site_z j _).symm)
    (Eventually.of_forall fun _ => by simp only [one_mul]; rfl)
end Core
end KineticCanards.Circuit
