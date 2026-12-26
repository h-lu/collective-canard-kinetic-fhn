module
public import Solution.TraversalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Contraction of the two-parameter update on an actual closed box, uniformly for admissible data. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)

variable {K b Rm L A s a : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {X Y : ι → Leg}

variable {ρ : ℝ}

open Stage
variable {Z W : ι → Datum} {x y : ι → Trial}

theorem absorb_order {E : Type*} [NormedAddCommGroup E] {u : ι → E}
    (hu : u =O[l] fun i => h i*d i) (hh : Tendsto h l (𝓝 0))
    (hd : ∀ᶠ i in l, 0 ≤ d i) : ∀ᶠ i in l, ‖u i‖ ≤ d i/2 := by
  obtain ⟨C,hc,h₀⟩ := hu.exists_pos
  have he := (hh.norm.const_mul C).eventually (ge_mem_nhds
    (show C*‖(0:ℝ)‖ < 1/2 by norm_num))
  filter_upwards [h₀.bound,hd,he] with i hi hp hv
  rw [norm_mul,Real.norm_of_nonneg hp,← mul_assoc] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right hv hp]

theorem change_refl (L : ℝ) (R r : ι → ℝ) (Z : ι → Datum) (hd : ∀ᶠ i in l, 0 ≤ d i) :
    Change l L R r d (fun _ => 0) Z Z := by
  refine ⟨hd,Eventually.of_forall fun _ => le_rfl,isBigO_zero _ _,?_,?_,?_,fun j => ?_⟩ <;>
    simp only [sub_self] <;> exact isBigO_zero _ _

theorem same_update (H : Valid l P A L ρ R r h Z x) (G : Valid l P A L ρ R r h Z y) :
    Twin l (fun i => ‖x i-y i‖)
      (fun i => (Z i).step P (r i) (x i)) (fun i => (Z i).step P (r i) (y i)) h := by
  have hd : ∀ᶠ i in l, 0 ≤ ‖x i-y i‖ := Eventually.of_forall fun _ => norm_nonneg _
  have hc : Coupled l P A L ρ R r h (fun i => ‖x i-y i‖) (fun _ => 0) Z Z x y :=
    ⟨change_refl L R r Z hd,H,G,
      IsBigO.by_abs (Eventually.of_forall fun i => norm_fst_le (x i-y i)),
      IsBigO.by_abs (Eventually.of_forall fun i => norm_snd_le (x i-y i))⟩
  exact hc.step (isBigO_refl _ _) hd (isBigO_zero _ _)

structure Half (ρ : ℝ) (F : Trial → Trial) : Prop where
  maps : ∀ x, box ρ x → box ρ (F x)
  shrink : ∀ x y, box ρ x → box ρ y → ‖F x-F y‖ ≤ ‖x-y‖/2

theorem contraction (B : Room P A L ρ) (S : Zoom l R r h)
    (H : ∀ᶠ i in l, Admits Rm L (R i) (r i) (h i) (Z i)) :
    ∀ᶠ i in l, Half ρ ((Z i).step P (r i)) := by
  let I := fun _ : ι => {p : Trial × Trial | box ρ p.1 ∧ box ρ p.2}
  let m := across l I
  have hf := across_fst l I
  have hx : Valid m P A L ρ (R ∘ Prod.fst) (r ∘ Prod.fst) (h ∘ Prod.fst)
      (Z ∘ Prod.fst) (fun i => i.2.1) :=
    ⟨B,S.comp hf,hf.eventually H,(across_mem l I).mono fun _ hi => hi.1⟩
  have hy : Valid m P A L ρ (R ∘ Prod.fst) (r ∘ Prod.fst) (h ∘ Prod.fst)
      (Z ∘ Prod.fst) (fun i => i.2.2) :=
    ⟨B,S.comp hf,hf.eventually H,(across_mem l I).mono fun _ hi => hi.2⟩
  have ht := same_update hx hy
  have hm := ht.fst.trans_tendsto hx.zoom.limit
  have he := (hm.norm.eventually (ge_mem_nhds (show ‖(0:Trial)‖ < ρ by simpa using B.pos)))
  have hv := absorb_order ht.diff hx.zoom.limit (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [across_iff.mp he,across_iff.mp hv] with i hi hh
  exact ⟨fun x hx => box_iff.mpr (hi (x,x) ⟨hx,hx⟩),
    fun x y hx hy => hh (x,y) ⟨hx,hy⟩⟩

theorem Half.fixed {F : Trial → Trial} (hf : Half ρ F) (hr : 0 < ρ) :
    ∃ x, box ρ x ∧ F x = x := by
  let T := Metric.closedBall (0:Trial) ρ
  have hb (x : Trial) : x ∈ T ↔ box ρ x := by
    rw [box_iff,← dist_zero_right]; rfl
  let G : T → T := fun x => ⟨F x, (hb _).mpr (hf.maps _ ((hb x).mp x.property))⟩
  have hc : ContractingWith (1/2) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    convert! hf.shrink _ _ ((hb x).mp x.property) ((hb y).mp y.property) using 1
    norm_num
    ring
  have : IsClosed T := Metric.isClosed_closedBall
  let z : T := ⟨0,Metric.mem_closedBall_self hr.le⟩
  obtain ⟨x,hx,_⟩ := hc.exists_fixedPoint z (edist_ne_top _ _)
  exact ⟨x,(hb _).mp x.property,congrArg Subtype.val hx⟩

theorem Half.unique {F : Trial → Trial} {x y : Trial} (hf : Half ρ F)
    (hx : box ρ x) (hy : box ρ y) (he : F x = x) (hg : F y = y) : x = y := by
  have h := hf.shrink x y hx hy
  rw [he,hg] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

end KineticCanards.Passage
