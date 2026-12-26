module
public import Solution.MomentDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform-in-time estimates for paths and their common-noise couplings. -/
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


abbrev Spot := ℕ × ℝ
abbrev Zone (ι : Type*) := ι × Spot
def zone (l : Filter ι) := across l fun _ => {p : Spot | p.2 ∈ seg}
def lift (a : ι → E) (p : Zone ι) := a p.1
def readAt (a : ι → Signal E) (p : Zone ι) := a p.1 p.2.1 p.2.2

theorem zone_iff {P : Zone ι → Prop} :
    (∀ᶠ p in zone l, P p) ↔ ∀ᶠ y in l, ∀ i, ∀ t ∈ seg, P (y,i,t) :=
  across_iff.trans <| eventually_congr <| Eventually.of_forall fun _ =>
    ⟨fun h i t ht => h (i,t) ht,fun h ⟨i,t⟩ ht => h i t ht⟩

theorem initial (l : Filter ι) : Tendsto Prod.fst (zone l) l := across_fst .. 
theorem here (l : Filter ι) : ∀ᶠ p in zone l, p.2.2 ∈ seg := across_mem .. 

def stateX (X : ι → Slice) := readAt fun y => (X y).input.x
def clock (X : ι → Slice) := readAt fun y => (X y).input.c
def sigma (X : ι → Slice) := fun y => (X y).input.σ
def root (X : ι → Slice) := fun y => (X y).input.r
def marginal (K b : ℝ) (X : ι → Slice) := readAt fun y => (X y).law K b
def forceIn (K b : ℝ) (X : ι → Slice) :=
  readAt fun y => input (X y).input ((X y).law K b)

def joint (K b : ℝ) (X Y : ι → Slice) := readAt fun y => Pair.law K b (X y) (Y y)
def ratio (X Y : ι → Slice) (p : Zone ι) := clock Y p / clock X p

structure Good (l : Filter ι) (K b : ℝ) (X : ι → Slice) : Prop where
  params : Params K b
  valid : ∀ᶠ y in l, (X y).path.Valid
  positive : ∀ᶠ y in l, 0 < root X y
  long : ∀ᶠ y in l, Long (X y).input.c
  small : Tendsto (sigma X) l (𝓝 0)
  height : stateX X =O[zone l] fun _ => (1:ℝ)

structure Close (l : Filter ι) (K b : ℝ) (X Y : ι → Slice) (d : ι → ℝ) : Prop where
  fst : Good l K b X
  snd : Good l K b Y
  same : root X =ᶠ[l] root Y
  deviation : (fun y => sigma X y - sigma Y y) =O[l] d
  near : (fun p => stateX X p-stateX Y p) =O[zone l] lift d
  change : (fun p => ratio X Y p - 1) =O[zone l] lift d

theorem Good.saturated (H : Good l K b X) : ∀ᶠ y in l, Evolves K b (X y).input ((X y).law K b) :=
  H.valid.mono fun _ h => Slice.saturated H.params h

theorem Good.pos (H : Good l K b X) : ∀ᶠ p in zone l, 0 < clock X p :=
  zone_iff.mpr (H.saturated.mono fun _ h => h.path.pos)

theorem Good.cost (H : Good l K b X) : ∀ᶠ p in zone l, Costs (lift (root X) p) (marginal K b X p) :=
  zone_iff.mpr (H.saturated.mono fun _ h => h.cost)

theorem Good.uncut (H : Good l K b X) : ∀ᶠ y in l, Uncut (X y).input ((X y).law K b) := by
  obtain ⟨B,_,hh⟩ := H.height.fixed_bound
  filter_upwards [H.small.eventually (uncut_small B),H.saturated,zone_iff.mp hh] with y hy he ht
  exact fun i t hu => hy _ (ht i t hu) _ _ (he.cost i t hu)

theorem Good.center (H : Good l K b X) : ∀ᶠ y in l, Centered ((X y).law K b) := by
  filter_upwards [H.saturated,H.uncut,H.positive,H.long] with y hy he hr hl
  exact hy.centered he hr hl

theorem Good.size (H : Good l K b X) : lift (sigma X) =O[zone l] fun _ => (1:ℝ) :=
  (H.small.comp (initial l)).isBigO_one ℝ

theorem force_bound (K b : ℝ) (X : ι → Slice) :
    forceIn K b X =O[zone l] fun _ => (1:ℝ) :=
  IsBigO.by_abs <| Eventually.of_forall fun _ => sat_bound _

namespace Close
variable (H : Close l K b X Y d)
include H

theorem params : Params K b := H.fst.params

theorem full : ∀ᶠ p in zone l, Full (joint K b X Y p) :=
  zone_iff.mpr <| (H.fst.valid.and H.snd.valid).mono fun _ h i _ ht =>
    Pair.full H.params h.1 h.2 i ht

theorem first : ∀ᶠ p in zone l, MeasurePreserving Prod.fst (joint K b X Y p).toMeasure
    (marginal K b X p).toMeasure :=
  zone_iff.mpr <| (H.fst.valid.and H.snd.valid).mono fun _ h i _ ht =>
    Pair.first H.params h.1 h.2 i ht

theorem second : ∀ᶠ p in zone l, MeasurePreserving Prod.snd (joint K b X Y p).toMeasure
    (marginal K b Y p).toMeasure :=
  zone_iff.mpr <| (H.fst.valid.and H.snd.valid).mono fun _ h i _ ht =>
    Pair.second H.params h.1 h.2 i ht

end Close
end KineticCanards.Response
