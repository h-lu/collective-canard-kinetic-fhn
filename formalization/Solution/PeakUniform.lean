module
public import Solution.PeakReport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One constant and one threshold valid for every radius, noise level and pair of histories. -/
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

variable {U V : ι → Peaks} {J I : ι → Drive}

namespace Fit
variable {B C M : ℝ}

theorem AtScale.comp (H : AtScale l P A L ρ R r h U) {p : κ → ι} (hp : Tendsto p k l) :
    AtScale k P A L ρ (R ∘ p) (r ∘ p) (h ∘ p) (U ∘ p) :=
  ⟨H.toGiven.comp hp,hp.eventually H.positive,H.scale.comp_tendsto hp⟩

theorem Paired.comp (H : Paired l P A L ρ R r h d U V) {p : κ → ι} (hp : Tendsto p k l) :
    Paired k P A L ρ (R ∘ p) (r ∘ p) (h ∘ p) (d ∘ p) (U ∘ p) (V ∘ p) :=
  ⟨H.left.comp hp,H.right.comp hp,hp.eventually H.gap⟩

theorem Paired.sharp_if (H : Paired l P A L ρ R r h d U V) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, (U i).σ = (V i).σ →
      |(U i).remainder P ρ (r i)-(V i).remainder P ρ (r i)| ≤ C*(r i*d i) := by
  let s := {i | (U i).σ = (V i).σ}
  have hh : Tendsto id (l ⊓ 𝓟 s) l := tendsto_id'.mpr inf_le_left
  have he : ∀ᶠ i in l ⊓ 𝓟 s, i ∈ s := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  exact ((H.comp hh).sharp he).mono fun _ h => eventually_inf_principal.mp h

structure Usable (Rm B h r R : ℝ) (U : Peaks) : Prop extends Allowed Rm R h U where
  positive : 0 < U.σ
  scale : r ≤ B*U.σ

structure Batch (P : Physical K b Rm) (ρ B h r R C : ℝ) : Prop where
  single : ∀ U, Usable Rm B h r R U → Report P ρ r R C U
  pair : ∀ U V d, Usable Rm B h r R U → Usable Rm B h r R V →
    Gap R d U V → Changes P ρ r R C d U V
  sharp : ∀ U V d, Usable Rm B h r R U → Usable Rm B h r R V →
    Gap R d U V → U.σ = V.σ → |U.remainder P ρ r-V.remainder P ρ r| ≤ C*(r*d)

structure Sample where
  R : ℝ
  r : ℝ
  U : Peaks
  V : Peaks
  d : ℝ

structure Sample.Valid (Rm B h : ℝ) (p : Sample) : Prop where
  small : 0 < p.r ∧ √p.r ≤ h
  radius : p.R ∈ Ioc 0 2 ∧ p.r ≤ p.R^3
  first : Usable Rm B h p.r p.R p.U
  second : Usable Rm B h p.r p.R p.V
  gap : Gap p.R p.d p.U p.V

def samples (Rm B : ℝ) := across (𝓝[>] (0:ℝ)) fun h => {p | Sample.Valid Rm B h p}

theorem sample_pair (H : Room P A L ρ) (hb : 0 < B) :
    Paired (samples Rm B) P A L ρ (fun p => p.2.R) (fun p => p.2.r)
      Prod.fst (fun p => p.2.d) (fun p => p.2.U) (fun p => p.2.V) := by
  have hv : ∀ᶠ p in samples Rm B, Sample.Valid Rm B p.1 p.2 := across_mem ..
  have hz : Zoom (samples Rm B) (fun p => p.2.R) (fun p => p.2.r) Prod.fst :=
    ⟨(across_fst ..).mono_right nhdsWithin_le_nhds,hv.mono fun _ hi => hi.small,
      hv.mono fun _ hi => hi.radius⟩
  have step (f : Sample → Peaks)
      (he : ∀ᶠ p in samples Rm B, Usable Rm B p.1 p.2.r p.2.R (f p.2)) :
      AtScale (samples Rm B) P A L ρ (fun p => p.2.R) (fun p => p.2.r)
        Prod.fst (fun p => f p.2) :=
    ⟨⟨H,hz,he.mono fun _ hi => hi.toAllowed⟩,he.mono fun _ hi => hi.positive,
      IsBigO.by_le hb.le ((hv.and he).mono fun _ h =>
        (abs_of_pos h.1.small.1).trans_le h.2.scale)⟩
  exact ⟨step _ (hv.mono fun _ hi => hi.first),step _ (hv.mono fun _ hi => hi.second),
    hv.mono fun _ hi => hi.gap⟩

theorem uniform (H : Room P A L ρ) (hb : 0 < B) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r > 0, √r ≤ h →
      ∀ R ∈ Ioc (0:ℝ) 2, r ≤ R^3 → Batch P ρ B h r R C := by
  have G := sample_pair H hb
  filter_upwards [G.left.report,G.changes,G.sharp_if] with C hc hg hs
  filter_upwards [across_iff.mp (hc.and (hg.and hs))] with h he
  intro r hr hh R hR ht
  constructor
  · intro U hu
    exact (he ⟨R,r,U,U,0⟩ ⟨⟨hr,hh⟩,⟨hR,ht⟩,hu,hu,Gap.refl _ hR.1.le le_rfl⟩).1
  · intro U V d hu hv hd
    exact (he ⟨R,r,U,V,d⟩ ⟨⟨hr,hh⟩,⟨hR,ht⟩,hu,hv,hd⟩).2.1
  intro U V d hu hv hd
  exact (he ⟨R,r,U,V,d⟩ ⟨⟨hr,hh⟩,⟨hR,ht⟩,hu,hv,hd⟩).2.2

end Fit
end KineticCanards.Circuit
