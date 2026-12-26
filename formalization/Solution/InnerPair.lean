module
public import Solution.InnerDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Both oriented equations have a common strictly positive damping constant. -/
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


def N (R r : ι → ℝ) := count (row R) (row r)

theorem clocks_cont (H : Admissible l P A L ρ R r h X) (j : Stage) :
    ∀ᶠ i in rows l, ContinuousOn (wrap j (Response.clock (slices P ρ r X)) i) seg ∧
      ContinuousOn (wrap j (pointAt P ρ r X) i) seg := by
  have hc : Continuous j.root := continuous_iff_continuousAt.mpr fun t =>
    (j.root_deriv t).continuousAt
  filter_upwards [(rows_fst l).eventually H.stages] with i hi
  exact ⟨(hi (idx j i.2)).continuous.comp hc.continuousOn (fun _ h => j.root_mem h),
    (continuousOn_const (c := (X i.1).σ)).prodMk
      ((hi (idx j i.2)).position.cont.comp hc.continuousOn (fun _ h => j.root_mem h))⟩

theorem patch_cont (H : Admissible l P A L ρ R r h X) (j : Stage) (ha : Band a) :
    ∀ᶠ i in rows l, ContinuousOn (patch P ρ r X j i).D (Icc a 1) ∧
      ContinuousOn (patch P ρ r X j i).U (Icc a 1) := by
  filter_upwards [clocks_cont H j] with i hi
  refine ⟨?_,(hi.1.mono ha.closed).mul (continuousOn_const (c := r i.1^2))⟩
  exact ((((continuousOn_const (c := j.sign)).mul hi.1).mul
    (P.js.continuous.comp_continuousOn hi.2)).div
      (P.mass_smooth.continuous.comp_continuousOn hi.2) (fun _ _ =>
        (zero_lt_one.trans_le (P.mass_lower _)).ne')).mono ha.closed

def half (l : Filter ι) (P : Physical K b Rm) (ρ : ℝ) (R r : ι → ℝ) (X : ι → Tape)
    (j : Stage) (a c : ℝ) :=
  Seam.Side (rows l) a c (N R r) (row r) (fun i => (patch P ρ r X j i).D)
    (fun i => (patch P ρ r X j i).U)

theorem half_exists (H : Admissible l P A L ρ R r h X) (hj : j.rising = true) (ha : Band a) :
    ∃ b₀ > 0, ∀ c ∈ Ioc 0 b₀, half l P ρ R r X j a c := by
  have hv := positive H j ha
  have ht := inner_time H.self hj ha
  have hd := damping H.self hj ha
  obtain ⟨C,hc,hC⟩ := hd.left.positive_bound (hv.mono fun _ h => h.1.le)
  obtain ⟨B,hb,hB⟩ := ht.left.positive_bound (hv.mono fun _ h => h.2.le)
  refine ⟨min 1 C⁻¹,by positivity,fun c hi => ⟨⟨hi.1, H.solved.zoom.windows
    ⟨le_trans (by norm_num) ha.1,ha.2⟩ ⟨hi.1,(le_min_iff.mp hi.2).1⟩,?_⟩,patch_cont H j ha,
    H.solved.zoom.rp,hd.fst,B⁻¹,by positivity,?_⟩⟩
  · apply (across_iff (l := rows l) (I := fun _ => Ioo a 1)
      (P := fun p => c*dragSize R r p ≤ scan j (damper P ρ r X j) p)).mp
    filter_upwards [hC,drag_pos H.zoom a] with p hp hn
    rw [abs_of_pos hn] at hp
    exact (mul_le_mul_of_nonneg_right (le_min_iff.mp hi.2).2 hn.le).trans
      ((inv_mul_le_iff₀ hc).mpr hp)
  apply (across_iff (l := rows l) (I := fun _ => Ioo a 1)
    (P := fun p => B⁻¹*(row r p.1*√(N R r p.1)) ≤ scan j (unit P ρ r X) p)).mp
  filter_upwards [hB,(near_rows l a).eventually H.solved.zoom.scale,
    (near_fst l a).eventually H.zoom.pos] with p hp he hn
  change 0 < base R p at hn
  rw [abs_of_pos hn] at hp
  rw [inv_mul_le_iff₀ hb]
  exact he.trans_le hp

def matched (l : Filter ι) (P : Physical K b Rm) (ρ : ℝ) (R r d : ι → ℝ) (X Y : ι → Tape)
    (j : Stage) (a c : ℝ) :=
  Patch.Pair (rows l) a c (N R r) (row r) (row d) (patch P ρ r X j) (patch P ρ r Y j)

theorem pair_exists (H : Compared l P A L ρ R r h d q X Y) (hj : j.rising = true) (ha : Band a) :
    ∃ b₀ > 0, ∀ c ∈ Ioc 0 b₀, matched l P ρ R r d X Y j a c := by
  obtain ⟨C,hc,hC⟩ := half_exists H.left hj ha
  obtain ⟨B,hb,hB⟩ := half_exists H.right hj ha
  refine ⟨min C B,lt_min hc hb,fun c hi => ⟨hC _ ⟨hi.1,(le_min_iff.mp hi.2).1⟩,
    hB _ ⟨hi.1,(le_min_iff.mp hi.2).2⟩,H.change.nn,(damping H hj ha).toTwin,?_⟩⟩
  exact (inner_time H hj ha).toTwin.rhs
    (((near_rows l a).eventually H.coupled.first.zoom.scale).mono fun _ h => h.symm)

theorem both (H : Compared l P A L ρ R r h d q X Y) (ha : Band a) :
    ∃ c, matched l P ρ R r d X Y uR a c ∧ matched l P ρ R r d X Y uL a c := by
  obtain ⟨C,hc,hC⟩ := pair_exists H (j := uR) rfl ha
  obtain ⟨B,hb,hB⟩ := pair_exists H (j := uL) rfl ha
  exact ⟨min C B,hC _ ⟨lt_min hc hb,min_le_left ..⟩,hB _ ⟨lt_min hc hb,min_le_right ..⟩⟩
end Core
end KineticCanards.Circuit
