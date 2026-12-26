module
public import Solution.InnerFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The exact matching equation on each side after the signed time change. -/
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


def damper (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (j : Stage) (p : Zone ι) :=
  j.sign*Response.clock (slices P ρ r X) p*P.jv (pointAt P ρ r X p)/P.m (pointAt P ρ r X p)
def patch (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (j : Stage) (i : ι × ℕ) :
    Patch where
  D := wrap j (damper P ρ r X j) i
  U := wrap j (unit P ρ r X) i
  Y := wrap j (corrected P ρ r X) i
def target (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (M : ι × ℕ → ℝ)
    (i : ι × ℕ) := offset P ρ r X i-P.planar (X i.1).σ-M i
def force (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (j : Stage)
    (M : ι × ℕ → ℝ) (i : ι × ℕ) (t : ℝ) :=
  let p := site j (i,t)
  (-j.sign)*unit P ρ r X p*(current P ρ r X p+M i)-
    damper P ρ r X j p*(noiseSq X p*fade P ρ r X p)

theorem orient {S : ι → Slice} {F G : Zone ι → ℝ}
    (H : Moving l S F G) (j : Stage) :
    ∀ᶠ i in rows l, Gradient (wrap j F i) (fun t => tick S G (site j (i,t))*j.dir) := by
  filter_upwards [past_gradient H j] with i hi
  refine ⟨hi.cont.comp ((continuous_iff_continuousAt.mpr fun s =>
    (j.root_deriv s).continuousAt).continuousOn) (fun _ hs => j.root_mem hs),fun t ht => ?_⟩
  have hh : j.root t ∈ middle := by
    cases j <;> first | exact ht | exact ⟨sub_pos.mpr ht.2,by change 1-t < 1; linarith [ht.1]⟩
  exact (hi.slope _ hh).comp _ (j.root_deriv t)

theorem patch_eq (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape)
    (M : ι × ℕ → ℝ) (hj : j.rising = true) (i : ι × ℕ) (t : ℝ) :
    tick (slices P ρ r X) (flux P ρ r X) (site j (i,t))*j.dir =
      force P ρ r X j M i t-j.sign*target P ρ r X M i*(patch P ρ r X j i).U t-
        (patch P ρ r X j i).D t*(patch P ρ r X j i).Y t := by
  have hm := zero_lt_one.trans_le (P.mass_lower (pointAt P ρ r X (site j (i,t))))
  simp only [tick,flux,drive,site_slot,up_dir hj,force,patch,wrap,unit,damper,target,decompose]
  have he : (site j (i,t)).1 = i.1 := rfl
  simp only [he]
  field_simp
  ring

theorem fits (H : Consistent l P A L ρ R r h X) (hj : j.rising = true)
    (ha : Band a) (M : ι × ℕ → ℝ) :
    ∀ᶠ i in rows l, Patch.Fits a j.sign (target P ρ r X M i) (patch P ρ r X j i)
      (force P ρ r X j M i) := by
  filter_upwards [orient (movement H) j] with i hi
  exact ⟨hi.cont.mono ha.closed,fun t ht => (hi.slope t (ha.mem ht)).congr_deriv
    (patch_eq P ρ r X M hj i t)⟩

theorem meet (H : Consistent l P A L ρ R r h X) :
    ∀ᶠ i in rows l, (patch P ρ r X uR i).Y 1 = (patch P ρ r X uL i).Y 1 := by
  filter_upwards [glued_step (movement H)] with i hi
  simpa only [patch,wrap,site,shift,Stage.root,sub_self,place,atStep] using hi.1.symm
end Core
end KineticCanards.Circuit
