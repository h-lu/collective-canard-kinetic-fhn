module
public import Solution.SeamAdmissible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact algebra of the two-sided fold update. The coefficient depends on the trial velocities. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {f g d u v w z : ι → ℝ}

namespace KineticCanards

namespace Speed.Seam

structure Patch where
  D : ℝ → ℝ
  U : ℝ → ℝ
  Y : ℝ → ℝ

namespace Patch
variable {a b c s q : ℝ} {N r : ι → ℝ}
variable {P Q V W : ι → Patch}

def gain (P : Patch) (a : ℝ) := integrate a P.D P.U 1
def adjusted (P : Patch) (a q : ℝ) := corrected a P.D P.U P.Y q
def update (P V : Patch) (a q : ℝ) :=
  (P.adjusted a q 1-V.adjusted a (-q) 1)/(P.gain a+V.gain a)

theorem fixed_iff (P V : Patch) (hp : 0 < P.gain a) (hv : 0 < V.gain a) :
    P.update V a q = q ↔ P.Y 1 = V.Y 1 := by
  rw [update,div_eq_iff (add_pos hp hv).ne']
  unfold adjusted corrected gain
  constructor <;> intro h <;> linarith

structure Pair (l : Filter ι) (a c : ℝ) (N r d : ι → ℝ) (P Q : ι → Patch) : Prop where
  first : Side l a c N r (fun i => (P i).D) (fun i => (P i).U)
  second : Side l a c N r (fun i => (Q i).D) (fun i => (Q i).U)
  step : ∀ᶠ i in l, 0 ≤ d i
  damper : Twin (Inner l a) (fun p => d p.1)
    (values fun i => (P i).D) (values fun i => (Q i).D) (friction N)
  unit : Twin (Inner l a) (fun p => d p.1)
    (values fun i => (P i).U) (values fun i => (Q i).U) (rate N r)

def Fits (a s q : ℝ) (P : Patch) (F : ℝ → ℝ) :=
  Equation a P.D P.Y (fun t => F t-(s*q)*P.U t)

structure Control (l : Filter ι) (a s : ℝ) (N d w f g : ι → ℝ) (P Q : ι → Patch) : Prop where
  size : ∀ᶠ i in l, 0 ≤ w i
  initial : Twin l d (fun i => (P i).Y a) (fun i => (Q i).Y a) (fun i => w i*(N i)^4)
  loads : ∃ F G : ι → ℝ → ℝ,
    (∀ᶠ i in l, Fits a s (f i) (P i) (F i)) ∧ (∀ᶠ i in l, Fits a s (g i) (Q i) (G i)) ∧
    Twin (Inner l a) (fun p => d p.1) (values F) (values G) (width N w)

theorem Pair.gain (h : Pair l a c N r d P Q) (ha : a < 1) :
    Twin l d (fun i => (P i).gain a) (fun i => (Q i).gain a) r :=
  h.first.twin h.second ha h.step h.damper h.unit

theorem adjusted_eq {X : ι → Patch} {F : ι → ℝ → ℝ}
    (h : Side l a c N r (fun i => (X i).D) (fun i => (X i).U))
    (hf : ∀ᶠ i in l, Fits a s (f i) (X i) (F i)) :
    ∀ᶠ i in l, Equation a (X i).D ((X i).adjusted a (s*f i)) (F i) := by
  filter_upwards [h.family.windows,h.data,hf] with i hi he hy
  exact corrected_eq hi.right.le he.1 he.2 hy

theorem Pair.adjusted (h : Pair l a c N r d P Q) (ha : a < b)
    (e : Control l a s N d w f g P Q) :
    Twin (Whole l b) (fun p => d p.1)
      (values fun i => (P i).adjusted a (s*f i)) (values fun i => (Q i).adjusted a (s*g i))
      (fun p => w p.1) := by
  obtain ⟨F,G,hf,hg,ht⟩ := e.loads
  refine h.first.family.twin h.second.family ha h.step e.size h.damper.diff
    (adjusted_eq h.first hf) (adjusted_eq h.second hg) ?_ ht
  simpa only [Patch.adjusted,corrected_zero] using! e.initial

theorem Pair.update (h : Pair l a c N r d P Q) (j : Pair l a c N r d V W) (ha : a < 1)
    (e : Control l a 1 N d w f g P Q) (m : Control l a (-1) N d w f g V W) :
    Twin l d (fun i => (P i).update (V i) a (f i))
      (fun i => (Q i).update (W i) a (g i)) (fun i => w i/r i) := by
  have h₁ := terminal le_rfl (h.adjusted ha e)
  have h₂ := terminal le_rfl (j.adjusted ha m)
  simp only [one_mul,neg_mul] at h₁ h₂
  refine (h₁.sub h₂).div ((h.gain ha).add (j.gain ha)) ?_ ?_
    (h.first.positive.mono fun _ hi => hi.ne')
  · exact h.first.away.trans (IsBigO.by_pos ((h.first.pos.and j.first.pos).mono
      fun _ hi => ⟨hi.1.le,le_add_of_nonneg_right hi.2.le⟩))
  exact h.second.away.trans (IsBigO.by_pos ((h.second.pos.and j.second.pos).mono
    fun _ hi => ⟨hi.1.le,le_add_of_nonneg_right hi.2.le⟩))

theorem Pair.matching (h : Pair l a c N r d P Q) (j : Pair l a c N r d V W) (ha : a < 1)
    (e : Control l a 1 N d w f g P Q) (m : Control l a (-1) N d w f g V W)
    (hp : ∀ᶠ i in l, (P i).Y 1 = (V i).Y 1)
    (hq : ∀ᶠ i in l, (Q i).Y 1 = (W i).Y 1) :
    Twin l d f g (fun i => w i/r i) := by
  refine (h.update j ha e m).congr ?_ ?_
  · filter_upwards [h.first.pos,j.first.pos,hp] with i hi hv hh
    exact (fixed_iff _ _ hi hv).mpr hh
  filter_upwards [h.second.pos,j.second.pos,hq] with i hi hv hh
  exact (fixed_iff _ _ hi hv).mpr hh

end Patch
end Speed.Seam
end KineticCanards
