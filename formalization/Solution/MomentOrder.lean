module
public import Solution.MixedAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Initial bounds at fixed recovery scale and paired estimates for the equilibrium terms. -/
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


theorem Local.add (h : Local l M) (g : Local l N) : Local l (fun p f => M p f+N p f) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := g
  refine ⟨fun y => |d y|+|e y|,(hd.trans (IsBigO.by_abs ?_)).add (he.trans (IsBigO.by_abs ?_))⟩
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_right (abs_nonneg _)
  exact Eventually.of_forall fun _ => le_add_of_nonneg_left (abs_nonneg _)

theorem OnTests.restrict (h : OnTests (zone l) M W) (hw : W =O[zone l] fun _ => (1:ℝ)) : Local l M :=
  (h.trans hw).local_one

theorem Close.reference (H : Close l K b X Y d) :
    Similar (zone l) (lift d) (ref K X) (ref K Y) (fun _ => 1) := by
  unfold ref
  simp only [Reference.law_eq]
  exact Reference.parameter H.params.strong (Poisson.constant 1) H.env
theorem Close.reference₁ (H : Close l K b X Y d) :
    Similar (zone l) (lift d) (ref₁ K X) (ref₁ K Y) (fun _ => 1) :=
  Reference.parameter H.params.strong (Reference.regular_diff H.params.strong _ (Poisson.constant 1)) H.env
theorem Close.reference₂ (H : Close l K b X Y d) :
    Similar (zone l) (lift d) (ref₂ K X) (ref₂ K Y) (fun _ => 1) :=
  Reference.parameter H.params.strong (Reference.regular_diff H.params.strong _
    (Reference.regular_diff H.params.strong _ (Poisson.constant 1))) H.env

theorem Good.self (H : Good l K b X) : Close l K b X X d := by
  refine ⟨H,H,.rfl,?_,?_,?_⟩
  · simpa only [sub_self] using isBigO_zero (E' := ℝ) d l
  · simpa only [sub_self] using isBigO_zero (E' := ℝ) (lift d) (zone l)
  apply (isBigO_zero (lift d) (zone l)).congr' _ .rfl
  exact H.pos.mono fun p h => by change (0:ℝ) = ratio X X p - 1; rw [ratio,div_self h.ne',sub_self]

theorem Good.reference (H : Good l K b X) :
    OnTests (zone l) (ref K X) (fun _ => 1) := (H.self (d := fun _ => 0)).reference.fst
theorem Good.reference₁ (H : Good l K b X) :
    OnTests (zone l) (ref₁ K X) (fun _ => 1) := (H.self (d := fun _ => 0)).reference₁.fst
theorem Good.reference₂ (H : Good l K b X) :
    OnTests (zone l) (ref₂ K X) (fun _ => 1) := (H.self (d := fun _ => 0)).reference₂.fst

theorem Good.V_initial (H : Good l K b X) :
    Scale (zone l) (marginal K b X) (fun _ => V) (fun p => (lift (root X) p)⁻¹) := by
  have hm := H.recovery.left (isBigO_refl (fun p => (lift (root X) p)⁻¹) _)
  simp only [mul_one] at hm
  refine hm.congr ?_
  filter_upwards [(initial l).eventually H.positive] with p hp
  exact fun z => inv_mul_cancel_left₀ hp.ne' _

theorem Good.local_mix (H : Good l K b X) (n : ℕ) :
    OnTests (zone l) (mix K b X n) (lift (fun y => (root X y)⁻¹^n)) :=
  H.voltage.mixed_test (H.V_initial.pow n)

theorem Good.local_eta (H : Good l K b X) (n : ℕ) :
    OnTests (zone l) (eta K b X n) (lift (fun y => (root X y)⁻¹^n)) :=
  (H.local_mix n).sub (H.reference.mul ((H.local_mix n).apply (Nice.const 1)))

theorem Good.gamma (H : Good l K b X) :
    OnTests (zone l) (mix K b X 0) (fun _ => 1) := by simpa [lift] using! H.local_mix 0

theorem Good.mix_one (H : Good l K b X)
    (hv : (fun p => mean (marginal K b X p) (fun z => V z^2)) =O[zone l]
      (fun p => lift d p^2)) :
    OnTests (zone l) (mix K b X 1) (lift d) := by
  unfold mix
  simpa only [pow_one] using H.voltage.mixed (Z := fun _ => V)
    (Eventually.of_forall fun _ => probeV.basic) hv

theorem Good.zeroth (H : Good l K b X) :
    OnTests (zone l) (eta K b X 0) (fun _ => 1) := by simpa [lift] using! H.local_eta 0

end KineticCanards.Response
