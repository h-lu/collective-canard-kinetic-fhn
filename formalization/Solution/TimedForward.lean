module
public import Solution.TimeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weak extension and exact positive-time reachability of each fitted piece. -/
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

variable {R r h d e : ℝ} {j : Stage} {n : ℕ} {J I : Drive}

variable {c g f : ℝ → ℝ} {μ ν : ℝ → Law} {a ε D T m u v : ℝ}

theorem primitive_sub (hg : Continuous g) (s t : ℝ) :
    integralPath g t-integralPath g s = ∫ u in s..t, g u := by
  unfold integralPath
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 s)
    (hg.intervalIntegrable s t),add_sub_cancel_left]

namespace Timed
variable (H : Timed K b a ε D c μ)
include H

theorem extension_primitive (he : μ 1 = ν 0) (hf : FP K b a ε D (Ici 0) ν)
    {φ : Plane → ℝ} (hφ : Test φ)
    (hg : Continuous g) (h : ∀ t ≥ 0, g t = source K b a ε D φ (append c μ ν t))
    (ht : 0 ≤ t) :
    observable (append c μ ν) φ t-observable (append c μ ν) φ 0 = integralPath g t := by
  rcases le_total t (total c) with hh|hh
  · exact H.primitive ν hφ hg h ⟨ht,hh⟩
  have h₀ := H.primitive ν hφ hg h (right_mem_Icc.mpr H.timer.positive.le)
  suffices hv : observable (append c μ ν) φ t-observable (append c μ ν) φ (total c) =
      integralPath g t - integralPath g (total c) by linarith only [hv,h₀]
  rw [primitive_sub hg]
  have hu := hf.evolves (.forward 0) hφ 0 (mem_Ici.mpr le_rfl)
    (t-total c) (sub_nonneg.mpr hh)
  rw [observable,observable,append_right he H.timer hh,append_right he H.timer le_rfl,sub_self]
  refine hu.trans ?_
  have hr := intervalIntegral.integral_comp_sub_right
    (a := total c) (b := t) (fun u => source K b a ε D φ (ν u)) (total c)
  rw [sub_self] at hr
  refine hr.symm.trans (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hh]
  intro u hu
  rw [h u (H.timer.positive.le.trans hu.1),append_right he H.timer hu.1]

theorem extension (he : μ 1 = ν 0) (hf : FP K b a ε D (Ici 0) ν) :
    FP K b a ε D (Ici 0) (append c μ ν) := by
  have hc := H.append_cont he hf
  refine LinearFP.fp ⟨hc,fun φ hφ => ?_⟩
  have hg : ContinuousOn (fun t => source K b a ε D φ (append c μ ν t)) (Ici 0) :=
    hφ.spatial_continuous hc _ _ _ _ _
  obtain ⟨G,hG,hq⟩ := (TimeDomain.forward 0).extend hg
  intro s hs t ht
  have hh := H.extension_primitive he hf hφ hG (fun _ ht' => hq ht') (t := t) ht
  have hi := H.extension_primitive he hf hφ hG (fun _ ht' => hq ht') (t := s) hs
  refine Eq.trans ?_ ((primitive_sub hG s t).trans
    (intervalIntegral.integral_congr (hq.mono (ordConnected_Ici.uIcc_subset hs ht))))
  linarith only [hh,hi]

theorem traverse (hw : wellPosed K b a ε D) (hf : FP K b a ε D (Ici 0) ν)
    (he : ν 0 = μ 0) (hs : s ∈ seg) : ν (stamp c s) = μ s := by
  obtain ⟨ξ,hξ,hg,_⟩ := hw (μ 1)
  have hu := forward_eq hw hf (H.extension hξ.symm hg) (he.trans (append_zero H.timer).symm)
  exact (hu (H.timer.mem hs).1).trans (append_stamp H.timer hs)

theorem reach (hw : wellPosed K b a ε D) : Reaches K b a ε D (μ 0) (μ 1) := by
  obtain ⟨ξ,hξ,hg,_⟩ := hw (μ 0)
  exact ⟨ξ,hξ,hg,total c,H.timer.positive,by
    simpa using H.traverse hw hg hξ (by simp : (1:ℝ) ∈ seg)⟩

end Timed
end KineticCanards.Circuit
