module
public import Solution.ArcLimit

/-! All fast conclusions from the main family and the single uniform
Gibbs profile on the rise. In particular expansion is not an input. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards
open Gibbs

variable {K b Rm Dmax : ℝ} {A : Family}

theorem Family.main.fast (hm : A.main K b Rm)
    (hK : 128 ≤ K) (hb : 1/2 - 1/K < b ∧ b < 1/2)
    (hw : Tilt.Window K b Dmax Rm) (hg : A.g = Tilt.geometry K b Dmax)
    (hp : A.profile hK b Rm) : A.fast K b Rm := by
  intro d hd
  obtain ⟨γ,hγ,C,hC,h⟩ := Family.segments hm hK hb hw hg hp hd
  obtain ⟨e,he,hh⟩ := small_right hm.2.1 h
  refine ⟨trackingFactor γ*C,mul_pos (trackingFactor_pos hγ) hC,e,he,?_⟩
  intro a ha R hR s u v hc
  have hs := h.mono (fun _ h => h a ha R hR s u v hc)
  have hl := Family.slow_of_passage hK hb hm hw hg ha hR hd hc
    (hs.mono (fun _ S => ⟨S.radius,S.passage⟩))
  refine ⟨_,_,hl,?_,?_⟩
  · intro ε hε
    have S := hh ε hε a ha R hR s u v hc
    exact ⟨S.radius,S.passage⟩
  rintro rfl
  obtain ⟨c,hc',hexp⟩ := Family.expand_limit hm hb hw hg ha hR hd hc hs hl
  exact ⟨c,hc',small_right he.1 hexp⟩

theorem Family.main.joint_witness (hm : A.main K b Rm)
    (hK : 128 ≤ K) (hb : 1/2 - 1/K < b ∧ b < 1/2)
    (hw : Tilt.Window K b Dmax Rm) (hg : A.g = Tilt.geometry K b Dmax)
    (hp : A.profile hK b Rm) :
    A.trim.main K b Rm ∧ A.trim.fast K b Rm ∧ A.trim.contrast K b Rm :=
  ⟨Family.trim_main hm,Family.trim_fast (hm.fast hK hb hw hg hp),
    Family.contrast_on_trim hK hb hm⟩

end KineticCanards
