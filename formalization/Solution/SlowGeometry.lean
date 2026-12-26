module

public import Solution.Geometry
public import Solution.RestPoint
import Mathlib.Tactic.Linarith

/-! The sign and finiteness of the limiting slow time on both open arcs. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

theorem integral_pos_on_interval {u v : ℝ} {g : ℝ → ℝ} (huv : u < v)
    (hi : IntegrableOn g (Icc u v)) (hp : ∀ z ∈ Icc u v, 0 < g z) :
    0 < ∫ z in Icc u v, g z := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc fun z hz => (hp z hz).le) hi]
  have h : Icc u v ⊆ Function.support g := fun z hz => (hp z hz).ne'
  rw [inter_eq_self_of_subset_right h, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)

namespace Tilt
def drift (K b D z : ℝ) := z - b * rise K D z

def rate (K b D z : ℝ) := tangent K D z / drift K b D z

def reference (K D z : ℝ) := graph K D (fold K D + z)

@[simp] theorem drift_zero (K b D : ℝ) : drift K b D 0 = 0 := by simp [drift]

theorem reference_eq (K D z : ℝ) : reference K D z = rise K D z + height K D := by
  simp [reference,rise]

theorem reference_deriv {K : ℝ} (hK : 128 ≤ K) (D z : ℝ) :
    HasDerivAt (reference K D) (tangent K D z) z := by
  rw [show reference K D = fun p => rise K D p + height K D from funext (reference_eq _ _)]
  exact (rise_deriv hK D z).add_const _

theorem drift_continuous {K : ℝ} (hK : 128 ≤ K) (b D : ℝ) : Continuous (drift K b D) :=
  continuous_id'.sub (continuous_const.mul (rise_continuous hK D))

variable {K b D Rm u v : ℝ}

theorem Shape.drift_mono (hs : Shape K D Rm) (hK : 128 ≤ K)
    (hb : 0 < b ∧ b < 1/2) :
    StrictMonoOn (drift K b D) (Icc (-1 : ℝ) Rm) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (drift_continuous hK b D).continuousOn
  intro z hz
  have H : HasDerivAt (drift K b D) (1 - b * tangent K D z) z :=
    (hasDerivAt_id' z).sub ((rise_deriv hK D z).const_mul b)
  rw [H.deriv]
  linarith [hb.2, mul_lt_mul_of_pos_left (hs.upper z (interior_subset hz)) hb.1]

/-- The two compact intervals are separated from the fold. -/
def OnSide (Rm u v : ℝ) : Prop :=
  u < v ∧ ((-1 < u ∧ v < 0) ∨ (0 < u ∧ v ≤ Rm))

theorem Shape.sign (hs : Shape K D Rm) (hK : 128 ≤ K)
    (hb : 0 < b ∧ b < 1/2) (hRm : 0 < Rm) (harc : OnSide Rm u v) :
    ∀ z ∈ Icc u v, drift K b D z ≠ 0 ∧ 0 < rate K b D z := by
  have hm := hs.drift_mono hK hb
  have hzero : (0:ℝ) ∈ Icc (-1) Rm := ⟨by norm_num,hRm.le⟩
  rintro z ⟨h₁,h₂⟩
  rcases harc.2 with hl | hr
  · have hz := h₂.trans_lt hl.2
    have hm' := hm ⟨hl.1.le.trans h₁, hz.le.trans hRm.le⟩ hzero hz
    rw [drift_zero] at hm'
    exact ⟨hm'.ne, div_pos_of_neg_of_neg (hs.tangent_neg hK ⟨hl.1.le.trans h₁,hz⟩) hm'⟩
  · have hz := hr.1.trans_le h₁
    have hm' := hm hzero ⟨by linarith, h₂.trans hr.2⟩ hz
    rw [drift_zero] at hm'
    exact ⟨hm'.ne', div_pos (hs.tangent_pos hK ⟨hz,h₂.trans hr.2⟩) hm'⟩

theorem Shape.reference_injOn (hs : Shape K D Rm) (hK : 128 ≤ K)
    (harc : OnSide Rm u v) : InjOn (reference K D) (Icc u v) := by
  intro x hx y hy he
  rw [reference_eq,reference_eq,add_left_inj] at he
  rcases harc.2 with hl | hr
  · exact (hs.rise_neg_anti hK).injOn (Icc_subset_Icc hl.1.le hl.2.le hx)
      (Icc_subset_Icc hl.1.le hl.2.le hy) he
  · exact (hs.rise_pos_mono hK).injOn (Icc_subset_Icc hr.1.le hr.2 hx)
      (Icc_subset_Icc hr.1.le hr.2 hy) he

theorem Shape.integral_pos (hs : Shape K D Rm) (hK : 128 ≤ K)
    (hb : 0 < b ∧ b < 1/2) (hRm : 0 < Rm) (harc : OnSide Rm u v) :
    IntegrableOn (rate K b D) (Icc u v) ∧
    0 < ∫ z in Icc u v, rate K b D z := by
  have h := hs.sign hK hb hRm harc
  have hc : ContinuousOn (rate K b D) (Icc u v) := (tangent_continuous hK D).continuousOn.div
    (drift_continuous hK b D).continuousOn (fun z hz => (h z hz).1)
  have hi : IntegrableOn (rate K b D) (Icc u v) := hc.integrableOn_Icc
  exact ⟨hi,integral_pos_on_interval harc.1 hi fun z hz => (h z hz).2⟩

theorem Shape.onSide_of_interiorArc (hs : Shape K D Rm) (hK : 128 ≤ K)
    {A : Family} {side : Side} {a R d : ℝ} (hR : R ∈ Ioc 0 Rm) (hd : 0 < d)
    (hl : A.g.L (A.g.star a) R = landing K D R)
    (h : A.interiorArc side a R u v d) : OnSide Rm u v ∧ d < R := by
  have h₁ := h.1
  have h₂ := h.2
  cases side with
  | left =>
    change -A.g.L (A.g.star a) R + d ≤ u ∧ v ≤ -d at h₂
    rw [hl] at h₂
    have h₃ := (hs.landing_spec hK hR).1.2
    exact ⟨⟨h₁, Or.inl ⟨by linarith, by linarith⟩⟩, by linarith [hs.landing_lt hK hR]⟩
  | middle =>
    change d ≤ u ∧ v ≤ R - d at h₂
    exact ⟨⟨h₁, Or.inr ⟨by linarith, by linarith [hR.2]⟩⟩, by linarith⟩

end Tilt
end KineticCanards
