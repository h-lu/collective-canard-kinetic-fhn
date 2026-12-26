module
public import Solution.FastRepulsion
public import Solution.ArcSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The calibrated reference law is used once per phase. A single approximation
to it gives stationary laws on both specified recovery fibres.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Gibbs

variable {K D b a m γ r : ℝ} {s : Side}

def base (hK : 128 ≤ K) (hd : 0 < D) (m : ℝ) :=
  joint hK hd m (ζ := Measure.dirac (Tilt.graph K D m)) (memLp_dirac (by finiteness))

@[simp] theorem base_recovery (hK : 128 ≤ K) (hd : 0 < D) (m : ℝ) :
    recovery (base hK hd m) = Measure.dirac (Tilt.graph K D m) := joint_recovery hK hd _ _

@[simp] theorem base_mean (hK : 128 ≤ K) (hd : 0 < D) (m : ℝ) :
    x (base hK hd m) = m :=
  joint_fixed hK hd m _ ((fixed_dirac hK hd m).mpr rfl)

theorem base_stationary (hK : 128 ≤ K) (hd : 0 < D) (m b a : ℝ) :
    FP K b a 0 D univ (fun _ => base hK hd m) ∧ conditionalGibbs K D (base hK hd m) :=
  ⟨joint_stationary hK hd b a m _ ((fixed_dirac hK hd m).mpr rfl),
    joint_conditional hK hd m _ ((fixed_dirac hK hd m).mpr rfl)⟩

def trackingFactor (γ : ℝ) := 3 + 2 / (γ/2)

theorem trackingFactor_pos (h : 0 < γ) : 0 < trackingFactor γ := by
  unfold trackingFactor
  positivity

variable {hK : 128 ≤ K} {hd : 0 < D}
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)
    {μ : Law} {B : ℝ}

theorem close_stationary (h : Regular s K D m γ r)
    (hs : 4*B ≤ γ*r) (hμ : W₂ μ (base hK hd m) ≤ B)
    (hsp : spread ζ (Tilt.graph K D m) ≤ B) :
    ∃ n, fixedMean K D n ζ ∧ Feedback s K D ζ n (γ/2) (r/2) ∧
      |n-m| ≤ B / (γ/2) ∧ W₂ μ (joint hK hd n hζ) ≤ trackingFactor γ * B := by
  obtain ⟨n,hn,hb,hf⟩ := nearby_root hK hd hζ h (by linarith)
  have he := hb.trans (div_le_div_of_nonneg_right hsp (half_pos h.pos).le)
  refine ⟨n,hn,hf,he,?_⟩
  have hl : W₂ (joint hK hd n hζ) (base hK hd m) ≤ 2*|n-m| + 2*spread ζ (Tilt.graph K D m) :=
    joint_dirac_le hK hd hζ _ _ _
  apply (w₂_triangle μ (base hK hd m) _).trans
  rw [w₂_comm (base hK hd m),trackingFactor,add_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith

include hζ in
theorem close_fibre (hK : 128 ≤ K) (hd : 0 < D) (b a : ℝ) (h : Regular s K D m γ r)
    (hs : 4*spread ζ (Tilt.graph K D m) ≤ γ*r) :
    ∃ q : Law, recovery q = ζ ∧ conditionalGibbs K D q ∧ FP K b a 0 D univ (fun _ => q) ∧
      Feedback s K D ζ (x q) (γ/2) (r/2) ∧
      |x q-m| + W₂ q (base hK hd m) ≤ (2 + 3/(γ/2)) * spread ζ (Tilt.graph K D m) := by
  obtain ⟨n,hn,hb,hf⟩ := nearby_root hK hd hζ h hs
  refine ⟨joint hK hd n hζ,joint_recovery hK hd _ _,joint_conditional hK hd _ _ hn,
    joint_stationary hK hd _ _ _ _ hn,?_⟩
  rw [joint_fixed hK hd _ _ hn]
  refine ⟨hf,?_⟩
  have hl : W₂ (joint hK hd n hζ) (base hK hd m) ≤ 2*|n-m| + 2*spread ζ (Tilt.graph K D m) :=
    joint_dirac_le hK hd hζ _ _ _
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith

variable (H : Fast.Sync hK hd b a) (hw : wellPosed K b a 0 D)
include H hw

include hζ in
theorem tracks_of_close {C ε : ℝ} (h : Regular s K D m γ r)
    (hs : 4 * (C * Real.sqrt (ε*D)) ≤ γ*r)
    (hμ : W₂ μ (base hK hd m) ≤ C * Real.sqrt (ε*D))
    (hsp : spread ζ (Tilt.graph K D m) ≤ C * Real.sqrt (ε*D)) :
    tracks s K b a ε D (trackingFactor γ*C) μ ζ := by
  obtain ⟨n,hn,hf,_,he⟩ := close_stationary hζ h hs hμ hsp
  refine ⟨joint hK hd n hζ,joint_recovery hK hd _ _,joint_stationary hK hd _ _ _ _ hn,
    joint_conditional hK hd _ _ hn,by rwa [mul_assoc],?_,?_⟩
  · rintro rfl
    exact H.attracting_left hζ hf hn ⟨half_pos h.pos,by linarith [h.small]⟩ (half_pos h.radius)
  · rintro rfl
    exact H.unstable_middle hζ hf hn (half_pos h.pos) hw (half_pos h.radius)

theorem both_fibres {C ε : ℝ} (h : Regular s K D m γ r)
    (hs : 4 * (C * Real.sqrt (ε*D)) ≤ γ*r)
    (hμ : W₂ μ (base hK hd m) ≤ C * Real.sqrt (ε*D)) :
    tracks s K b a ε D (trackingFactor γ*C) μ (recovery μ) ∧
    tracks s K b a ε D (trackingFactor γ*C) μ (Measure.dirac (y μ)) := by
  let _ := recovery_probability μ
  exact ⟨tracks_of_close (recovery_memLp μ) H hw h hs hμ
      ((spread_le (base_recovery _ _ _)).trans hμ),
    tracks_of_close (memLp_dirac (by finiteness)) H hw h hs hμ
      ((spread_mean_le (base_recovery _ _ _)).trans hμ)⟩

end KineticCanards.Gibbs
