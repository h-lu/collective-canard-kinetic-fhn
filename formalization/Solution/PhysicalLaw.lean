module
public import Solution.TwoLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restore physical means and fluctuation scales to a centered law. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable {μ ν : ProbabilityMeasure Plane} {γ : ProbabilityMeasure Duo}
variable {m n a c τ : ℝ}

open scoped ENNReal

section
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {π₀ : ProbabilityMeasure E} {f g : E → Plane}

theorem norm_plane_sq (p : Plane) : ‖p‖^2 = p 0^2 + p 1^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

theorem Full.memPlane (H : Full π₀) (hf : Moderate f) : MemLp f 2 π₀.toMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hf.cont.aestronglyMeasurable).mpr
  simp only [norm_plane_sq]
  exact H.val (((hf.coord 0).pow 2).add ((hf.coord 1).pow 2))

theorem rms_plane_eq (H : Full π₀) (hf : Moderate f) :
    (rms π₀.toMeasure f)^2 =
      mean π₀ (fun p => f p 0^2) + mean π₀ (fun p => f p 1^2) := by
  rw [← H.add ((hf.coord 0).pow 2) ((hf.coord 1).pow 2)]
  simp only [← norm_plane_sq,mean,rms,
    (H.memPlane hf).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have he : (2:ℝ≥0∞).toReal = 2 := by norm_num
  rw [he,← one_div,← sqrt_eq_rpow,ENNReal.toReal_ofReal (sqrt_nonneg _),
    sq_sqrt (integral_nonneg fun _ => by positivity)]
  simp

theorem Full.w₂_square {M N : Law} (H : Full π₀) (hf : Moderate f) (hg : Moderate g)
    (hM : M.val = π₀.toMeasure.map f) (hN : N.val = π₀.toMeasure.map g) :
    (W₂ M N)^2 ≤ mean π₀ (fun p => (f p 0-g p 0)^2) +
      mean π₀ (fun p => (f p 1-g p 1)^2) := by
  have hw := w₂_map_rms_le (H.memPlane hf) (H.memPlane hg) hM hN
  exact (pow_le_pow_left₀ (w₂_nonneg _ _) hw 2).trans_eq (rms_plane_eq H (hf.sub hg))

end

def frame (σ r m n : ℝ) (p : Plane) := point (m+σ*U p) (n+σ*r*V p)

theorem frame_mod (σ r m n : ℝ) : Moderate (frame σ r m n) :=
  ((Moderate.const m).add ((Moderate.const σ).mul probeU.basic)).plane
    ((Moderate.const n).add ((Moderate.const (σ*r)).mul probeV.basic))

@[simp] theorem frame_zero (σ r m n : ℝ) (p : Plane) : frame σ r m n p 0 = m+σ*U p := by
  simp [frame,point]

@[simp] theorem frame_one (σ r m n : ℝ) (p : Plane) : frame σ r m n p 1 = n+σ*r*V p := by
  simp [frame,point]

open Classical in
def project (μ : ProbabilityMeasure Plane) (σ r m n : ℝ) : Law :=
  if h : Full μ then lawOf (h.memPlane (frame_mod σ r m n))
  else lawOf (P := μ.toMeasure) (memLp_const 0)

theorem Full.project_val (h : Full μ) (σ r m n : ℝ) :
    (project μ σ r m n).val = μ.toMeasure.map (frame σ r m n) := by
  rw [project,dite_eq_left h]
  rfl

theorem Full.project_map {T : Duo → Plane} (h : Full μ)
    (hT : MeasurePreserving T γ.toMeasure μ.toMeasure) (σ r m n : ℝ) :
    (project μ σ r m n).val = γ.toMeasure.map (fun p => frame σ r m n (T p)) := by
  rw [h.project_val,← hT.map_eq,Measure.map_map (frame_mod ..).cont.measurable hT.measurable]
  rfl

theorem Full.project_mean (h : Full μ) (σ r m n : ℝ) {f : Plane → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂(project μ σ r m n).val) = mean μ (fun p => f (frame σ r m n p)) := by
  rw [h.project_val,integral_map (frame_mod ..).cont.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem Full.project_x (h : Full μ) (hu : mean μ U = 0) (σ r m n : ℝ) :
    KineticCanards.x (project μ σ r m n) = m := by
  rw [KineticCanards.x,h.project_mean _ _ _ _ (coordinate_lipschitz 0).continuous]
  simp only [frame_zero,h.add (Moderate.const _) ((Moderate.const _).mul probeU.basic),
    mean_const,mean_mul,hu,mul_zero,add_zero]

theorem Full.project_y (h : Full μ) (hv : mean μ V = 0) (σ r m n : ℝ) :
    KineticCanards.y (project μ σ r m n) = n := by
  rw [KineticCanards.y,h.project_mean _ _ _ _ (coordinate_lipschitz 1).continuous]
  simp only [frame_one,h.add (Moderate.const _) ((Moderate.const _).mul probeV.basic),
    mean_const,mean_mul,hv,mul_zero,add_zero]

end KineticCanards.Response
