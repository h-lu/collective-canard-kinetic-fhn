module
public import Solution.AffineSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cancellation of both moving-center drifts in the kinetic generator. -/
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

variable {φ : Plane → ℝ} {F : ℝ → Plane} {s : ℝ} {p v : Plane}

theorem point_rate {M N : ℝ → ℝ}
    (hm : HasDerivAt M m t) (hn : HasDerivAt N n t) :
    HasDerivAt (fun s => point (M s) (N s)) (point m n) t := by
  have he (a b : ℝ) : point a b = a • point 1 0 + b • point 0 1 := point_axis _
  rw [he m n,show (fun s => point (M s) (N s)) =
      (fun s => M s • point 1 0 + N s • point 0 1) from funext fun _ => he _ _]
  exact (hm.smul_const _).add (hn.smul_const _)

def meanField (b a σ r m n j : ℝ) :=
  point (f m-n+σ*j) (r^2*(m+a-b*n))

theorem frame_generator (hf : Test φ) (K b a σ r m n j : ℝ) (p : Plane) :
    infinitesimal K b r σ m j (fun z => φ (frame σ r m n z)) p +
      D₁ φ (frame σ r m n p) (meanField b a σ r m n j) =
      spatial K b a (r^2) (σ^2) m φ (frame σ r m n p) := by
  have hn : stretch σ r (point 1 0) = σ • point 1 0 := by
    ext i
    fin_cases i <;> simp [stretch_eq]
  simp only [infinitesimal,frame_eq,(Probe.test hf).affine_one,(Probe.test hf).affine_two,
    hn,D₂_smul,D₂_eq hf]
  simp only [← frame_eq]
  simp only [D₁_eq,stretch_eq,drift,driftU,driftV,damp,meanField,spatial,
    point_zero,point_one,frame_zero,frame_one,U,V,f]
  ring

theorem Evolves.track_curve {w : Path} {Y : Track}
    (H : Evolves K b w Y) (i : ℕ) : Curve (Y i) :=
  ⟨fun t ht => (H.cost i t ht).full,fun f hf => (H.eqn i f hf).cont⟩

theorem Evolves.frame_deriv {w : Path} {Y : Track} {i : ℕ} {M N : ℝ → ℝ}
    (H : Evolves K b w Y) (hf : Test φ) (ht : t ∈ middle) (hm : w.x i t = M t)
    (hF : HasDerivAt (fun s => point (M s) (N s))
      (w.c i t • meanField b a w.σ w.r (M t) (N t) (input w Y i t)) t) :
    HasDerivAt (fun s => mean (Y i s) (fun z => φ (frame w.σ w.r (M s) (N s) z)))
      (w.c i t * mean (Y i t) (fun z => spatial K b a (w.r^2) (w.σ^2) (M t) φ
        (frame w.σ w.r (M t) (N t) z))) t := by
  have h := H.track_curve i
  have hp := h.affine ht hf hF (stretch w.σ w.r)
  have hv := (Probe.test hf).pull w.σ w.r (M t) (N t)
  simp only [frame_eq] at hv ⊢
  have hg := (H.eqn i _ hv).deriv t ht
  refine (hp.deriv h ht hg).congr_deriv ?_
  simp only [D₁_smul,mean_mul,generator,hm,← mul_add]
  have hq := (H.cost i _ (Ioo_subset_Icc_self ht)).full
  rw [← hq.add (gen_bound _ _ _ _ _ _ hv) ((Probe.test hf).lift₁
    ((Moderate.const _).add (Probe.linear_bound _)) (Moderate.const _))]
  exact congrArg (_ * ·) (mean_congr _ fun z => by
    simpa only [frame_eq] using frame_generator hf K b a w.σ w.r (M t) (N t) (input w Y i t) z)

end KineticCanards.Response
