module
public import Solution.ResponseMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A common threshold removes saturation, and the resulting first-moment equations close exactly. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable {w : Path} {μ : Track} {i : ℕ}


def Uncut (w : Path) (μ : Track) :=
  ∀ i, ∀ s ∈ seg, input w μ i s = w.σ*mean (μ i s) (cubic w.σ (w.x i s))

theorem uncut_small (B : ℝ) : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ x, |x| ≤ B →
    ∀ r, ∀ μ : ProbabilityMeasure Plane, Costs r μ →
      feedbackLaw σ x μ = σ*mean μ (cubic σ x) := by
  have ht : Continuous (fun σ : ℝ => |σ| * (B*ceiling 2+|σ/3| * ceiling 3)) := by fun_prop
  filter_upwards [ht.continuousAt.eventually (ge_mem_nhds (by
    simp : |(0:ℝ)| * (B*ceiling 2+|(0:ℝ)/3| * ceiling 3) < 1))] with σ hs
  intro x hx r μ hμ
  unfold feedbackLaw
  apply sat_eq
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((hμ.cubic_le x σ).trans
    (add_le_add (mul_le_mul_of_nonneg_right hx (ceiling_pos _).le) le_rfl)) (abs_nonneg _)).trans hs

theorem linear_gen (L : Plane →L[ℝ] ℝ) (K b r σ x j : ℝ) (p : Plane) :
    infinitesimal K b r σ x j L p = L (drift K b r σ x j p) := by
  have he : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
  simp [infinitesimal,D₁,D₂,he]

def A₀ (μ : Track) (i : ℕ) (t : ℝ) := mean (μ i t) U
def A₁ (μ : Track) (i : ℕ) (t : ℝ) := mean (μ i t) V
def energy (μ : Track) (i : ℕ) (t : ℝ) := A₀ μ i t^2+A₁ μ i t^2

namespace Evolves
variable (H : Evolves K b w μ)
include H

theorem full (i : ℕ) (ht : t ∈ seg) : Full (μ i t) := (H.cost _ _ ht).full

theorem first (h : Uncut w μ) (i : ℕ) :
    Runs (w.c i) (A₀ μ i) (fun t => -(K-1+w.x i t^2)*A₀ μ i t-w.r*A₁ μ i t) := by
  have hh := H.eqn i U probeU
  refine ⟨hh.cont,fun t ht => (hh.deriv _ ht).congr_deriv ?_⟩
  have hf := H.full i (Ioo_subset_Icc_self ht)
  have he : generator K b w μ i t U =
      fun p => -(K-1+w.x i t^2)*U p + w.σ*cubic w.σ (w.x i t) p-input w μ i t-w.r*V p := by
    ext p
    rw [generator,show U = ⇑(axis 0) from rfl,linear_gen]
    change driftU K w.σ (w.x i t) (input w μ i t) (p 0) (w.r*p 1) =
      -(K-1+w.x i t^2)*p 0 + w.σ*cubic w.σ (w.x i t) p-input w μ i t-w.r*p 1
    unfold driftU damp cubic Poisson.H
    dsimp
    ring
  have huv := (Moderate.const (-(K-1+w.x i t^2))).mul probeU.basic
  have hcv : Moderate (cubic w.σ (w.x i t)) := cubic_bound Moderate.identity (Moderate.const _) _
  have hh' := (Moderate.const w.σ).mul hcv
  rw [he,hf.sub ((huv.add hh').sub (Moderate.const _)) ((Moderate.const _).mul probeV.basic),
    hf.sub (huv.add hh') (Moderate.const _),hf.add huv hh',mean_mul,mean_mul,mean_mul,
    mean_const,h _ _ (Ioo_subset_Icc_self ht),add_sub_cancel_right]
  rfl

theorem second (i : ℕ) :
    Runs (w.c i) (A₁ μ i) (fun t => w.r*A₀ μ i t-w.r^2*b*A₁ μ i t) := by
  have hh := H.eqn i V probeV
  refine ⟨hh.cont,fun t ht => (hh.deriv _ ht).congr_deriv ?_⟩
  have hf := H.full i (Ioo_subset_Icc_self ht)
  have he : generator K b w μ i t V =
      fun p => w.r*U p-w.r^2*b*V p := by
    ext p
    rw [generator,show V = ⇑(axis 1) from rfl,linear_gen]
    rfl
  rw [he,hf.sub ((Moderate.const _).mul probeU.basic) ((Moderate.const _).mul probeV.basic),
    mean_mul,mean_mul]
  rfl

theorem energy_bound (hr : 0 < w.r) : BoundedAbove (energy μ) := by
  refine ⟨ceiling 1^2+(4*ceiling 1/w.r)^2,fun i t ht => ?_⟩
  have hh := H.cost i t ht
  have hu : |A₀ μ i t| ≤ ceiling 1 :=
    (mean_abs ..).trans (by simpa only [pow_one] using hh.voltage 1)
  have hv : |A₁ μ i t| ≤ 4*ceiling 1/w.r := by
    rw [le_div_iff₀ hr,mul_comm,← abs_of_pos hr,← abs_mul,A₁,← mean_mul]
    exact (mean_abs ..).trans (by simpa only [pow_one] using hh.recovery hr 1)
  exact add_le_add (sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2)
    (sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2)

end Evolves
end KineticCanards.Response
