module
public import Solution.CloudMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moment bounds survive the weak limit. Continuous tests of polynomial growth pass to the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open scoped ENNReal
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {μ : ProbabilityMeasure E} {ν : ι → ProbabilityMeasure E} {f g : E → ℝ} {B : ℝ}


def mean (μ : ProbabilityMeasure E) (f : E → ℝ) := ∫ p, f p ∂μ.toMeasure

theorem weak_test (ht : Tendsto ν l (𝓝 μ)) (hf : Continuous f) (he : ∀ p, |f p| ≤ B) :
    Tendsto (fun i => mean (ν i) f) l (𝓝 (mean μ f)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf B he)

theorem weak_lower [l.NeBot] (ht : Tendsto ν l (𝓝 μ)) (hf : Continuous f)
    (hn : ∀ p, 0 ≤ f p) (he : ∀ᶠ i in l, Integrable f (ν i).toMeasure ∧ mean (ν i) f ≤ B) :
    Integrable f μ.toMeasure ∧ mean μ f ≤ B := by
  let F (n : ℕ) (p : E) := min (f p) n
  have hc (n : ℕ) : Continuous (F n) := hf.min continuous_const
  have hp (n : ℕ) (p : E) : 0 ≤ F n p := le_min (hn p) (by positivity)
  have hb (n : ℕ) (p : E) : |F n p| ≤ n := (abs_of_nonneg (hp _ _)).trans_le (min_le_right _ _)
  have hi (ν : ProbabilityMeasure E) (n : ℕ) : Integrable (F n) ν.toMeasure :=
    Integrable.of_bound (hc n).aestronglyMeasurable n (ae_of_all _ (hb n))
  have hu (n : ℕ) : mean μ (F n) ≤ B := by
    refine le_of_tendsto (weak_test ht (hc n) (hb n)) ?_
    filter_upwards [he] with i h
    exact (integral_mono (hi (ν i) n) h.1 (fun _ => min_le_left _ _)).trans h.2
  have heq : (fun p => ENNReal.ofReal (f p)) = fun p => ⨆ n, ENNReal.ofReal (F n p) := by
    funext p
    obtain ⟨n,h⟩ := exists_nat_ge (f p)
    exact le_antisymm (le_iSup_of_le n (by simp [F,min_eq_left h]))
      (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hd : (∫⁻ p, ENNReal.ofReal (f p) ∂μ.toMeasure) ≤ ENNReal.ofReal B := by
    rw [heq,lintegral_iSup (fun n => (hc n).measurable.ennreal_ofReal)
      (fun a b hab p => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hab)))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi μ n) (ae_of_all _ (hp n))]
    exact ENNReal.ofReal_le_ofReal (hu n)
  have hi' : Integrable f μ.toMeasure :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr
      (hd.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi',?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)] at hd
  exact (ENNReal.ofReal_le_ofReal_iff ((integral_nonneg (hp 0)).trans (hu 0))).mp hd

def cut (B x : ℝ) := min B (max (-B) x)

theorem cut_bound (hB : 0 < B) (x : ℝ) :
    |cut B x| ≤ B ∧ |x-cut B x| ≤ B⁻¹*x^2 := by
  unfold cut
  constructor
  · exact abs_le.mpr ⟨le_min (by linarith) (le_max_left ..),min_le_left ..⟩
  rw [le_inv_mul_iff₀ hB]
  rcases le_total x (-B) with h|h
  · rw [max_eq_left h,min_eq_right (by linarith),abs_of_nonpos (by linarith)]
    nlinarith
  rw [max_eq_right h]
  rcases le_total B x with e|e
  · rw [min_eq_left e,abs_of_nonneg (by linarith)]
    nlinarith
  rw [min_eq_right e,sub_self,abs_zero,mul_zero]
  exact sq_nonneg _

theorem mean_cut (μ : ProbabilityMeasure E) (hfc : Continuous f) (hf : Integrable f μ.toMeasure)
    (hs : Integrable (fun p => f p^2) μ.toMeasure) (he : mean μ (fun p => f p^2) ≤ B)
    (ht : 0 < t) : |mean μ f-mean μ (fun p => cut t (f p))| ≤ t⁻¹*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (inv_pos.mpr ht).le)
  unfold mean
  have hc : Integrable (fun p => cut t (f p)) μ.toMeasure :=
    Integrable.of_bound (by unfold cut; fun_prop) t (ae_of_all _ fun _ => (cut_bound ht _).1)
  rw [← integral_sub hf hc,← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (hf.sub hc).abs (hs.const_mul _) (fun p => (cut_bound ht (f p)).2))

theorem weak_test₂ [l.NeBot] (ht : Tendsto ν l (𝓝 μ)) (hf : Continuous f)
    (he : ∀ᶠ i in l, Integrable f (ν i).toMeasure ∧
      Integrable (fun p => f p^2) (ν i).toMeasure ∧ mean (ν i) (fun p => f p^2) ≤ B) :
    Tendsto (fun i => mean (ν i) f) l (𝓝 (mean μ f)) := by
  have hm := weak_lower ht (hf.pow 2) (fun p => sq_nonneg _) (he.mono fun _ hi => hi.2)
  have hi : Integrable f μ.toMeasure := by
    apply (hm.1.add (integrable_const 1)).mono' hf.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      change |f p| ≤ f p^2+1
      nlinarith [sq_abs (f p)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM,hc⟩ : ∃ M : ℝ, 0 < M ∧ M⁻¹*B < ε/3 :=
    ((eventually_gt_atTop 0).and
      ((tendsto_inv_atTop_zero.mul_const B).eventually (gt_mem_nhds
        (show (0:ℝ)*B < ε/3 by linarith)))).exists
  have hh := weak_test (f := fun p => cut M (f p)) ht (by unfold cut; fun_prop)
    (fun p => (cut_bound hM _).1)
  filter_upwards [he,Metric.tendsto_nhds.mp hh (ε/3) (by positivity)] with i h₁ h₂
  have ha := mean_cut _ hf h₁.1 h₁.2.1 h₁.2.2 hM
  have hb := mean_cut _ hf hi hm.1 hm.2 hM
  rw [Real.dist_eq] at h₂ ⊢
  rw [abs_lt] at h₂ ⊢
  rw [abs_le] at ha hb
  constructor <;> linarith

end KineticCanards.Response
