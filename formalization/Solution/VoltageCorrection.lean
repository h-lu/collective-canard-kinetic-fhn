module

public import Solution.GibbsGraph
public import Solution.EvenDescent
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Zero flux in the signed coordinates of §2.3. The zeroth and first tests
give exact identities for the graph correction and its zero-noise trace.
All boundary terms vanish by integrability of the primitive and derivative.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt

theorem density_deriv (K σ x h u : ℝ) :
    HasDerivAt (density K ((σ,x),h))
      ((h - (K - 1 + x ^ 2) * u - σ * x * u ^ 2 - σ ^ 2 / 3 * u ^ 3) *
        density K ((σ,x),h) u) u := by
  have hd := hasDerivAt_id' u
  have h₁ := hd.const_mul h
  have h₂ := ((hd.pow 2).const_mul (K - 1 + x ^ 2)).div_const 2
  have h₃ := ((hd.pow 3).const_mul (σ * x)).div_const 3
  have h₄ := ((hd.pow 4).const_mul (σ ^ 2)).div_const 12
  unfold density
  simp_rw [logDensity_eq]
  convert! (((h₁.sub h₂).sub h₃).sub h₄).exp using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

theorem zero_flux {K : ℝ} (hK : 128 ≤ K) (σ x h : ℝ) :
    let z : Param := ((σ,x),h)
    h * moment K 0 z - (K - 1 + x ^ 2) * moment K 1 z -
      σ * x * moment K 2 z - σ ^ 2 / 3 * moment K 3 z = 0 := by
  let z : Param := ((σ,x),h)
  let g := fun u => h * term K 0 z u - (K - 1 + x ^ 2) * term K 1 z u -
    σ * x * term K 2 z u - σ ^ 2 / 3 * term K 3 z u
  have hd (u : ℝ) : HasDerivAt (density K z) (g u) u := by
    convert! density_deriv K σ x h u using 1
    dsimp only [g, z, term]
    ring
  have hi (n : ℕ) (a : ℝ) := (integrable_term hK n z).const_mul a
  have h₁ := (hi 0 h).sub' (hi 1 (K - 1 + x ^ 2))
  have h₂ := h₁.sub' (hi 2 (σ * x))
  have e := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (h₂.sub (hi 3 (σ ^ 2 / 3))) (integrable_density hK z)
  unfold g at e
  rw [integral_sub h₂ (hi _ _), integral_sub h₁ (hi _ _),
    integral_sub (hi _ _) (hi _ _)] at e
  simp only [integral_const_mul] at e
  exact e

theorem gaussian_trace {K : ℝ} (hK : 128 ≤ K) (x : ℝ) :
    moment K 0 ((0,x),0) = (K - 1 + x ^ 2) * moment K 2 ((0,x),0) := by
  let z : Param := ((0,x),0)
  let g := fun u => term K 0 z u - (K - 1 + x ^ 2) * term K 2 z u
  have hd (u : ℝ) : HasDerivAt (term K 1 z) (g u) u := by
    have h := (hasDerivAt_id' u).mul (density_deriv K 0 x 0 u)
    unfold term
    simp only [pow_one]
    convert! h using 1
    dsimp only [g, z, term]
    ring
  have h₀ := integrable_term hK 0 z
  have h₂ := (integrable_term hK 2 z).const_mul (K - 1 + x ^ 2)
  have e := integral_eq_zero_of_hasDerivAt_of_integrable hd (h₀.sub h₂) (integrable_term hK 1 z)
  unfold g at e
  rw [integral_sub h₀ h₂, integral_const_mul, sub_eq_zero] at e
  exact e

def centered (K : ℝ) (n : ℕ) (p : ℝ × ℝ) := moment K n (p,center K p)

def correction (K : ℝ) (p : ℝ × ℝ) :=
  (-p.2 * centered K 2 p - p.1 / 3 * centered K 3 p) / centered K 0 p

theorem centered_smooth {K : ℝ} (hK : 128 ≤ K) (n : ℕ) : ContDiff ℝ ∞ (centered K n) :=
  (moment_smooth hK n).comp (contDiff_id.prodMk (center_smooth hK))

theorem centered_pos {K : ℝ} (hK : 128 ≤ K) (p : ℝ × ℝ) :
    0 < centered K 0 p := even_moment_pos hK 0 _

theorem correction_smooth {K : ℝ} (hK : 128 ≤ K) : ContDiff ℝ ∞ (correction K) := by
  have h := centered_smooth hK
  unfold correction
  apply ContDiff.div _ (h 0) (fun p => (centered_pos hK p).ne')
  fun_prop

theorem correction_even {K : ℝ} (hK : 128 ≤ K) : EvenDescent.EvenFirst (correction K) := by
  intro s x
  simp only [correction, centered, center_neg hK, reflect_moment]
  ring

theorem center_correction {K : ℝ} (hK : 128 ≤ K) (σ x : ℝ) :
    center K (σ,x) = -σ * correction K (σ,x) := by
  have h := zero_flux hK σ x (center K (σ,x))
  dsimp only at h
  rw [center_eq hK] at h
  have hn := (centered_pos hK (σ,x)).ne'
  unfold correction
  dsimp only
  rw [← mul_div_assoc, eq_div_iff hn]
  unfold centered
  linarith

theorem signedGraph_eq {K : ℝ} (hK : 128 ≤ K) (σ x : ℝ) :
    signedGraph K (σ,x) = f x + σ ^ 2 * correction K (σ,x) := by
  simp only [signedGraph, center_correction hK]
  ring

theorem correction_zero {K : ℝ} (hK : 128 ≤ K) (x : ℝ) :
    correction K (0,x) = -x / (K - 1 + x ^ 2) := by
  have hk : 0 < K - 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hm : 0 < moment K 2 ((0,x),0) := even_moment_pos hK 1 _
  simp only [correction, centered, center_zero hK, zero_div, zero_mul, sub_zero,
    gaussian_trace hK]
  field_simp

theorem graph_smooth {K : ℝ} (hK : 128 ≤ K) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => graph K p.1 p.2) EvenDescent.half :=
  EvenDescent.lift_smooth (signedGraph_smooth hK) (signedGraph_even hK)

theorem graph_eq {K D : ℝ} (hK : 128 ≤ K) (hd : 0 ≤ D) (x : ℝ) :
    graph K D x = f x + D * correction K (√D,x) := by
  rw [graph, signedGraph_eq hK, sq_sqrt hd]

end KineticCanards.Tilt
