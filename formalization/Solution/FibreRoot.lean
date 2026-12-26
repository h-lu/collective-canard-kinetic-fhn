module

public import Solution.ResponseSlope
import Mathlib.Tactic.Linarith

/-!
Quantitative implicit inversion on an arbitrary square-integrable fibre.
A signed secant bound simultaneously controls the displacement of the
root and the restoring or amplifying response on its two sides.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Gibbs

def Feedback (s : Side) (K D : ℝ) (ζ : Measure ℝ) (n c d : ℝ) : Prop :=
  ∀ l u : ℝ, n-d ≤ l → u ≤ n+d → l ≤ u →
    c * (u-l) ≤ s.orientation * (average K D ζ u - average K D ζ l - (u-l))

variable {s : Side} {K D m γ r : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)

include hK hd hζ in
theorem average_secant (h : Regular s K D m γ r)
    (hs : 4 * spread ζ (Tilt.graph K D m) ≤ γ*r) :
    Feedback s K D ζ m (γ/2) r := by
  intro l u hl hu hlu
  let v := Tilt.graph K D m
  have hI : MemLp (fun w => w-v) 2 ζ := hζ.sub (memLp_const _)
  have hJ : Integrable (fun w => |w-v|) ζ := (hI.integrable Fact.out).abs
  have hA := response_integrable hK hd u hζ
  have hB := response_integrable hK hd l hζ
  have hle := integral_mono (((integrable_const γ).sub (hJ.const_mul (2/r))).mul_const (u-l))
    (((hA.sub hB).sub (integrable_const (u-l))).const_mul s.orientation)
    (response_secant_global hK hd h hl hu hlu)
  have hAB : Integrable (fun w => response K D u w - response K D l w) ζ := hA.sub hB
  simp only [Pi.sub_apply] at hle
  rw [integral_mul_const,integral_sub (integrable_const _) (hJ.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub hAB (integrable_const _),
    integral_sub hA hB] at hle
  simp only [integral_const,probReal_univ,one_smul] at hle
  apply le_trans _ hle
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hlu)
  have he : (∫ w, |w-v| ∂ζ) ≤ spread ζ v := integral_norm_le_rms hI
  have he' : 2/r * (∫ w, |w-v| ∂ζ) ≤ γ/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h.radius]
    change 4 * spread ζ v ≤ γ*r at hs
    linarith
  linarith

theorem scalar_zero {F : ℝ → ℝ} {d c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hF : Continuous F) (h₀ : |F m| ≤ d) (hd : d ≤ c * (r/2))
    (hs : ∀ l u : ℝ, m-r ≤ l → u ≤ m+r → l ≤ u → c * (u-l) ≤ F u - F l) :
    ∃ n ∈ Icc (m-r/2) (m+r/2), F n = 0 ∧ |n-m| ≤ d/c := by
  have hl := hs (m-r/2) m (by linarith) (by linarith) (by linarith)
  have hu := hs m (m+r/2) (by linarith) (by linarith) (by linarith)
  obtain ⟨n,hn,he⟩ := intermediate_value_Icc
    (by linarith : m-r/2 ≤ m+r/2) hF.continuousOn
    (show 0 ∈ Icc _ _ from ⟨by linarith [(abs_le.mp h₀).2],by linarith [(abs_le.mp h₀).1]⟩)
  refine ⟨n,hn,he, (le_div_iff₀ hc).mpr ?_⟩
  rcases le_total n m with H | H
  · rw [abs_of_nonpos (sub_nonpos.mpr H)]
    linarith [hs n m (by linarith [hn.1]) (by linarith) H,(abs_le.mp h₀).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr H)]
    linarith [hs m n (by linarith) (by linarith [hn.2]) H,(abs_le.mp h₀).1]

include hK hd hζ in
theorem nearby_root (h : Regular s K D m γ r)
    (hs : 4 * spread ζ (Tilt.graph K D m) ≤ γ*r) :
    ∃ n : ℝ, fixedMean K D n ζ ∧ |n-m| ≤ spread ζ (Tilt.graph K D m) / (γ/2) ∧
      Feedback s K D ζ n (γ/2) (r/2) := by
  let F := fun z => s.orientation * (average K D ζ z - z)
  have hf : Continuous F := continuous_const.mul ((average_continuous hK hd hζ).sub continuous_id')
  have h₀ : |F m| ≤ spread ζ (Tilt.graph K D m) := by
    unfold F
    rw [abs_mul,s.abs_orientation,one_mul]
    exact average_graph_dist hK hd hζ m
  have H := average_secant hK hd hζ h hs
  have hF : ∀ l u : ℝ, m-r ≤ l → u ≤ m+r → l ≤ u → (γ/2) * (u-l) ≤ F u - F l := by
    intro l u hl hu hlu
    unfold F
    linarith [H l u hl hu hlu]
  obtain ⟨n,hn,he,hb⟩ := scalar_zero h.radius (half_pos h.pos) hf h₀ (by linarith) hF
  refine ⟨n,?_,hb,fun l u hl hu hlu => H l u (by linarith [hn.1]) (by linarith [hn.2]) hlu⟩
  have hne : s.orientation ≠ 0 := abs_pos.mp (by simp)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)

omit [IsProbabilityMeasure ζ] in
theorem Feedback.unique {n c d z : ℝ} (hf : Feedback s K D ζ n c d) (hc : 0 < c)
    (hn : fixedMean K D n ζ) (hz : fixedMean K D z ζ) (hb : z ∈ Icc (n-d) (n+d)) : z = n := by
  change average K D ζ n = n at hn
  change average K D ζ z = z at hz
  obtain ⟨hl,hu⟩ := hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h' := hf z n hl (by linarith) h.le
    rw [hz,hn,sub_self,mul_zero] at h'
    exact (mul_pos hc (sub_pos.mpr h)).not_ge h'
  · have h' := hf n z (by linarith) hu h.le
    rw [hn,hz,sub_self,mul_zero] at h'
    exact (mul_pos hc (sub_pos.mpr h)).not_ge h'

end KineticCanards.Gibbs
