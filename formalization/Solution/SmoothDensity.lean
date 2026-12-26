module
public import Solution.Inversion

/-! Smooth nonnegative periodic densities, deduced from the distributional
equation and phase-uniform moments. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

theorem identify_density (q : Law) {ρ : Plane → ℝ} (hc : Continuous ρ)
    (hi : ∀ f : Plane → ℝ, Test f → (∫ p, f p ∂q.val) = ∫ p, ρ p * f p) :
    (∀ p, 0 ≤ ρ p) ∧ q.val = volume.withDensity (fun p => ENNReal.ofReal (ρ p)) := by
  let : IsProbabilityMeasure _ := q.property.1
  let ν : Measure Plane := volume
  let ξ := q.val + ν
  let : SigmaFinite ν := by unfold ν; infer_instance
  let : SigmaFinite ξ := by unfold ξ; infer_instance
  have hm : q.val ≪ ξ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hn : ν ≪ ξ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have h₁ := (Measure.integrable_toReal_rnDeriv (μ := q.val) (ν := ξ)).locallyIntegrable
  have h₂ : LocallyIntegrable (fun p => (ν.rnDeriv ξ p).toReal) ξ :=
    locallyIntegrable_iff.mpr fun s hs =>
      Measure.integrableOn_toReal_rnDeriv (hs.measure_lt_top (μ := ν)).ne
  have hx : ∀ᵐ p ∂ξ, (q.val.rnDeriv ξ p).toReal = (ν.rnDeriv ξ p).toReal * ρ p := by
    apply ae_eq_of_integral_contDiff_smul_eq h₁ (h₂.mul_continuous hc)
    intro f hf hg
    have hh := hi f ⟨hf,hg⟩
    rw [← integral_rnDeriv_smul (f := f) hm,
      ← integral_rnDeriv_smul (f := fun p => ρ p * f p) hn] at hh
    simpa only [smul_eq_mul,mul_comm,mul_assoc,mul_left_comm] using hh
  have hnon : (fun p => max 0 (ρ p)) =ᵐ[ν] ρ := by
    filter_upwards [hn.ae_le hx,Measure.rnDeriv_pos hn,hn.ae_le (ν.rnDeriv_lt_top ξ)]
      with p hp hpos hfin
    have h0 : 0 ≤ (ν.rnDeriv ξ p).toReal * ρ p := hp ▸ ENNReal.toReal_nonneg
    exact max_eq_right (nonneg_of_mul_nonneg_right h0 (ENNReal.toReal_pos hpos.ne' hfin.ne))
  have he := Measure.eq_of_ae_eq hnon (continuous_const.max hc) hc
  have hg : q.val.rnDeriv ξ =ᵐ[ξ] (ν.rnDeriv ξ) * (fun p => ENNReal.ofReal (ρ p)) := by
    filter_upwards [hx,q.val.rnDeriv_lt_top ξ,ν.rnDeriv_lt_top ξ] with p hp hp' hp''
    rw [Pi.mul_apply,← ENNReal.ofReal_toReal hp'.ne,hp,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hp''.ne]
  refine ⟨fun p => (le_max_left _ _).trans_eq (congrFun he p),?_⟩
  calc
    _ = ξ.withDensity (q.val.rnDeriv ξ) := (Measure.withDensity_rnDeriv_eq _ _ hm).symm
    _ = _ := withDensity_congr_ae hg
    _ = _ := by rw [withDensity_mul _ (Measure.measurable_rnDeriv _ _)
      hc.measurable.ennreal_ofReal,Measure.withDensity_rnDeriv_eq _ _ hn]

def density (μ : ℝ → Law) (z : ℝ × Plane) := (inverseLaw μ z.1 z.2).re

theorem density_smooth (H : MomentFlow K b a ε D μ)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hd : 0 < D) :
    ContDiff ℝ ∞ (density μ) := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × Plane => (z.1,z.2 0,z.2 1)) := by fun_prop
  exact Complex.reCLM.contDiff.comp ((inverse_smooth H (Mode.const 1) hb he hd).comp hg)

theorem density_pairing (hr : Rapid (coeff μ (fun _ => 1))) (t : ℝ)
    (f : Plane → ℝ) (hf : Test f) : (∫ p, f p ∂(μ t).val) = ∫ p, density μ (t,p)*f p := by
  let g := (hf.compact.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf.smooth)
  have hc : Continuous (inverseLaw μ t) :=
    hr.invert_cont.comp (by fun_prop : Continuous (fun p : Plane => (t,p 0,p 1)))
  have hi : Integrable (fun p => inverseLaw μ t p * g p) :=
    (hc.mul g.continuous).integrable_of_hasCompactSupport
      ((hf.compact.comp_left (g := Complex.ofRealCLM) (map_zero _)).mul_left)
  have hh := integral_re hi
  rw [pair_law hr t g] at hh
  change (∫ p, (inverseLaw μ t p * (f p:ℂ)).re) = (∫ p, (f p:ℂ) ∂(μ t).val).re at hh
  rw [integral_complex_ofReal] at hh
  simpa [density] using hh.symm

end KineticCanards.Transform

namespace KineticCanards
open Transform
theorem FP.smooth_density {μ : ℝ → Law} {K b a ε D L : ℝ}
    (hf : FP K b a ε D univ μ) (hP : Function.Periodic μ L)
    (hL : 0 < L) (hK : 128 ≤ K) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < D) : smoothDensity μ L := by
  have H := hf.periodic_flow hP hL hK hb he hd.le
  have hs := density_smooth H hb he.1 hd
  have hr := coeff_rapid H (Mode.const 1) hb he.1 hd
  have hi (t : ℝ) := identify_density (μ t) (ρ := fun p => density μ (t,p))
    (hs.continuous.comp (continuous_const.prodMk continuous_id)) (density_pairing hr t)
  exact ⟨_,hs,fun z => (hi z.1).1 z.2,fun t p => by
    simp only [density,inverseLaw,invert,kernel,coeff,hP t],fun t => (hi t).2⟩

end KineticCanards
