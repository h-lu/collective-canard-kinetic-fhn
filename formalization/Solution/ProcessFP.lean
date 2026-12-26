module
public import Solution.SpaceTime

/-!
Arbitrary space-time test functions and both Bochner integrability
conditions in the frozen forward equation. This gives existence from
every joint probability law with finite second moment.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

variable {K b a ε D : ℝ} {I : Set ℝ} {m n : ℝ → ℝ} {μ : ℝ → Law}

theorem LinearFP.congr (h : LinearFP K b a ε D m I μ) (hm : EqOn m n I)
    (hI : OrdConnected I) : LinearFP K b a ε D n I μ := by
  refine ⟨h.cont,?_⟩
  intro V hv s hs t ht
  refine (h.evolves V hv s hs t ht).trans (intervalIntegral.integral_congr ?_)
  intro r hr
  simp only [applied,hm (hI.uIcc_subset hs ht hr)]

theorem LinearFP.pairing_deriv (hf : LinearFP K b a ε D (fun r => x (μ r)) I μ)
    {ψ : ℝ × Plane → ℝ} (h : Test ψ) {s : ℝ} (hs : s ∈ interior I) :
    HasDerivAt (pairing μ ψ) (testOutput K b a ε D μ ψ s) s := by
  have hc := (h.fixed_time s).applied_cont hf.cont hf.cont.meanX K b a ε D
  have hd := (hf.evolves _ (h.fixed_time s)).deriv hc hs
  rw [h.output_eq]
  simpa only [sub_add_cancel] using (h.pairing_deriv hf.cont hs).fun_add hd

theorem LinearFP.fp (hf : LinearFP K b a ε D (fun r => x (μ r)) I μ) :
    FP K b a ε D I μ := by
  refine ⟨hf.cont,?_⟩
  intro ψ hd hc hs
  have h : Test ψ := ⟨hd,hc⟩
  let C := Prod.fst '' tsupport ψ
  have hC : IsCompact C := hc.isCompact.image continuous_fst
  have hCI : C ⊆ interior I := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hs hz).1
  have ho (s : ℝ) (hs : s ∉ C) : pairing μ ψ s = 0 := by
    have he (p : Plane) : ψ (s,p) = 0 :=
      zero_off Subset.rfl (fun hp => hs ⟨(s,p),hp,rfl⟩)
    simp [pairing,he]
  have ht (s : ℝ) (hs : s ∉ C) : testOutput K b a ε D μ ψ s = 0 :=
    h.output_zero _ _ _ _ _ μ hs
  have hg : Continuous (testOutput K b a ε D μ ψ) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hsc : s ∈ C
    · exact (h.output_cont K b a ε D hf.cont).continuousAt
        (mem_interior_iff_mem_nhds.mp (hCI hsc))
    · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hsc] with t htc
      exact ht t htc
  have hderiv (s : ℝ) : HasDerivAt (pairing μ ψ) (testOutput K b a ε D μ ψ s) s := by
    by_cases hsc : s ∈ C
    · exact hf.pairing_deriv h (hCI hsc)
    rw [ht s hsc]
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hsc] with t htc
    exact ho t htc
  have hi : Integrable (testOutput K b a ε D μ ψ) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hC ht)
  have hj : Integrable (pairing μ ψ) :=
    (continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hC ho)
  refine ⟨fun t _ => h.generator_int _ _ _ _ _ _ t,hi.integrableOn,?_⟩
  change (∫ t in I, testOutput K b a ε D μ ψ t) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht' => ht t (fun htc => ht' (interior_subset (hCI htc))))]
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hi hj

theorem fp_iff_evolves (hI : TimeDomain I) :
    FP K b a ε D I μ ↔ LinearFP K b a ε D (fun r => x (μ r)) I μ :=
  ⟨fun h => h.linear hI (fun _ _ => rfl),LinearFP.fp⟩

namespace Driven
variable (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (q : Law)

theorem process_fp : FP K b a ε D (Ici 0) (processLaw h a hD q) :=
  ((evolution_linear h a hD (signal h a hD q) q).congr
    (fun t ht => (process_mean h a hD q t ht).symm) ordConnected_Ici).fp

include h hD in
theorem forward_exists : ∃ ν : ℝ → Law, ν 0 = q ∧ FP K b a ε D (Ici 0) ν :=
  ⟨processLaw h a hD q,process_zero h a hD q,process_fp h a hD q⟩

end Driven
end KineticCanards
