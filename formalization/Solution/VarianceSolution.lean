module
public import Solution.FrozenIdentities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Realization with the frozen Gibbs coefficients, also at zero noise. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {R Rm z : ℝ}

structure Physical (K b R : ℝ) extends Problem K b R where
  xf : ℝ → ℝ
  smooth_xf : ContDiff ℝ ∞ xf
  fold : ∀ᶠ σ in 𝓝 (0:ℝ), xf σ = Tilt.fold K (σ^2)
  correlation : ∀ σ z, cov (σ,z) = Poisson.covariance K (σ,xf σ+z)

theorem physical_exists (hK : 128 ≤ K) (hb : 1/2-1/K < b ∧ b < 1/2)
    (hr : 1 < R ∧ R < 2) : Nonempty (Physical K b R) := by
  obtain ⟨C⟩ := chart_exists hK hr
  obtain ⟨f,hf,he⟩ := smooth_fold hK
  let cov : Surface := fun p => Poisson.covariance K (p.1,f p.1+p.2)
  have hc : ContDiff ℝ ∞ cov := (Poisson.cov_smooth hK).comp
    (contDiff_fst.prodMk ((hf.comp contDiff_fst).add contDiff_snd))
  have hz (z : ℝ) : cov (0,z) = g K (j z)^2 := by
    change Poisson.covariance K (0,f 0+z) = _
    rw [Poisson.covariance_zero hK,he.self_of_nhds.1,zero_pow (by decide),
      Tilt.fold_zero hK,g,j,show K-1+(-1+z)^2 = K-(2*z-z^2) by ring]
  exact ⟨⟨⟨C,hK,coupling_range hK hb,hr,cov,hc,fun z _ => hz z⟩,f,hf,
    he.mono fun _ h => h.1,fun _ _ => rfl⟩⟩

namespace Physical
variable (P : Physical K b R)

theorem one (σ z : ℝ) : 0 < P.cov (σ,z) := by
  rw [P.correlation]
  exact Poisson.cov_pos P.strong _

theorem scalar_coefficients :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R,
      let p := (σ,P.xf σ+z)
      P.G (σ,z) = Poisson.variance K p ∧ P.cov (σ,z) = Poisson.N K Poisson.coord p ∧
        P.B b (σ,z) * Tilt.tangent K (σ^2) z = Tilt.drift K b (σ^2) z := by
  filter_upwards [P.fold,P.agrees P.strong P.radius.1 P.coupling] with σ hf he
  intro z hz
  refine ⟨?_,(P.correlation σ z).trans (Poisson.N_coord P.strong _).symm,(he z hz).2⟩
  rw [(he z hz).1,Poisson.variance_eq P.strong,Poisson.stiffness,hf,Tilt.tangent,sqrt_sq_eq_abs]
  rcases le_total 0 σ with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,show Tilt.slope K (-σ,_) = Tilt.slope K (σ,_) from
      EvenDescent.right_even (Tilt.signedGraph_smooth P.strong)
        (Tilt.signedGraph_even P.strong) σ _]

theorem profile (hRm : Rm < R) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Ioc 0 Rm, Tilt.Shape K (σ^2) R →
      let T := P.orbit σ (P.τ (σ,z))
      T 0 = P.τ (σ,z) ∧ T (-Tilt.landing K (σ^2) z) = T z ∧
      (∀ t, HasDerivAt T (P.Γ (σ,t)*(P.θ (σ,t)-T t)) t) ∧
      (∀ v, P.invariant (σ,-Tilt.landing K (σ^2) z) v =
        P.q (σ,z)*P.invariant (σ,z) v+(1-P.q (σ,z))*P.τ (σ,z)) ∧
      P.q (σ,z) ∈ Ioo 0 1 ∧ HasDerivAt (along P.τ σ) (-(z*P.gain (σ,z))) z ∧
      0 < P.gain (σ,z) := by
  filter_upwards [P.landing,P.gain_pos hRm] with σ hl hg
  intro z hz hs
  have he := hl z ⟨hz.1,hz.2.trans hRm.le⟩ hs
  exact ⟨((P.orbit_iff _ _ _ _).mp (P.invariant_zero _ _)).symm,P.periodic he,
    P.solves _ _,P.affine he,⟨P.q_pos _ _,P.memory_lt σ hz.1⟩,P.τ_deriv _ _,
    hg z (Ioc_subset_Icc_self hz)⟩

end Physical
end KineticCanards.Variance
