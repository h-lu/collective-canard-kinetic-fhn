module
public import Solution.Tracking
public import Solution.FastAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assembly with one reference profile and uniform constants at each
margin. Expansion is kept separate from fixed-fibre instability. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Family

variable {A : Family} {K b Rm Dmax : ℝ}

/-- The only distributional approximation used in constructing both tracked laws. -/
def profile (A : Family) {K : ℝ} (hK : 128 ≤ K) (b Rm : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0,
    ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), ∀ R ∈ A.radii Rm ε, ∀ side : Side, ∀ u v : ℝ,
    A.interiorArc side a R u v d →
    let q := A.cycle a ε R
    ∀ hD : 0 < q.D, ∀ t ∈ Icc 0 q.peak, q.z A.g t ∈ Icc u v →
      W₂ (q.μ t) (Gibbs.base hK hD (x (q.μ t))) ≤ C * Real.sqrt (ε*q.D)

theorem uniform_error {C E γ r : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ D ≤ E,
      4 * (C * Real.sqrt (ε*D)) ≤ γ*r := by
  have h : Continuous (fun ε : ℝ => 4 * (C * Real.sqrt (ε*E))) := by fun_prop
  have h₀ : 4 * (C * Real.sqrt (0*E)) < γ*r := by simpa using mul_pos hγ hr
  filter_upwards [((h.tendsto 0).eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε hε he
  intro D hD
  have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD (show 0 < ε from he).le)
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh hC.le) (by norm_num)) hε.le

theorem main.radius_mem (hm : A.main K b Rm) {ε R : ℝ} (hε : 0 < ε)
    (hR : R ∈ A.radii Rm ε) : R ∈ Ioc 0 Rm :=
  ⟨lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hm.2.2.1) (Real.rpow_pos_of_pos hε _)) hR.1,hR.2⟩

theorem fast_of_profile (hm : A.main K b Rm)
    (hK : 128 ≤ K) (hb : 1/2 - 1/K < b ∧ b < 1/2)
    (hw : Tilt.Window K b Dmax Rm) (hg : A.g = Tilt.geometry K b Dmax)
    (hflow : ∀ D ∈ Ioc (0:ℝ) Dmax, ∀ a ∈ Icc (a₀ b) (a₀ b + A.η),
      wellPosed K b a 0 D)
    (hsync : ∀ D : ℝ, ∀ hD : 0 < D, D ≤ Dmax → ∀ a ∈ Icc (a₀ b) (a₀ b + A.η),
      Fast.Sync hK hD b a)
    (hprof : A.profile hK b Rm)
    (hgrowth : ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), ∀ R ∈ Ioc 0 Rm,
      ∀ u v : ℝ, 0 < u → u < v → v < R → ∃ c > 0, ∀ᶠ ε in 𝓝[>] 0,
        (A.cycle a ε R).expansion K b a ε c (A.hit a R u ε) (A.hit a R v ε)) :
    A.fast K b Rm := by
  apply fast_of_tracking hm hK hb hw hg hflow _ hgrowth
  intro d hd
  obtain ⟨γ,hγ,hs⟩ := hw.regular_arcs hK hg hd
  obtain ⟨C,hC,hp⟩ := hprof d hd
  refine ⟨Gibbs.trackingFactor γ*C,mul_pos (Gibbs.trackingFactor_pos hγ) hC,?_⟩
  have hdmax : A.g.dMax = Dmax := by rw [hg]; rfl
  have hxf : A.g.xf = Tilt.fold K := by rw [hg]; rfl
  filter_upwards [hp,Ioo_mem_nhdsGT hm.2.1,
    uniform_error (E := Dmax) hC hγ (by positivity : 0 < d/6)] with ε hp' hε he
  intro a ha R hR s u v hA q t ht hz
  have hD : q.D ∈ Ioc 0 Dmax := hdmax ▸ (hm.periodic_estimates ha hε hR).1.1
  have hstar : A.g.star a ∈ Icc 0 Dmax := hdmax ▸ (hm.2.2.2.2.2.1.star_spec ha).1
  rw [Cycle.z,hxf] at hz
  have hreg := hs _ (Ioc_subset_Icc_self hD) a R u v _ s hstar
    (hm.radius_mem hε.1 hR) hA hz
  exact Gibbs.both_fibres (hsync _ hD.1 hD.2 a ha) (hflow _ hD a ha) hreg (he _ hD.2)
    (hp' a ha R hR s u v hA hD.1 t ht (by rw [Cycle.z,hxf]; exact hz))

end KineticCanards.Family
