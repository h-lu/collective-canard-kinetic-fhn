module
public import Solution.LandingFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A rectangular trial neighborhood with uniform positive relative endpoint bounds. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)
variable {K b Rm σ R L N r A s t e h : ℝ}
variable (P : Physical K b Rm)

theorem ratio_bounds : ∃ A ≥ 1, ∀ σ ∈ Icc (-1:ℝ) 1, ∀ z ∈ Icc 0 Rm, ∀ t ∈ Icc (-1:ℝ) 1,
    ratio P ((σ,z),t) ∈ Icc (1/A) A := by
  let S := (Icc (-1:ℝ) 1 ×ˢ Icc 0 Rm) ×ˢ Icc (-1:ℝ) 1
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨u,hu,he⟩ := hs.exists_forall_le' (ratio_smooth P).continuous.continuousOn
    (fun z _ => ratio_pos P z)
  obtain ⟨v,hv⟩ := hs.exists_bound_of_continuousOn (ratio_smooth P).continuous.continuousOn
  let A := max 1 (max (1/u) v)
  have h : 1 ≤ A := le_max_left _ _
  have hl : 1/u ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hh : v ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,h,fun σ hσ z hz t ht => ?_⟩
  have hm : ((σ,z),t) ∈ S := ⟨⟨hσ,hz⟩,ht⟩
  have ha : 1/A ≤ u := (div_le_iff₀ (zero_lt_one.trans_le h)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hu).mp hl)
  exact ⟨ha.trans (he _ hm),(le_abs_self _).trans ((hv _ hm).trans hh)⟩

structure Room (P : Physical K b Rm) (A L ρ : ℝ) : Prop where
  wide : 2 ≤ A
  large : 4 ≤ L
  high : A^4 ≤ L
  pos : 0 < ρ
  small : ρ ≤ 1/2
  left : ∀ σ ∈ Icc (-ρ) ρ, ∀ z ∈ Icc 0 Rm, ∀ t ∈ Icc (-ρ) ρ, landing P σ z t < 1
  size : ∀ σ ∈ Icc (-ρ) ρ, ∀ z ∈ Icc 0 Rm, ∀ t ∈ Icc (-ρ) ρ,
    ratio P ((σ,z),t) ∈ Icc (1/(A/2)) (A/2)
  bias : ∀ σ ∈ Icc (-ρ) ρ, ∀ t ∈ Icc (-ρ) ρ,
    P.planar σ+t ∈ Icc (Branch.center b/2) (2*Branch.center b)
  profile : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ e ∈ Icc (1/A) A,
    ∀ z ∈ Icc (-1:ℝ) Rm, Profile P L σ e z

theorem Profile.mono {M : ℝ} {P : Physical K b Rm} {z : ℝ}
    (h : Profile P L σ e z) (hm : L ≤ M) : Profile P M σ e z := by
  have hl : 0 < L := by linarith [h.large]
  have hh := one_div_le_one_div_of_le hl hm
  have hu := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num) hl hm
  exact ⟨h.large.trans hm,h.ep,hh.trans h.elo,h.ehi.trans hm,
    ⟨hh.trans h.x.1,h.x.2.trans hm⟩,⟨hh.trans h.target.1,h.target.2.trans hm⟩,
    ⟨hu.trans h.turn.1,h.turn.2⟩,⟨hu.trans h.load.1,h.load.2⟩,h.slope.trans hm⟩

theorem room_exists : ∃ A L ρ, Room P A L ρ := by
  have hc := Branch.center_pos P.bp
  have hv : Continuous (fun p : ℝ × ℝ => P.planar p.1+p.2) :=
    (P.planar_smooth.continuous.comp continuous_fst).add continuous_snd
  have hz : (fun p : ℝ × ℝ => P.planar p.1+p.2) 0 ∈
      Ioo (Branch.center b/2) (2*Branch.center b) := by
    simp only [Prod.fst_zero,Prod.snd_zero,P.planar_zero,add_zero,mem_Ioo]
    constructor <;> linarith
  obtain ⟨e,he,hs⟩ := Metric.eventually_nhds_iff.mp ((landing_lt P).and
    ((hv.tendsto 0).eventually (isOpen_Ioo.mem_nhds hz)))
  let ρ := min (e/2) (1/2)
  have hr : 0 < ρ := lt_min (half_pos he) (by norm_num)
  have hh : ρ ≤ 1/2 := min_le_right _ _
  have hi : ρ < e := (min_le_left _ _).trans_lt (half_lt_self he)
  have hm (x y : ℝ) (hx : x ∈ Icc (-ρ) ρ) (hy : y ∈ Icc (-ρ) ρ) :
      dist (x,y) (0:ℝ × ℝ) < e := by
    rw [dist_zero_right,Prod.norm_def]
    exact (max_le (abs_le.mpr hx) (abs_le.mpr hy)).trans_lt hi
  obtain ⟨A,hA,hB⟩ := ratio_bounds P
  obtain ⟨L,hL,hC⟩ := profiles P (A := 2*A) (by linarith)
  have hsub : Icc (-ρ) ρ ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨2*A,max L ((2*A)^4),ρ,by linarith,hL.trans (le_max_left _ _),le_max_right _ _,
    hr,hh,fun σ hσ z hz t ht => (hs (hm σ t hσ ht)).1 z hz,?_,
    fun σ hσ t ht => Ioo_subset_Icc_self (hs (hm σ t hσ ht)).2,?_⟩
  · intro σ hσ z hz t ht
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact hB _ (hsub hσ) _ hz _ (hsub ht)
  exact hC.mono fun _ hi e he z hz => (hi e he z hz).mono (le_max_left _ _)

end KineticCanards.Passage
