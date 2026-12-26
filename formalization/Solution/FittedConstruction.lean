module
public import Solution.FittedContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Parameter choices before the offset, the recovery rate and all prescribed radii. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d e : ℝ} {j : Stage} {n : ℕ} {J I : Drive}

namespace Fit
variable {B C M S N c a ε D E σ : ℝ} {U V : Peaks}

open Branch (slab broad)

def budget (K b : ℝ) := 1/√(Branch.floor K b)

theorem budget_pos (hf : 0 < Branch.floor K b) : 0 < budget K b :=
  one_div_pos.mpr (sqrt_pos.mpr hf)

theorem slab_bounds (hf : 0 < Branch.floor K b) (hh : 0 < h) (hr : 0 < r)
    (hD : D ∈ slab K b (h^2) (r^2)) :
    0 < D ∧ √D ≤ h ∧ r ≤ budget K b*√D := by
  have hd := (mul_pos hf (sq_pos_of_pos hr)).trans_le hD.1
  have his := sqrt_le_sqrt hD.1
  rw [sqrt_mul hf.le,sqrt_sq hr.le] at his
  refine ⟨hd,(sqrt_le_sqrt hD.2).trans_eq (sqrt_sq hh.le),?_⟩
  rw [budget,one_div,inv_mul_eq_div,le_div_iff₀ (sqrt_pos.mpr hf),mul_comm]
  exact his

theorem radius_bounds (hm : M < 2) (hr : 0 < r) (hR : R ∈ broad M (r^2)) :
    R ∈ Ioc (0:ℝ) 2 ∧ r ≤ R^3 := by
  have he := sq_pos_of_pos hr
  have hx := Branch.radius_cube (M := 1) he
  rw [one_mul,one_pow,one_mul,sqrt_sq hr.le] at hx
  refine ⟨⟨Branch.broad_pos he hR,hR.2.trans hm.le⟩,?_⟩
  exact hx.symm.trans_le (pow_le_pow_left₀ (by positivity) hR.1 3)

theorem choose_upper (hc : 0 < c) (hC : 0 < C) (M : ℝ) :
    ∃ N > 0, 2*C ≤ N ∧ C ≤ c*N ∧ M ≤ N := by
  let N := max (2*C) (max (C/c) M)
  have h₁ : 2*C ≤ N := le_max_left _ _
  have h₂ : C/c ≤ N := le_max_of_le_right (le_max_left _ _)
  refine ⟨N,(by positivity : 0 < 2*C).trans_le h₁,h₁,?_,le_max_of_le_right (le_max_right _ _)⟩
  rwa [mul_comm c N,← div_le_iff₀ hc]

theorem rate_bounds (hh : 0 < h) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ √ε ∈ Ioc (0:ℝ) 1 ∧ 12*C*√ε ≤ 1 ∧ √(√ε) ≤ h := by
  have hs : Tendsto (fun ε => √ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hu : Tendsto (fun ε => 12*C*√ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using hs.const_mul (12*C)
  have hv : Tendsto (fun ε => √(√ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using hs.sqrt
  filter_upwards [self_mem_nhdsWithin,hs.eventually (ge_mem_nhds zero_lt_one),
    hu.eventually (ge_mem_nhds zero_lt_one),hv.eventually (ge_mem_nhds hh)] with ε he hh' hi hj
  exact ⟨he,⟨sqrt_pos.mpr he,hh'⟩,hi,hj⟩

theorem construction_of_room (H : Room P A L ρ) (hm : M < Rm) (hf : 0 < Branch.floor K b) :
    Branch.Construction K b M := by
  intro δ hδ
  obtain ⟨v,hv,c,hc,L₀,_,he⟩ := P.estimates hm P.χ_smooth.continuous P.χ_pos
  obtain ⟨C,hC,hu⟩ := ((eventually_gt_atTop (0:ℝ)).and (uniform H (budget_pos hf))).exists
  obtain ⟨N,hn,h₁,h₂,h₃⟩ := choose_upper hc hC L₀
  have hs : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ v ∧ h^2 ≤ δ := by
    have ht : Tendsto (fun h : ℝ => h^2) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).pow 2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hv),
      mem_nhdsWithin_of_mem_nhds (ht.eventually (ge_mem_nhds hδ))] with x hx hy hz
    exact ⟨hx,hy,hz⟩
  obtain ⟨h,⟨hh,hv',hsq⟩,hb⟩ := (hs.and hu).exists
  refine ⟨h^2,⟨sq_pos_of_pos hh,hsq⟩,c,hc,N,hn,?_⟩
  filter_upwards [rate_bounds hh C] with ε hε
  obtain ⟨hp,hr,ht,hu'⟩ := hε
  have reg : Region P ρ (budget K b) h (√ε) M c C N := by
    refine ⟨hm,hC,h₁,h₂,hr,ht,fun _ hd => slab_bounds hf hh hr.1 hd,?_,?_⟩
    · intro R hR
      obtain ⟨ha,ho⟩ := radius_bounds (hm.trans P.radius.2) hr.1 hR
      exact hb _ hr.1 hu' R ha ho
    intro D hD R hR
    have hx := (slab_bounds hf hh hr.1 hD).2.1
    exact estimates_mono (he _ ⟨sqrt_nonneg _,hx.trans hv'⟩ _
      ⟨Branch.broad_pos (sq_pos_of_pos hr.1) hR,hR.2⟩) h₃
  refine ⟨model P ρ (√ε),?_⟩
  simpa only [sq_sqrt hp.le] using reg.excursions

theorem construction (hK : 128 ≤ K) (hb : 1/2-1/K < b ∧ b < 1/2)
    (hM : 1 < M ∧ M < 2) : Branch.Construction K b M := by
  obtain ⟨Rm,hm,hr⟩ := exists_between hM.2
  obtain ⟨P⟩ := physical_exists hK hb ⟨hM.1.trans hm,hr⟩
  obtain ⟨A,L,ρ,H⟩ := room_exists P
  exact construction_of_room H hm (Branch.floor_pos P.bp (beta_pos hK hb.1))

end Fit
end KineticCanards.Circuit
