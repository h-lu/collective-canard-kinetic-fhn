module
public import Solution.ResponsePath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform comparison for weakly damped moments with a small additional growth term. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}


variable {v₀ y g₀ j₀ : Zone ι → ℝ} {R : ι → ℝ} {B : ℝ}

theorem Strand.drain (S : Strand l K b X v₀ W R) (hy : Moving l X y g₀)
    (hf : FinitePast l y) (hn : ∀ᶠ p in zone l, 0 ≤ y p)
    (hB : 0 ≤ B) (hj : j₀ =O[zone l] lift d)
    (hd : ∀ᶠ p in zone l, g₀ p ≤ -(radial X p^2/16)*y p +
      W p*(B*radial X p*y p + j₀ p)) :
    y =O[zone l] lift d := by
  obtain ⟨a,ha,hu⟩ := S.rising
  obtain ⟨C,hc,hC⟩ := S.load.positive_bound ((initial l).eventually (S.size.mono fun _ hi => hi.1.le))
  obtain ⟨D,hD,hg⟩ := hj.exists_pos
  let M := (12+5*(a/16*2))*C
  have hm : 0 < M := by unfold M; positivity
  have hs := ((S.vanishing.const_mul B).const_mul M).eventually
    (ge_mem_nhds (by simp; linarith : M*(B*0) < a/32))
  apply isBigO_iff.mpr
  refine ⟨M*D/(a/32),zone_iff.mpr ?_⟩
  filter_upwards [S.size,S.good.positive,zone_iff.mp S.good.pos,
    zone_iff.mp S.weighted.pos,hy,hf.bounded,zone_iff.mp hn,zone_iff.mp hd,hu,zone_iff.mp hC,
    zone_iff.mp hg.bound,hs] with z hz hr hp hw he hb hq ht hj hc' hg' hs
  obtain ⟨hR,hR'⟩ := hz
  let H := high (series y z)
  have hi : BoundedAbove (series y z) := by
    obtain ⟨L,_,h⟩ := hb
    exact ⟨L,fun i t ht => (le_abs_self _).trans (h i t ht)⟩
  have hH : 0 ≤ H := (hq 0 0 (by simp)).trans (hi.le 0 (by simp))
  let A := C*R z*(B*root X z*H+D*|d z|)
  have hh : Drain (series y z) (a/16*R z) A := by
    refine ⟨by positivity,by unfold A; positivity,fun i => (he.2 i).cont,he.1,hi,?_⟩
    intro i s h₀
    have hu := Ioo_subset_Icc_self h₀
    have hv := (he.2 i).deriv s h₀
    refine ⟨_,hv,?_⟩
    let p := (z,i,s)
    have ht' : g₀ p ≤ -(root X z^2/16)*y p+W p*(B*root X z*y p+j₀ p) := ht i s hu
    have hm : y p ≤ H := hi.le i hu
    have hf : 0 ≤ y p := hq i s hu
    have hx : 0 < clock X p := hp i s hu
    have hy : 0 < W p := hw i s hu
    have hk : j₀ p ≤ D*|d z| := (le_abs_self _).trans (hg' i s hu)
    have hr' : clock X p*W p ≤ C*R z := (le_abs_self _).trans (hc' i s hu)
    have h₁ : clock X p*g₀ p ≤ A-(clock X p*root X z^2)/16*y p := by
      have h₂ := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ B*root X z)) hk) (mul_pos hx hy).le
      have h₃ := mul_le_mul_of_nonneg_right hr'
        (by positivity : 0 ≤ B*root X z*H+D*|d z|)
      unfold A
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_left ht' hx.le]
    exact ⟨h₁.trans (sub_le_self _ (by positivity)),fun h₄ h₅ =>
      h₁.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (by
        have h₆ : a*R z ≤ clock X p*root X z^2 := hj i h₄ s ⟨hu.1,h₅.le⟩
        linarith) hf) _)⟩
  have ht : a/16*H ≤ M*(B*root X z*H+D*|d z|) := by
    have hv := hh.bound_high
    have hg : 12+5*(a/16*R z) ≤ 12+5*(a/16*2) := by nlinarith
    have hp := hv.trans (mul_le_mul_of_nonneg_right hg hh.load)
    apply le_of_mul_le_mul_right _ hR
    unfold M H
    unfold A H at hp
    linarith only [hp]
  have h' : H ≤ M*D/(a/32)*|d z| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [ht,mul_le_mul_of_nonneg_right hs hH]
  intro i t ht
  rw [Real.norm_of_nonneg (hq i t ht)]
  exact (hi.le i ht).trans h'

end KineticCanards.Response
