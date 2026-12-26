module
public import Solution.PhysicalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quadratic Wasserstein continuity under a continuous moving center. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable {μ ν : ProbabilityMeasure Plane} {γ : ProbabilityMeasure Duo}
variable {m n a c τ : ℝ}

theorem Full.translate (H : Full μ) (σ r m n a c : ℝ) :
    W₂ (project μ σ r m n) (project μ σ r a c) ≤ √((m-a)^2+(n-c)^2) := by
  have h := H.w₂_square (frame_mod ..) (frame_mod ..) (H.project_val σ r m n)
    (H.project_val σ r a c)
  apply le_sqrt_of_sq_le
  simpa only [frame_zero,frame_one,add_sub_add_right_eq_sub,mean_const] using h

theorem projected_square (H : Full μ) (G : Full ν) (Q : Full γ)
    (h₁ : MeasurePreserving Prod.fst γ.toMeasure μ.toMeasure)
    (h₂ : MeasurePreserving Prod.snd γ.toMeasure ν.toMeasure) (σ r m n : ℝ) :
    (W₂ (project μ σ r m n) (project ν σ r m n))^2 ≤
      σ^2*mean γ (Two.gap 0)+(σ*r)^2*mean γ (Two.gap 1) := by
  have h := Q.w₂_square (Moderate.identity.fst.comp (frame_mod ..))
    (Moderate.identity.snd.comp (frame_mod ..))
    (H.project_map h₁ σ r m n) (G.project_map h₂ σ r m n)
  simpa only [frame_zero,frame_one,add_sub_add_left_eq_sub,← mul_sub,mul_pow,mean_mul,
    U,V] using! h

variable {u : Slice}

theorem Slice.holder (P : Params K b) (H : u.path.Valid) (i : ℕ) (σ r : ℝ) :
    ∃ C : ℝ, ∀ s ∈ seg, ∀ t ∈ seg, ∀ m n : ℝ,
      W₂ (project (u.law K b i s) σ r m n) (project (u.law K b i t) σ r m n) ≤
        √(|s-t| * C) := by
  obtain ⟨A,_,hA⟩ := Two.increment P H i 0
  obtain ⟨B,_,hB⟩ := Two.increment P H i 1
  let C := σ^2*A+(σ*r)^2*B
  have aux (s : ℝ) (hs : s ∈ seg) (t : ℝ) (ht : t ∈ seg) (hst : s ≤ t) (m n : ℝ) :
      W₂ (project (u.law K b i s) σ r m n) (project (u.law K b i t) σ r m n) ≤
        √(|s-t| * C) := by
    have Q := Slice.saturated P H
    have he := projected_square (Q.cost i _ hs).full (Q.cost i _ ht).full
      (Two.full P H i s ht) (Two.first P H i hs ht hst) (Two.second P H i s ht) σ r m n
    apply le_sqrt_of_sq_le
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
    refine he.trans ((add_le_add
      (mul_le_mul_of_nonneg_left (hA s hs t ht hst) (sq_nonneg σ))
      (mul_le_mul_of_nonneg_left (hB s hs t ht hst) (sq_nonneg (σ*r)))).trans_eq ?_)
    unfold C; ring
  refine ⟨C,fun s hs t ht m n => ?_⟩
  rcases le_total s t with h|h
  · exact aux s hs t ht h m n
  rw [w₂_comm,abs_sub_comm]
  exact aux t ht s hs h m n

theorem Slice.continuous (P : Params K b) (H : u.path.Valid) (i : ℕ) (σ r : ℝ)
    {m n : ℝ → ℝ} (hm : ContinuousOn m seg) (hn : ContinuousOn n seg) :
    lawContinuous seg (fun t => project (u.law K b i t) σ r (m t) (n t)) := by
  obtain ⟨C,hC⟩ := Slice.holder P H i σ r
  apply lawContinuous_iff.mpr
  intro s hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ := ((((hm s hs).tendsto.sub_const (m s)).pow 2).add
    (((hn s hs).tendsto.sub_const (n s)).pow 2)).sqrt
  have h₂ := (((show Tendsto id (𝓝[seg] s) (𝓝 s) from nhdsWithin_le_nhds).sub_const s).abs.mul_const C).sqrt
  have hh := h₁.add h₂
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,abs_zero,zero_mul,sqrt_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply,← w₂_dist]
  exact (w₂_triangle _ _ _).trans (add_le_add
    (((Slice.saturated P H).cost i _ ht).full.translate σ r _ _ _ _) (hC t ht s hs (m s) (n s)))

end KineticCanards.Response
