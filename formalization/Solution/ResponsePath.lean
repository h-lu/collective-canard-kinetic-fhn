module
public import Solution.CycleDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Clock and speed assumptions used in the recovery moment argument. -/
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


variable {v₀ W₀ : Zone ι → ℝ} {R : ι → ℝ}

structure Strand (l : Filter ι) (K b : ℝ) (X : ι → Slice)
    (v₀ W : Zone ι → ℝ) (R : ι → ℝ) : Prop where
  good : Good l K b X
  travel : Moving l X (stateX X) v₀
  weighted : Weighted l X W
  rate : v₀ =O[zone l] W
  vanishing : Tendsto (root X) l (𝓝 0)
  size : ∀ᶠ y in l, 0 < R y ∧ R y ≤ 2
  floor : ∀ᶠ p in zone l, radial X p^2 ≤ W p
  load : (fun p => clock X p*W p) =O[zone l] lift R
  rising : ∃ a > 0, ∀ᶠ y in l, ∀ i, i%4 = 0 → ∀ t ∈ Icc (0:ℝ) (1/2),
    a*R y ≤ clock X (y,i,t)*root X y^2

theorem Good.radial_pos (G : Good l K b X) : ∀ᶠ p in zone l, 0 < radial X p :=
  (initial l).eventually G.positive
theorem Good.radial_le (G : Good l K b X) : ∀ᶠ p in zone l, radial X p ≤ 1 :=
  (initial l).eventually (G.saturated.mono fun _ h => h.path.small.2)
theorem Good.radial_bound (G : Good l K b X) : radial X =O[zone l] fun _ => (1:ℝ) :=
  IsBigO.by_pos ((G.radial_pos.and G.radial_le).mono fun _ h => ⟨h.1.le,h.2⟩)

theorem Weighted.sum (H : Weighted l X W) (G : Weighted l X W₀) :
    Weighted l X (fun p => W p+W₀ p) := by
  filter_upwards [H,G] with y hy hg
  obtain ⟨m,hm,hh⟩ := hy.long
  refine ⟨⟨m,hm,fun i t ht => (hh i t ht).trans (le_add_of_nonneg_right (hg.pos i ht).le)⟩,
    fun i => congrArg₂ (· + ·) (hy.glue i) (hg.glue i),
    fun i => (hy.cont i).add (hg.cont i),?_⟩
  intro i s hs
  obtain ⟨a,ha,h₁⟩ := hy.rate i s hs
  obtain ⟨b,hb,h₂⟩ := hg.rate i s hs
  exact ⟨_,ha.add hb,((abs_add_le ..).trans (add_le_add h₁ h₂)).trans_eq (mul_add ..).symm⟩

theorem Weighted.scale (H : Weighted l X W) (he : ∀ᶠ y in l, 0 < e y) :
    Weighted l X (fun p => W p*lift e p) := by
  filter_upwards [H,he] with y hy hg
  obtain ⟨m,hm,hh⟩ := hy.long
  refine ⟨⟨m*e y,by positivity,fun i t ht => mul_le_mul_of_nonneg_right (hh i t ht) hg.le⟩,
    fun i => congrArg (· * e y) (hy.glue i),fun i => (hy.cont i).mul (continuousOn_const (c := e y)),?_⟩
  intro i s hs
  obtain ⟨a,ha,h₁⟩ := hy.rate i s hs
  refine ⟨_,ha.mul_const (e y),?_⟩
  rw [abs_mul,abs_of_pos hg]
  exact (mul_le_mul_of_nonneg_right h₁ hg.le).trans_eq (mul_assoc ..)

theorem Good.constant (G : Good l K b X) (he : ∀ᶠ y in l, 0 < e y) : Weighted l X (lift e) := by
  filter_upwards [G.saturated,he] with y hy hp
  refine ⟨⟨e y,hp,fun _ _ _ => le_rfl⟩,fun _ => rfl,fun _ => continuousOn_const (c := e y),
    fun i t ht => ⟨_,hasDerivAt_const t (e y),?_⟩⟩
  have hh := hy.path.pos i t (Ioo_subset_Icc_self ht)
  rw [abs_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) hh.le) hp.le

def wide (X : ι → Slice) (W : Zone ι → ℝ) (p : Zone ι) := radial X p+W p

theorem Strand.wide (S : Strand l K b X v₀ W R) : Weighted l X (Response.wide X W) :=
  (S.good.constant S.good.positive).sum S.weighted

theorem Strand.speed (S : Strand l K b X v₀ W R) :
    v₀ =O[zone l] Response.wide X W :=
  S.rate.trans (IsBigO.by_pos ((S.weighted.pos.and S.good.radial_pos).mono fun _ h =>
    ⟨h.1.le,le_add_of_nonneg_left h.2.le⟩))

theorem Strand.root_order (S : Strand l K b X v₀ W R) :
    Response.radial X =O[zone l] Response.wide X W :=
  IsBigO.by_pos ((S.weighted.pos.and S.good.radial_pos).mono fun _ h =>
    ⟨h.2.le,le_add_of_nonneg_right h.1.le⟩)

end KineticCanards.Response
