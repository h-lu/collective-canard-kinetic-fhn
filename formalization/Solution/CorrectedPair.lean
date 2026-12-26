module
public import Solution.CorrectedFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Clock factors in the common-noise difference of the two transformed recoveries. -/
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

variable {v₀ v₁ W₀ : Zone ι → ℝ} {R : ι → ℝ}


def ΔZ (K : ℝ) (X Y : ι → Slice) (p : Zone ι) (z : Duo) :=
  Z K X p z.1 - Z K Y p z.2
def ΔI (K b : ℝ) (X Y : ι → Slice) (v₀ v₁ : Zone ι → ℝ) (p : Zone ι) (z : Duo) :=
  increment K b X v₀ p z.1 - ratio X Y p*increment K b Y v₁ p z.2
def ΔJ (K : ℝ) (X Y : ι → Slice) (p : Zone ι) (z : Duo) :=
  diffusion K X p z.1 - √(ratio X Y p)*diffusion K Y p z.2

theorem paired_motion {u v : Slice} (P : Params K b) (h : u.path.Valid) (g : v.path.Valid) (i : ℕ) :
    Motion (Pair.law K b u v i)
      (fun t z => (Pair.vector K b u i t z.1,Pair.vector K b v i t z.2))
      (fun t => (noise (u.input.c i t),noise (v.input.c i t))) := by
  have hi := Moderate.identity (E := Duo)
  refine ⟨⟨fun _ ht => Pair.full P h g i ht,fun _ hf => (Pair.identity P h g i hf).cont⟩,
    fun _ _ => (hi.fst.comp (vector_moderate ..)).pair (hi.snd.comp (vector_moderate ..)),
    fun t ht f hf => ?_⟩
  simpa only [one_mul] using! (Pair.identity P h g i hf).deriv t ht

theorem pair_gen {f g : Plane → ℝ} (hf : Probe f) (hg : Probe g) (z v a : Duo) :
    gen (fun p : Duo => f p.1-g p.2) z v a = gen f z.1 v.1 a.1-gen g z.2 v.2 a.2 := by
  unfold gen
  erw [(hf.comp fstL).sub_one (hg.comp sndL),(hf.comp fstL).sub_two (hg.comp sndL)]
  simp only [hf.comp_one,hg.comp_one,hf.comp_two,hg.comp_two]
  simp only [show ∀ z, fstL z = z.1 from fun _ => rfl,show ∀ z, sndL z = z.2 from fun _ => rfl]
  ring

theorem ΔJ_eq (hK : 128 ≤ K) (h : 0 < clock X p) (Y : ι → Slice) (z : Duo) :
    D₁ (ΔZ K X Y p) z (noise (clock X p),noise (clock Y p)) = √(clock X p)*ΔJ K X Y p z := by
  have h₁ : Probe (Z K X p) := probe_corrector hK ..
  have h₂ : Probe (Z K Y p) := probe_corrector hK ..
  unfold ΔZ
  erw [(h₁.comp fstL).sub_one (h₂.comp sndL),h₁.comp_one,h₂.comp_one]
  change D₁ (Z K X p) z.1 (noise (clock X p))-D₁ (Z K Y p) z.2 (noise (clock Y p)) = _
  rw [diffusion_eq hK,diffusion_eq hK,ΔJ,ratio,sqrt_div' _ h.le]
  have hh := sqrt_pos_of_pos h
  field_simp

theorem Close.Δ_flow (H : Close l K b X Y d)
    (hx : Moving l X (stateX X) v₀) (hy : Moving l Y (stateX Y) v₁) (n : ℕ) :
    Moving l X (fun p => mean (joint K b X Y p) (fun z => ΔZ K X Y p z^(n+2)))
      (fun p => mean (joint K b X Y p)
        (fun z => momentRate n (ΔZ K X Y p z) (ΔI K b X Y v₀ v₁ p z) (ΔJ K X Y p z))) := by
  filter_upwards [H.fst.valid,H.snd.valid,hx,hy,zone_iff.mp (H.fst.increment v₀),
    zone_iff.mp (H.snd.increment v₁),zone_iff.mp H.fst.pos] with y hf hg ht hu he hi hp
  have hK := H.params.strong
  refine ⟨fun i => ?_,fun i => ?_⟩
  · have hgl := congrArg₂ (fun μ (x : ℝ × ℝ) => mean μ (fun z : Duo => (corrector K (root X y) (sigma X y,x.1) z.1-
      corrector K (root Y y) (sigma Y y,x.2) z.2)^(n+2)))
      (Pair.glued_joint H.params hf hg i) (congrArg₂ Prod.mk (ht.1 i) (hu.1 i))
    exact hgl
  have hm := paired_motion H.params hf hg i
  have hh := (moves_Z hm.toCurve hK (ht.2 i) fstL (sigma X y) (root X y)).sub
    (moves_Z hm.toCurve hK (hu.2 i) sndL (sigma Y y) (root Y y))
  refine hm.moments (I := fun t => ΔI K b X Y v₀ v₁ (y,i,t))
    (Q := fun t => ΔJ K X Y (y,i,t)) (c := (X y).input.c i) hh (fun t h => hp i t (Ioo_subset_Icc_self h)) ?_
    (fun t h => ΔJ_eq hK (hp i t (Ioo_subset_Icc_self h)) Y) n
  intro t h z
  let p : Zone ι := (y,i,t)
  have hs := Ioo_subset_Icc_self h
  have hc : 0 < clock X p := hp i t hs
  change gen (ΔZ K X Y p) z (velocity K b X p z.1,velocity K b Y p z.2)
    (noise (clock X p),noise (clock Y p))+(timing K X v₀ p z.1-timing K Y v₁ p z.2) =
    clock X p*ΔI K b X Y v₀ v₁ p z
  unfold ΔZ
  rw [pair_gen (show Probe (Z K X p) from probe_corrector hK ..)
    (show Probe (Z K Y p) from probe_corrector hK ..),sub_add_sub_comm,ΔI,ratio]
  dsimp only
  rw [he i t hs,hi i t hs]
  change clock X p*_-clock Y p*_ = _
  field_simp
  rfl
end KineticCanards.Response
