module
public import Solution.FrozenPropagation
public import Solution.FrozenImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform identification of the static comparison path. -/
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
namespace Static
variable {c : Signal ℝ} {μ : Track} {i : ℕ} {B C : ℝ}
variable {f g : ℝ → ℝ} {D : Frame}

def slice (σ x : ℝ) (c : Signal ℝ) : Slice := ⟨path σ x c,0⟩

theorem valid {w : Slice} (H : w.path.Valid) (σ x : ℝ) :
    (slice σ x w.input.c).path.Valid := by
  have hh := H.offset w.skip
  exact ⟨⟨le_rfl,zero_le_one⟩,hh.clock,fun _ => continuousOn_const,hh.pos,hh.upper,
    ⟨|x|,abs_nonneg _,fun _ _ _ => le_rfl⟩⟩

theorem reference (P : Params K b) (B : ℝ) : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ x, |x| ≤ B →
    ∀ c : Signal ℝ, Long c → ∀ μ, Evolves K b (path σ x c) μ →
    ∀ i, ∀ t ∈ seg, ∀ f, Nice f → read μ i t f = Reference.law K (σ,x) f := by
  let S := (Icc (-1:ℝ) 1) ×ˢ (Icc (-B) B)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hb := bundle_regular (p := fun i : S => i.val) Poisson.regular_H hS (fun i => i.property)
  obtain ⟨D,hD⟩ := hb.frame
  obtain ⟨C,hC,hd⟩ := slope_bound D
  have hk := P.strong
  have h₁ := uniform_lt (p := 0) (F := fun y => |Tilt.center K y|) (G := fun _ => 1)
    (isCompact_Icc (a := -B) (b := B)) (Tilt.center_smooth hk).continuous.abs continuous_const
    (fun x _ => by simp [Tilt.center_zero hk])
  have h₂ := (continuous_abs.mul (continuous_const (y := C))).continuousAt
    (gt_mem_nhds (by simp : |(0:ℝ)| * C < 1))
  filter_upwards [h₁,h₂,uncut_small B,continuous_abs.continuousAt.eventually
    (ge_mem_nhds (by simp : |(0:ℝ)| < 1))] with σ hh hs hu hσ
  intro x hx c hl μ he
  have h : StaticPath K b σ x c μ :=
    ⟨he,hl,frozen_field hk hσ (hh x (abs_le.mp hx)).le⟩
  have he' : Uncut (path σ x c) μ := fun i t ht => hu x hx _ _ (he.cost i t ht)
  have ha := h.cancel he' (hD ⟨(σ,x),abs_le.mp hσ,abs_le.mp hx⟩) hC hd hs
  exact fun i t ht _ hf => h.identify ha i ht hf

variable {w : Slice}
def freeze (w : Slice) (x : ℝ) := slice w.input.σ x w.input.c

structure Exact (K b : ℝ) (w : Slice) (x : ℝ) : Prop where
  center : ∀ i, ∀ t ∈ seg, mean ((freeze w x).law K b i t) U = 0
  base : ∀ i, ∀ t ∈ seg, ∀ hK : 128 ≤ K, ∀ hd : 0 < w.input.σ^2,
    project ((freeze w x).law K b i t) w.input.σ 0 x (Tilt.graph K (w.input.σ^2) x) =
      Gibbs.base hK hd x

theorem exact_small (P : Params K b) (B : ℝ) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ w : Slice, w.input.σ = σ → 0 < σ →
      w.path.Valid → Long w.input.c → ∀ x, |x| ≤ B → Exact K b w x := by
  filter_upwards [reference P B] with σ hs
  intro w he hσ hw hl x hx
  subst σ
  have hv : (freeze w x).path.Valid := valid hw _ _
  have h := Slice.saturated P hv
  have hr := hs x hx w.input.c hl ((freeze w x).law K b) h
  constructor
  · intro i t ht
    exact (hr i t ht _ Nice.coord).trans ((Poisson.coord_vanishes P.strong).mean _)
  intro i t ht hK hd
  exact image hK hσ (h.cost i _ ht).full (hr i t ht)

end Static
end KineticCanards.Response
