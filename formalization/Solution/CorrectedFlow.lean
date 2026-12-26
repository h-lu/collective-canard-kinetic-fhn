module
public import Solution.Corrector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The transformed process on individual segments. -/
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


def Z (K : ℝ) (X : ι → Slice) (p : Zone ι) :=
  corrector K (radial X p) (env X p)
def dragZ (K b : ℝ) (X : ι → Slice) (p : Zone ι) :=
  resistance K b (env X p)
def increment (K b : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (p : Zone ι) :=
  amended K b (radial X p) (env X p) (lagForce K b X p) (v₀ p)
def diffusion (K : ℝ) (X : ι → Slice) (p : Zone ι) :=
  amplitude K (radial X p) (env X p)
def timing (K : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (p : Zone ι) :=
  temporal K (radial X p) (env X p) (clock X p*v₀ p)

theorem moves_Z [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {x c v : ℝ → ℝ} (H : Curve μ)
    (hK : 128 ≤ K) (hx : Runs c x v) (L : E →L[ℝ] Plane) (σ r : ℝ) :
    Travels μ (fun t z => corrector K r (σ,x t) (L z))
      (fun t z => temporal K r (σ,x t) (c t*v t) (L z)) := by
  have hf := Poisson.regular_solve hK Poisson.regular_coord
  refine ⟨fun _ => (probe_corrector hK ..).comp L,?_,?_⟩
  · intro t ht
    have hg := H.scale ht le_rfl
      (Probe.linear ((axis 1).comp L))
    exact (Near.stable hg).sub ((Near.stable (H.scale ht le_rfl (Probe.const r))).mul
      (H.near ht le_rfl ((axis 0).comp L) hf σ (hx.cont t ht)))
  intro t ht
  exact (Tangent.stable H ht (Probe.linear ((axis 1).comp L))).sub
    ((Tangent.stable H ht (Probe.const r)).mul
      (H.tangent ht ((axis 0).comp L) hf σ (hx.deriv t ht)) (Probe.const r)
      ((nice_regular hf _).probe.comp ((axis 0).comp L)))

theorem Good.increment (G : Good l K b X) (v₀ : Zone ι → ℝ) :
    ∀ᶠ p in zone l, ∀ z,
      gen (Z K X p) z (velocity K b X p z) (noise (clock X p))+timing K X v₀ p z =
        clock X p*Response.increment K b X v₀ p z := by
  filter_upwards [G.lag_eq,G.pos] with p he hc
  intro z
  have hs : velocity K b X p z = clock X p •
      drift K b (radial X p) (lift (sigma X) p) (stateX X p) (forceIn K b X p) z := rfl
  rw [gen,hs,D₁_smul,noise_eq,D₂_smul,sq_sqrt (by positivity),Response.increment,he]
  have hh := corrector_gen G.params.strong b (radial X p) (lift (sigma X) p)
    (stateX X p) (forceIn K b X p) (v₀ p) z
  unfold timing Z env
  rw [← hh,infinitesimal]
  unfold temporal
  ring

theorem diffusion_eq (hK : 128 ≤ K) (X : ι → Slice) (p : Zone ι) (z : Plane) :
    D₁ (Z K X p) z (noise (clock X p)) = √(clock X p)*diffusion K X p z := by
  rw [Z,corrector_one hK,diffusion,amplitude,V,U,U,noise,point_zero,point_one,sqrt_mul two_pos.le]
  ring

theorem vector_moderate (K b : ℝ) (u : Slice) (i : ℕ) (s : ℝ) :
    Moderate (Pair.vector K b u i s) :=
  (Moderate.const _).smul (drift_bound ..)

theorem single_motion {u : Slice} (G : Evolves K b u.input (u.law K b)) (i : ℕ) :
    Motion (u.law K b i) (Pair.vector K b u i) (fun s => noise (u.input.c i s)) := by
  refine ⟨⟨fun t ht => (G.cost i t ht).full,fun _ hf => (G.eqn i _ hf).cont⟩,
    fun _ _ => vector_moderate ..,fun t ht f hf => ?_⟩
  refine ((G.eqn i f hf).deriv t ht).congr_deriv ?_
  rw [← mean_mul]
  have hc := G.path.pos i t (Ioo_subset_Icc_self ht)
  apply mean_congr
  intro z
  rw [gen,Pair.vector,D₁_smul,noise_eq,D₂_smul,sq_sqrt (by positivity)]
  unfold generator infinitesimal input
  ring

theorem Good.Z_flow (G : Good l K b X) (hx : Moving l X (stateX X) v₀) (n : ℕ) :
    Moving l X (fun p => mean (marginal K b X p) (fun z => Z K X p z^(n+2)))
      (fun p => mean (marginal K b X p)
        (fun z => momentRate n (Z K X p z) (Response.increment K b X v₀ p z) (diffusion K X p z))) := by
  filter_upwards [G.saturated,hx,zone_iff.mp (G.increment v₀)] with y hy hh he
  refine ⟨fun i => ?_,fun i => ?_⟩
  · exact congrArg₂ (fun μ x => mean μ (fun z =>
      corrector K (root X y) (sigma X y,x) z^(n+2))) (hy.glue i) (hh.1 i)
  have hm := single_motion hy i
  have hg := moves_Z hm.toCurve G.params.strong (hh.2 i) (ContinuousLinearMap.id ℝ Plane)
    (sigma X y) (root X y)
  exact hm.moments hg (fun t ht => hy.path.pos i t (Ioo_subset_Icc_self ht))
    (fun t ht => he i t (Ioo_subset_Icc_self ht)) (fun t _ => diffusion_eq G.params.strong X (y,i,t)) n
end KineticCanards.Response
