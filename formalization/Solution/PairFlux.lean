module
public import Solution.PairSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The joint generator gives both inequalities in the first physical clock. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Mesh
variable {X Y : ι → Slice} {d e : ι → ℝ} {i : ℕ}


def noiseGap (X Y : ι → Slice) (p : Zone ι) := √2*(1-√(ratio X Y p))

def rateU (K b : ℝ) (X Y : ι → Slice) (p : Zone ι) (z : Duo) :=
  mainU K X p z-8*gapV (lift (root X) p) z+loadU K b X Y p z-disturbance K b X Y p
def rateV (b : ℝ) (X Y : ι → Slice) (p : Zone ι) (z : Duo) :=
  -b*gapV (lift (root X) p) z+gapU z/8+loadV b X Y p z/8
def powerFlux (K b : ℝ) (X Y : ι → Slice) (p : Zone ι) (L : Duo →L[ℝ] ℝ) (n : ℕ) :=
  Pair.flux K b (X p.1) (Y p.1) p.2.1 p.2.2 (fun z => L z^(n+2))

theorem noiseGap_eq {p : Zone ι} (h : 0 < clock X p) (Y : ι → Slice) :
    (√(2*clock X p)-√(2*clock Y p))/√(clock X p) = noiseGap X Y p := by
  rw [noiseGap,ratio,sqrt_mul two_pos.le,sqrt_mul two_pos.le,sqrt_div' _ h.le]
  have hp := sqrt_pos_of_pos h
  field_simp

def velocity (K b : ℝ) (X : ι → Slice) (p : Zone ι) (z : Plane) :=
  Pair.vector K b (X p.1) p.2.1 p.2.2 z

theorem velocity_zero (K b : ℝ) (X : ι → Slice) (p : Zone ι) (z : Plane) :
    U (velocity K b X p z) =
      clock X p*driftU K (lift (sigma X) p) (stateX X p) (forceIn K b X p)
        (U z) (lift (root X) p*V z) := rfl

theorem velocity_one (K b : ℝ) (X : ι → Slice) (p : Zone ι) (z : Plane) :
    V (velocity K b X p z) =
      clock X p*driftV b (lift (root X) p) (U z) (V z) := rfl

theorem voltage_flux {p : Zone ι} (h : 0 < clock X p) (hr : lift (root X) p = lift (root Y) p)
    (K b : ℝ) (n : ℕ) (z : Duo) :
    powerFlux K b X Y p gapU n z = (clock X p*(↑(n+2:ℕ):ℝ))*
      source n (gapU z) (rateU K b X Y p z) (noiseGap X Y p) := by
  rw [powerFlux,Pair.flux,power_gen,source_shift h]
  change _*(clock X p*source _ _ (gapU (velocity K b X p z.1, velocity K b Y p z.2)/clock X p)
    ((√(2*clock X p)-√(2*clock Y p))/√(clock X p))) = _
  rw [noiseGap_eq h,gapU_apply (velocity ..,_),velocity_zero,velocity_zero,← mul_assoc,
    mul_comm _ (clock X p)]
  congr 2
  simp only [rateU,mainU,loadU,disturbance,gapV_apply,driftU,ratio,hr]
  field_simp
  ring

theorem recovery_flux {p : Zone ι} (h : 0 < clock X p) (hr : lift (root X) p = lift (root Y) p)
    (K b : ℝ) (n : ℕ) (z : Duo) :
    powerFlux K b X Y p (gapV (lift (root X) p)) n z =
      (clock X p*((↑(n+2:ℕ):ℝ)*lift (root X) p^2))*
      source n (gapV (lift (root X) p) z) (rateV b X Y p z) 0 := by
  have he : gapV (lift (root X) p) (noise (clock X p),noise (clock Y p)) = 0 := by
    simp only [gapV_apply,V,noise,point_one,sub_zero,mul_zero]
  have hv : gapV (lift (root X) p) (velocity K b X p z.1,velocity K b Y p z.2) =
      clock X p*lift (root X) p^2 * rateV b X Y p z := by
    rw [gapV_apply,velocity_one,velocity_one]
    simp only [rateV,gapV_apply,gapU_apply,loadV,driftV,ratio,hr]
    field_simp
    ring
  rw [powerFlux,Pair.flux,power_gen]
  change _ * source _ _ (gapV _ (velocity K b X p z.1,velocity K b Y p z.2))
    (gapV _ (noise (clock X p),noise (clock Y p))) = _
  rw [he,hv,source,source]
  ring

end KineticCanards.Response
