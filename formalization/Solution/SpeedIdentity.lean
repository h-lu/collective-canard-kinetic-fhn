module
public import Solution.SelfHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The exact physical acceleration and the range on which the signed chart agrees with the graph. -/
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
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}

variable {X Y : ι → Tape}


theorem physical_speed {σ z : ℝ}
    (he : P.safeSpeed b (σ,z) = P.speed b (σ,z)) :
    P.jv (σ,z)*P.B b (σ,z) = z-b*P.F (σ,z)^2 := by
  change P.jv (σ,z)*(P.safeSpeed b (σ,z)/P.a (σ,z)) = _
  rw [P.factor_tangent,he,mul_assoc,mul_div_cancel₀ _ (P.a_pos _).ne',P.speed_eq]

theorem speed_identity {R r h : ℝ} {X : Leg} (H : X.Piece P j r L R h) (s : ℝ) :
    X.change P j r s =
      P.jv (X.atPos (j.coord s))*(X.rate P j r s-r^2*X.ref P (j.coord s))+
        r^4*(X.bias+X.J (j.coord s))-r^2*b*X.rate P j r s := by
  have hs : X.s^2 = 1 := by rw [← sq_abs,H.range.angle,one_pow]
  have hr := H.range.rp
  have he := H.range.ep
  have hm : X.mult P j r (j.coord s) =
      j.pm*(X.linear b (j.coord s)-X.stiff P r (j.coord s)) := by
    unfold Leg.mult Stage.pm Leg.riseB Leg.fallB
    split <;> ring
  rw [Leg.change,Leg.acc,hm,Leg.riseA,Leg.baseTerm,Leg.drive,Leg.linear,Leg.rate,Leg.stiff,
    Leg.n,span,show P.jv (X.atPos (j.coord s)) = X.s*X.E*(1-j.coord s)*P.a (X.atPos (j.coord s))
      from P.factor_tangent _ _]
  field_simp
  ring_nf
  rw [hs]
  ring

def zed (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  readAt fun i => (X i).height P ρ (r i)
def pointAt (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  ((X p.1).σ,zed P ρ r X p)
def offset (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  P.planar (X i.1).σ+(fitted P ρ (row r) (blocks X) i).2
def slot (p : Zone ι) : ι × ℕ := (p.1,p.2.1/4)

theorem slot_map (l : Filter ι) : Tendsto slot (zone l) (rows l) :=
  across_map (initial l) (Eventually.of_forall fun _ => trivial)

theorem Admissible.inside (H : Admissible l P A L ρ R r h X) :
    ∀ᶠ p in zone l, zed P ρ r X p ∈ Icc (-1:ℝ) Rm := by
  apply on_stages.mpr
  intro j
  filter_upwards [(line_fst _).eventually (H.solved.valid.endpoint j),line_mem _] with p hp ht
  have hu := j.coord_mem ht
  have hy := hp.2.2
  have hx := sub_nonneg.mpr hu.2
  simp only [zed,readAt,place,Tape.height,Tape.leg_idx,idx_side,Leg.height,Leg.z]
  change j.sign*(legs P (blocks X) (fitted P ρ (row r) (blocks X)) j p.1).E*
    (1-j.coord p.2) ∈ _
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right hy.1 hx,hu.1],
    by nlinarith only [mul_le_mul_of_nonneg_right hy.2 hx,
      mul_nonneg (show 0 ≤ Rm by linarith [P.radius.1]) hu.1]⟩

theorem Admissible.sigma_limit (H : Admissible l P A L ρ R r h X) :
    Tendsto (fun i => (X i).σ) l (𝓝 0) := H.sigma_bound.trans_tendsto H.zoom.limit

theorem Admissible.safe (H : Admissible l P A L ρ R r h X) :
    ∀ᶠ p in zone l, P.jv (pointAt P ρ r X p)*P.B b (pointAt P ρ r X p) =
      zed P ρ r X p-b*P.F (pointAt P ρ r X p)^2 := by
  filter_upwards [(H.sigma_limit.comp (initial l)).eventually (P.safe_eq P.strong P.coupling),
    H.inside] with p hp hi
  exact physical_speed (hp _ hi)
end KineticCanards.Circuit
