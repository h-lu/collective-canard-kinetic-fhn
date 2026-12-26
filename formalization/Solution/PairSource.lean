module
public import Solution.PairEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integrating the moment inequalities, with exact cancellation at order two. -/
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


def adjustment (n : ℕ) (a : ℝ) : ℝ := if n = 0 then 0 else a
variable {μ : ProbabilityMeasure Duo} {A B : Duo → ℝ} {L M : Duo →L[ℝ] ℝ}
variable {n : ℕ} {δ a : ℝ}

lemma adjusted (H : Full μ) (ha : Moderate A) (hl : mean μ L = 0) :
    mean μ (fun z => source n (L z) (A z-δ) a) =
    mean μ (fun z => source n (L z) (A z-adjustment n δ) a) := by
  by_cases hn : n = 0
  · subst n
    have hg : Moderate (fun z => source 0 (L z) (A z-adjustment 0 δ) a) :=
      source_bound L _ _ _ (ha.sub (Moderate.const _))
    have he : mean μ (fun z => L z*δ) = 0 := by rw [mean_mul',hl,zero_mul]
    conv_rhs => rw [← sub_zero (mean ..),← he,← H.sub hg ((Probe.linear_bound L).mul (Moderate.const _))]
    apply mean_congr
    intro z
    simp only [source,adjustment,ite_true]
    ring
  simp [adjustment,hn]

lemma voltage_bound (H : Full μ) (hn : Even n) (ha : Moderate A) (hb : Moderate B)
    (hl : mean μ L = 0) (hm : ∀ z, L z*A z ≤ -127*L z^2) (δ a : ℝ) :
    mean μ (fun z => source n (L z) (A z-8*M z+B z-δ) a) ≤
      -100*mean μ (fun z => L z^(n+2))+8*mean μ (fun z => M z^(n+2))+
        (mean μ (fun z => (B z-adjustment n δ)^(n+2))+(((n:ℝ)+1)*a)^(n+2)) := by
  have hu := Probe.linear_bound L
  have hv := Probe.linear_bound M
  have hp := (ha.sub ((Moderate.const 8).mul hv)).add hb
  rw [adjusted H hp hl]
  have hx := (Moderate.const (-100:ℝ)).mul (hu.pow (n+2))
  have hy := (Moderate.const (8:ℝ)).mul (hv.pow (n+2))
  have hz := (hb.sub (Moderate.const (adjustment n δ))).pow (n+2)
  have ht := Moderate.const (E := Duo) ((((n:ℝ)+1)*a)^(n+2))
  rw [← mean_mul,← mean_mul,← H.add hx hy,← mean_const μ ((((n:ℝ)+1)*a)^(n+2)),
    ← H.add hz ht,← H.add (hx.add hy) (hz.add ht)]
  apply H.mono (source_bound L _ _ _ (hp.sub (Moderate.const _))) ((hx.add hy).add (hz.add ht))
  intro z
  rw [add_sub_assoc,← add_assoc]
  exact voltage_ineq hn _ _ _ _ _ (hm z)

lemma recovery_bound (H : Full μ) (hn : Even n) (h : 1/4 ≤ b) (ha : Moderate A)
    (L M : Duo →L[ℝ] ℝ) :
    mean μ (fun z => source n (M z) (-b*M z+L z/8+A z/8) 0) ≤
      -(1/16)*mean μ (fun z => M z^(n+2))+1/8*mean μ (fun z => L z^(n+2))+
        mean μ (fun z => (2*A z)^(n+2)) := by
  have hu := Probe.linear_bound L
  have hv := Probe.linear_bound M
  have hx := (Moderate.const (-(1/16):ℝ)).mul (hv.pow (n+2))
  have hy := (Moderate.const (1/8:ℝ)).mul (hu.pow (n+2))
  have hz := ((Moderate.const (2:ℝ)).mul ha).pow (n+2)
  rw [← mean_mul,← mean_mul,← H.add hx hy,← H.add (hx.add hy) hz]
  have hh : Moderate (fun z => -b*M z+L z/8+A z/8) := by
    simp only [div_eq_mul_inv]
    exact (((Moderate.const _).mul hv).add (hu.mul (Moderate.const _))).add (ha.mul (Moderate.const _))
  exact H.mono (source_bound M _ _ _ hh) ((hx.add hy).add hz) fun _ => recovery_ineq hn h _ _ _

end KineticCanards.Response
