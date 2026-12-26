module
public import Solution.MomentLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform all-orders estimate from the exact corrected moment equations. -/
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

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Zone ι → ProbabilityMeasure E}
variable {Z A₀ B₀ I J : Zone ι → E → ℝ} {v₀ : Zone ι → ℝ} {R : ι → ℝ}


theorem Scale.divide {μ : ι → ProbabilityMeasure E} {P : ι → E → ℝ}
    (H : Scale l μ P (fun i => w i*d i)) (hw : ∀ᶠ i in l, w i ≠ 0) :
    Scale l μ (fun i z => P i z/w i) d := by
  have hb := H.left (isBigO_refl (fun i => (w i)⁻¹) l)
  refine (hb.congr (Z := fun i z => P i z/w i)
    (Eventually.of_forall fun _ _ => by rw [div_eq_inv_mul])).trans ?_
  exact (isBigO_refl d _).congr' (hw.mono fun _ h => (inv_mul_cancel_left₀ h _).symm) .rfl

def budgetRate (X : ι → Slice) (W : Zone ι → ℝ) (p : Zone ι) :=
  radial X p*wide X W p

structure Corrected (l : Filter ι) (X : ι → Slice) (W : Zone ι → ℝ) (d : ι → ℝ)
    (μ : Zone ι → ProbabilityMeasure E) (Z A₀ I J : Zone ι → E → ℝ) : Prop where
  localBound : ∃ e : ι → ℝ, Scale (zone l) μ Z (lift e)
  regular : ∀ᶠ p in zone l, Moderate (I p)
  positive : ∀ᶠ p in zone l, ∀ z, 1/4 ≤ A₀ p z
  load : Scale (zone l) μ (fun p z => I p z + radial X p^2*A₀ p z*Z p z)
    (fun p => budgetRate X W p*lift d p)
  noise : Scale (zone l) μ J (fun p => radial X p*lift d p)
  flow : ∀ n : ℕ, Moving l X (fun p => mean (μ p) (fun z => Z p z^(n+2)))
    (fun p => mean (μ p) (fun z => momentRate n (Z p z) (I p z) (J p z)))

omit [MeasurableSpace E] [BorelSpace E] in
theorem moderate_rate {Z I J : E → ℝ} (hz : Moderate Z) (hi : Moderate I) (hj : Moderate J) (n : ℕ) :
    Moderate (fun z => momentRate n (Z z) (I z) (J z)) :=
  (Moderate.const _).mul ((((hz.pow _).mul hi)).add
    (((Moderate.const _).mul (hz.pow _)).mul (hj.pow 2)))

omit [MeasurableSpace E] [BorelSpace E] in
theorem moderate_error {A B : E → ℝ} (ha : Moderate A) (hb : Moderate B) (n : ℕ) :
    Moderate (fun z => momentError n (A z) (B z)) :=
  (Moderate.const _).mul ((((Moderate.const _).mul ha).pow _).add
    (((Moderate.const _).mul ((Moderate.const _).mul hb)).pow _))

theorem Corrected.control (H : Corrected l X W d μ Z A₀ I J) (S : Strand l K b X v₀ W R) :
    Scale (zone l) μ Z (lift d) := by
  obtain ⟨e,he⟩ := H.localBound
  have hp := S.good.radial_pos
  have hw : ∀ᶠ p in zone l, 0 < budgetRate X W p :=
    (hp.and S.wide.pos).mono fun _ h => mul_pos h.1 h.2
  let F (p : Zone ι) (z : E) := (I p z + radial X p^2*A₀ p z*Z p z)/budgetRate X W p
  let G (p : Zone ι) (z : E) := J p z/radial X p
  have hf : Scale (zone l) μ F (lift d) := H.load.divide (hw.mono fun _ h => h.ne')
  have hg : Scale (zone l) μ G (lift d) := H.noise.divide (hp.mono fun _ h => h.ne')
  suffices hh : ∀ n : ℕ, Even n →
      (fun p => mean (μ p) (fun z => Z p z^(n+2))) =O[zone l]
        lift (fun y => d y^(n+2)) by
    apply Scale.of_even he.full he.regular
    intro n
    rw [Nat.mul_add,Nat.mul_one]
    exact hh _ (even_two_mul n)
  intro n hn
  have ht := even_more hn
  refine S.drain (H.flow n) ⟨fun i => e i^(n+2),he.even ht⟩
    (Eventually.of_forall fun _ => mean_nonneg _ _ fun _ => ht.pow_nonneg _)
    (show 0 ≤ (n:ℝ)+2 by positivity) (error_size (n := n) hf hg) ?_
  filter_upwards [he.full,he.regular,H.regular,H.positive,hf.regular,hg.regular,H.noise.regular,
    S.floor,hp,S.good.radial_le,hw] with p hμ hz hi ha hF hG hj hW hr hr' hB
  have h₁ := (Moderate.const (-(radial X p^2/16))).mul (hz.pow (n+2))
  have h₂ := (Moderate.const (((n:ℝ)+2)*radial X p)).mul (hz.pow (n+2))
  have h₃ := moderate_error hF hG n
  rw [← mean_mul,← mean_mul,← hμ.add h₂ h₃,← mean_mul,← hμ.add h₁ ((Moderate.const _).mul (h₂.add h₃))]
  apply hμ.mono (moderate_rate hz hi hj n) (h₁.add ((Moderate.const _).mul (h₂.add h₃)))
  intro z
  have hu : I p z = -radial X p^2*A₀ p z*Z p z+radial X p*(radial X p+W p)*F p z := by
    change _ = _ + budgetRate X W p * F p z
    unfold F
    rw [mul_div_cancel₀ _ hB.ne']
    ring
  have hv := moment_loss hn ⟨hr.le,hr'⟩ hW (ha z) (g := G p z) hu
  rwa [show radial X p*G p z = J p z from mul_div_cancel₀ _ hr.ne'] at hv

end KineticCanards.Response
