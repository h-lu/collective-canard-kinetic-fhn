module
public import Solution.FallVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absorption of the small feedback term in the weighted comparison. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L n m η δ ι : ℝ}

theorem absorb {α : Type*} {f w : α → ℝ} {I : Set α} {A : ℝ}
    (hw : ∀ t ∈ I, 0 ≤ w t) (hA : 0 ≤ A)
    (hi : ∃ M ≥ 0, ∀ t ∈ I, |f t| ≤ M*w t)
    (hs : ∀ M ≥ 0, (∀ t ∈ I, |f t| ≤ M*w t) → ∀ t ∈ I, |f t| ≤ (A+M/2)*w t) :
    ∀ t ∈ I, |f t| ≤ 2*A*w t := by
  let S := {M : ℝ | 0 ≤ M ∧ ∀ t ∈ I, |f t| ≤ M*w t}
  have h₀ : S.Nonempty := hi
  have h₁ : BddBelow S := ⟨0,fun _ hm => hm.1⟩
  have h₂ : IsClosed S := by
    simp only [S,ofPred_and,ofPred_forall]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.mul continuous_const))
  have h₃ : sInf S ∈ S := h₂.csInf_mem h₀ h₁
  have h₄ : sInf S ≤ A+sInf S/2 :=
    csInf_le h₁ ⟨add_nonneg hA (div_nonneg h₃.1 two_pos.le),hs _ h₃.1 h₃.2⟩
  exact fun t ht => (h₃.2 _ ht).trans (mul_le_mul_of_nonneg_right (by linarith) (hw t ht))

namespace Fall
variable (P : Fall L n η) {Y Z : ℝ → ℝ} (Q : Fall L m η)

theorem cost_pos (hl : 0 < L) : 0 < cost L := by unfold cost; positivity

theorem vary (h : P.Solution Y) (g : Q.Solution Z) (H : P.Nearby Q δ ι)
    (ht : t ∈ seg) :
    |speed Y t-speed Z t| ≤ 2*(cost L*(δ+ι))*weight n t := by
  have hl := P.lp
  have hd := H.nn
  have hi := H.fn
  have hv := cost_pos hl
  have hn := P.np
  have hw (z : ℝ) (hz : z ∈ seg) : 0 ≤ weight n z :=
    add_nonneg (mul_nonneg hn.le hz.1) (sqrt_nonneg _)
  refine absorb (f := speed Y - speed Z) hw (by positivity) ?_ ?_ t ht
  · refine ⟨10+10*L,by positivity,fun z hz => ?_⟩
    rw [Pi.sub_apply]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (show 0 ≤ speed Y z from sqrt_nonneg _),
      abs_of_nonneg (show 0 ≤ speed Z z from sqrt_nonneg _)]
    linarith only [(P.speed_bounds h hz).2,(Q.speed_bounds g hz).2,
      weight_le H.toScale (by linarith [P.large]) hn hz.1]
  intro M hM hm z hz
  have hc : Continuous (weight n) := by unfold weight; fun_prop
  apply abs_compare (h.speed_cont.sub g.speed_cont) (continuousOn_const.mul hc.continuousOn)
    (by simp [h.speed_zero,g.speed_zero,weight]) _ hz
  intro u hu i hh he
  have hu' := Ioo_subset_Ioc_self hu
  have hs := Ioo_subset_Icc_self hu
  have hp := hw u hs
  have hq : 0 ≤ i*(speed Y u-speed Z u) := le_trans (show 0 ≤
    (cost L*(δ+ι)+M/2)*weight n u by positivity) he.le
  exact ⟨_,_,(P.velocity_deriv h hu').sub (Q.velocity_deriv g hu'),
    (weight_deriv hn hu.1).const_mul _,P.move_vary Q h g H hM hu' (hm u hs) hh hq⟩

theorem relative (h : P.Solution Y) (g : Q.Solution Z) (H : P.Nearby Q δ ι)
    (ht : t ∈ piece) :
    |speed Y t-speed Z t|/speed Z t ≤ (16*cost L*L^2)*(δ+ι) := by
  have := cost_pos P.lp
  have := H.nn
  have := H.fn
  exact (P.ratio Q h g H (by positivity) ht
    (P.vary Q h g H (Ioc_subset_Icc_self ht))).trans_eq (by ring)

def accLip (L : ℝ) := 22*L+36*L*cost L

theorem acc_vary (h : P.Solution Y) (g : Q.Solution Z) (H : P.Nearby Q δ ι)
    (ht : t ∈ seg) :
    |P.rhs t (speed Y t)-Q.rhs t (speed Z t)| ≤ accLip L*(δ+ι)*n*mass n t := by
  have hl := P.lp
  have hn := P.np
  have hd := H.nn
  have he := H.fn
  have hs := mass_pos hn ht.1
  have hw : weight n t ≤ 2*mass n t := by
    have ha := mul_nonneg hn.le ht.1
    unfold weight mass
    nlinarith [sq_sqrt ha,sq_nonneg (√(n*t)-1)]
  have hh : |Q.linPart t| ≤ 9*L*n := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (Q.b t ht).1]
    linarith only [(Q.b t ht).2,H.toScale,Q.slow t ht,
      mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith [Q.hu]) Q.np.le]
  have hv := cost_pos hl
  rw [show P.rhs t (speed Y t)-Q.rhs t (speed Z t) =
    P.constPart t-Q.constPart t+((P.linPart t-Q.linPart t)*speed Y t+
      Q.linPart t*(speed Y t-speed Z t)) by unfold rhs; ring]
  have ha := mul_le_mul (P.lin_vary Q H ht) (P.speed_mass h ht)
    (show 0 ≤ speed Y t from sqrt_nonneg _) (by positivity)
  rw [← abs_of_nonneg (show 0 ≤ speed Y t from sqrt_nonneg _)] at ha
  have hb := mul_le_mul hh (P.vary Q h g H ht) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ha hb
  refine (abs_add_le _ _).trans ((add_le_add (P.const_vary Q H ht)
    ((abs_add_le _ _).trans (add_le_add ha hb))).trans ?_)
  unfold accLip
  linarith only [mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 18*L*n*cost L*(δ+ι) by positivity),
    mul_nonneg (mul_nonneg (mul_nonneg hl.le he) hn.le) hs.le]

end Fall
end KineticCanards.Speed
