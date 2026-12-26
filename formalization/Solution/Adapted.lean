module
public import Solution.NonlinearProcess
import Mathlib.Tactic.Linarith

/-!
Independence on the actual product probability space. The past driver
is stopped as a continuous function before composing with the solution
operator. The initial law is unrestricted.
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace KineticCanards.Wiener
open Driven

def past (s : ℝ) (ω : Ω) (r : Iic s.toNNReal) := brownian r ω
def future (s : ℝ) (ω : Ω) (r : ℝ≥0) := brownian (s.toNNReal + r) ω - brownian s.toNNReal ω

def stopped (D s : ℝ) (ω : Ω) : Signal :=
  ⟨fun t => noise D ω (min t s), (noise D ω).continuous.comp (continuous_id'.min continuous_const)⟩

@[instance_reducible] def history (s : ℝ) : MeasurableSpace Ω := MeasurableSpace.comap (past s) inferInstance

theorem history_meas (s : ℝ) (r : ℝ≥0) (hr : r ≤ s.toNNReal) :
    Measurable[history s] (brownian r) := by
  have hp : Measurable[history s] (past s) := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨r,hr⟩ : Iic s.toNNReal)).comp hp

theorem stopped_meas (D s : ℝ) : Measurable[history s] (stopped D s) := by
  let _ : MeasurableSpace Ω := history s
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact measurable_const.mul
    ((history_meas s _ (Real.toNNReal_mono (min_le_right t s))).sub (history_meas s 0 zero_le))

theorem inc_independent (D : ℝ) {s t : ℝ} (hst : s ≤ t) :
    IndepFun (increment D s t) (past s) P := by
  have h : IndepFun (future s) (past s) P := isBrownianReal_brownian.indepFun_shift s.toNNReal
  let U := fun f : ℝ≥0 → ℝ => Real.sqrt (2*D) * f (t.toNNReal-s.toNNReal)
  have hu : Measurable U := measurable_const.mul (measurable_pi_apply _)
  have he : increment D s t = U ∘ future s := by
    ext ω
    simp only [increment,noise_sub,U,Function.comp_apply,future,
      add_tsub_cancel_of_le (Real.toNNReal_mono hst)]
  rw [he]
  exact h.comp hu measurable_id

theorem indep_of_history {α : Type*} [MeasurableSpace α] (D : ℝ) {s t : ℝ}
    (hst : s ≤ t) {X : Ω → α} (hm : Measurable[history s] X) :
    IndepFun X (increment D s t) P := by
  exact (indep_of_indep_of_le_right (inc_independent D hst) hm.comap_le).symm

theorem prod_indep {X : Space → Plane} {Y : Ω → ℝ} (q : Law)
    (hx : Measurable X) (hy : Measurable Y)
    (h : ∀ p : Plane, IndepFun (fun ω => X (p,ω)) Y P) :
    IndepFun X (fun z => Y z.2) (product q) := by
  let _ := q.property.1
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have hb : (product q) ((fun z => Y z.2) ⁻¹' B) = P (Y ⁻¹' B) := by
    change q.val.prod P (Prod.snd ⁻¹' (Y ⁻¹' B)) = _
    rw [← Measure.map_apply measurable_snd (hy hB)]
    exact congrArg (fun μ : Measure Ω => μ (Y ⁻¹' B)) Measure.snd_prod
  have hY : Measurable (fun z : Space => Y z.2) := hy.comp measurable_snd
  rw [hb,product,Measure.prod_apply ((hx hA).inter (hY hB)),
    Measure.prod_apply (hx hA),← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  exact lintegral_congr fun p => (h p).measure_inter_preimage_eq_mul A B hA hB

end KineticCanards.Wiener
namespace KineticCanards.Driven
open Wiener

variable {K b ε : ℝ} (h : Range K b ε) (a D : ℝ) (m : Signal) (q : Law)

theorem map_at {α : Type*} [MeasurableSpace α] {g : α → Signal} (p : Plane)
    (hg : Measurable g) {F : Plane × Signal → Plane} (hf : Continuous F) :
    Measurable (fun ω => F (p,g ω)) :=
  hf.measurable.comp (measurable_const.prodMk hg)

theorem state_adapted (p : Plane) {s : ℝ} (hs : 0 ≤ s) :
    Measurable[history s] (fun ω => state h a m p (noise D ω) s) := by
  have he : (fun ω => state h a m p (noise D ω) s) =
      (fun ω => state h a m p (stopped D s ω) s) := by
    ext ω : 1
    exact state_causal h a m hs (fun _ _ => rfl) (fun r hr => by
      simp [stopped,min_eq_left hr.2])
  rw [he]
  let _ : MeasurableSpace Ω := history s
  exact map_at p (stopped_meas D s) (state_input_continuous h a m hs)

theorem state_independent {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (random h a D m s) (fun z => increment D s t z.2) (product q) :=
  prod_indep q (random_meas h a m D hs) (measurable_inc _ _ _)
    (fun p => indep_of_history D hst (state_adapted h a D m p hs))

end KineticCanards.Driven
