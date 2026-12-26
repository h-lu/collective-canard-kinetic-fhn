module
public import Solution.PlanarEnergy
public import Solution.Lyapunov
import Mathlib.Tactic.Linarith

/-!
Global rest for both planar comparisons. The proof works without any
smallness assumption on the recovery rate. The offset interval is uniform
over the linear coefficient, including the isolated value c = 1.
-/

public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KineticCanards
namespace Planar

theorem converge {b c p ε : ℝ} (hb : 0 < b) (hc : c ≤ 1) (hε : 0 < ε)
    (hp : 0 < p) (hcp : c ≤ p ^ 2) (hbp : b * p ^ 2 < 1)
    {z : Plane} {u : ℝ → Plane} (hu : trajectory (field c b (offset b c p) ε) z u) :
    Tendsto u atTop (𝓝 (rest c p)) := by
  have hn : ∀ z, z ≠ rest c p → D b c p ε z < 0 :=
    fun _ h => rate_neg hb hp hcp hbp (coordinates_ne h)
  apply tendsto_of_lyapunov (isCompact_closedBall _ _) (trajectory_bounded hc hb hε hu)
    (V := V c p ε) (D := D b c p ε)
  · unfold V value
    fun_prop
  · unfold D rate loss
    fun_prop
  · simp [V, value]
  · exact fun _ h => value_pos hp hε (coordinates_ne h)
  · intro w
    rcases eq_or_ne w (rest c p) with rfl | h
    · simp [D, rate, loss]
    · exact (hn w h).le
  · exact hn
  · exact fun t ht => V_deriv hε (hu.2 t ht)

end Planar

open Planar

/-- The planar conclusion in Lemma 2.1 and (1.11), on a uniform closed interval. -/
theorem planar_globalRest {c b a ε : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hb : 0 < b) (hb' : b < 1 / 2) (ha : a ∈ Icc (a₀ b) (a₀ b + 1 / 8)) (hε : 0 < ε) :
    globalRest (field c b a ε) := by
  obtain ⟨p, hp, hcp, hbp, rfl⟩ := rest_location hb hb' hc ha
  refine ⟨rest c p, rest_eq .., ?_, fun z =>
    ⟨forward hc.2 hb hε z, fun _ hu => converge hb hc.2 hε hp hcp hbp hu⟩⟩
  intro w hw
  have hw' : trajectory (field c b (offset b c p) ε) w (fun _ => w) := by
    refine ⟨rfl, fun t _ => ?_⟩
    rw [hw]
    exact (hasDerivAt_const t w).hasDerivWithinAt
  exact tendsto_nhds_unique tendsto_const_nhds (converge hb hc.2 hε hp hcp hbp hw')

theorem isolated_globalRest {b a ε : ℝ} (hb : 0 < b) (hb' : b < 1 / 2)
    (ha : a ∈ Icc (a₀ b) (a₀ b + 1 / 8)) (hε : 0 < ε) :
    globalRest (field 1 b a ε) :=
  planar_globalRest ⟨zero_le_one, le_rfl⟩ hb hb' ha hε

theorem averaged_globalRest {K b a ε D : ℝ} (hK : 128 ≤ K)
    (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (ha : a ∈ Icc (a₀ b) (a₀ b + 1 / 8))
    (hε : 0 < ε) (hD : D ∈ Icc 0 K) :
    globalRest (field (1 - D / K) b a ε) := by
  have hk : 0 < K := by linarith
  apply planar_globalRest _ (b_pos hK hb.1) hb.2 ha hε
  exact ⟨sub_nonneg.mpr ((div_le_one hk).mpr hD.2),
    sub_le_self _ (div_nonneg hD.1 hk.le)⟩

end KineticCanards
