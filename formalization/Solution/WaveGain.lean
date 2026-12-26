module
public import Solution.WaveWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One step of the uniform decay induction. The constants are allowed
to depend on ε and D, both strictly positive. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

def AlongBound (b : ℝ) (n : ℕ) (F : ℝ → Plane → ℂ) (C : ℝ) :=
  ∀ (t : ℝ) (k : Plane) (z : ℝ), 2 ≤ z → z^4 ≤ ‖k‖ →
    ∀ s ∈ Icc (-(1/z^2)) (0:ℝ), ‖(z^n) • F t (line k (bend b k) s)‖ ≤ C

theorem along_energy (H : MomentFlow K b a ε D μ) (h : Mode V)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hd : 0 < D) {n : ℕ} {C A B : ℝ}
    (h₀ : AlongBound b n (coeff μ V) C)
    (h₁ : AlongBound b n (zeroPart K b a ε D μ V) A)
    (h₂ : AlongBound b n (firstPart K D μ V) B)
    {M : ℝ} (hc : C ≤ M) (ha : 2/ε*A ≤ M) (hb' : 2/ε*B ≤ M)
    (t : ℝ) (k : Plane) {z : ℝ} (hz : 2 ≤ z) (hk : z^4 ≤ ‖k‖) :
    let E := fun s => ‖(z^n) • traveling b ε μ V t k s‖^2
    ∀ s ∈ Icc (-(1/z^2)) (0:ℝ), ∃ v, HasDerivAt E v s ∧
      v ≤ 2*M^2 + M^2/(D/ε) - D/ε*(k 0-k 1*s)^2 * E s := by
  intro E s hs
  obtain ⟨hr,hR⟩ := short_rate hb he hz hs
  have hp := (short_clock hb hz hs).1
  have hj : 0 < 1 + b*s := by linarith
  have hpos : 0 ≤ rate b ε s := (by positivity : 0 ≤ 1/ε).trans hr
  have hbase : D/ε ≤ rate b ε s * D := by
    rw [div_eq_mul_one_div, mul_comm (rate _ _ _)]
    exact mul_le_mul_of_nonneg_left hr hd.le
  have hdv := traveling_scaled H h hb.1 he t k hj (z^n)
  dsimp only at hdv
  refine ⟨_,hdv.norm_sq,?_⟩
  rw [← line_x b k s]
  apply rotation_energy _ _ (by positivity) hbase
  · exact (h₀ _ k z hz hk s hs).trans hc
  · rw [norm_smul,Real.norm_of_nonneg hpos]
    exact (mul_le_mul hR (h₁ _ k z hz hk s hs) (norm_nonneg _) (by positivity)).trans ha
  · rw [norm_smul,Real.norm_of_nonneg hpos,norm_mul,Complex.norm_I,one_mul]
    exact (mul_le_mul hR (h₂ _ k z hz hk s hs) (norm_nonneg _) (by positivity)).trans hb'

theorem decay_succ (H : MomentFlow K b a ε D μ) (h : Mode V)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hd : 0 < D) {n : ℕ}
    (hf : Decay n (coeff μ V))
    (ha : Decay n (zeroPart K b a ε D μ V)) (hg : Decay n (firstPart K D μ V)) :
    Decay (n+1) (coeff μ V) := by
  obtain ⟨C,hC,h₀⟩ := hf.on_line hb
  obtain ⟨A,hA,h₁⟩ := ha.on_line hb
  obtain ⟨B,hB,h₂⟩ := hg.on_line hb
  obtain ⟨U,hU,hu⟩ := hf
  let M := C + 2/ε*A + 2/ε*B
  let R := 2*M^2 + M^2/(D/ε)
  let Q := R + 16*(C^2+R)/(D/ε)
  have hR : 0 ≤ R := by unfold R; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨max (2*U) (√Q),by positivity,fun t k z hz hk => ?_⟩
  rw [pow_succ',mul_assoc]
  rcases le_total z 2 with hs|hs
  · exact le_max_of_le_left (mul_le_mul hs (hu t k z hz hk) (by positivity) (by norm_num))
  refine le_max_of_le_right (le_sqrt_of_sq_le ?_)
  have hc : C ≤ M := by unfold M; exact (le_add_of_nonneg_right
    (by positivity : 0 ≤ 2/ε*A)).trans (le_add_of_nonneg_right (by positivity))
  have haa : 2/ε*A ≤ M := by unfold M; exact (le_add_of_nonneg_left hC).trans (le_add_of_nonneg_right (by positivity))
  have hbb : 2/ε*B ≤ M := by unfold M; exact le_add_of_nonneg_left (by positivity)
  obtain ⟨⟨hn,hsh⟩,hz'⟩ := short hs
  have hh : 1/z^2 ∈ Icc (0:ℝ) 1 := ⟨hn,by linarith⟩
  have hi := h₀ (clock b ε t (-(1/z^2))) k z hs hk _ ⟨le_rfl,neg_nonpos.mpr hn⟩
  have hgain := energy_gain hh hz' (plane_coercive hh hz' hk) hR (by positivity : 0 < D/ε)
    (pow_le_pow_left₀ (norm_nonneg _) hi 2) (fun _ => sq_nonneg _)
    (along_energy H h hb he hd h₀ h₁ h₂ hc haa hbb t k hs hk)
  simpa only [traveling,clock_zero,line_zero,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ z^n),
    mul_pow] using hgain

theorem decay (H : MomentFlow K b a ε D μ) (h : Mode V)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hd : 0 < D) (n : ℕ) :
    Decay n (coeff μ V) := by
  induction n generalizing V with
  | zero =>
    obtain ⟨C,hC,hb⟩ := coeff_bound H h
    exact ⟨C,hC,fun t k _ _ _ => by simpa using hb t k⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := H.bound
    have hx (t : ℝ) : ‖(↑(K*x (μ t)) : ℂ)‖ ≤ |K| * M := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hM t) (abs_nonneg _)
    exact decay_succ H h hb he hd (ih h)
      ((ih (h.op _ _ _ _ _ _)).add ((ih h.dv).mul hx))
      (((ih ((Mode.voltage _ _).mul h)).add ((ih h).mul hx)).add ((ih h.dv).const _))

end KineticCanards.Transform
