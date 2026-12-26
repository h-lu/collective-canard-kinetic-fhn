module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Collective canards in a kinetic FitzHugh–Nagumo population

The 46-page edition at c5e7f56aa7fc29f4796099717432a3ce907fa5f8, pp. 3–5.
The data for a family contain functions and numbers only. All their properties,
including existence of the flow, are obligations in the conclusions.
The joint target uses one family for Theorems 1.1, 1.2 and Corollary 1.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace KineticCanards

/-! ## Joint probability laws and the distributional equation -/

/-- The voltage and recovery plane with its Euclidean norm, in this order. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Borel probability laws with finite second moment. -/
abbrev Law := {μ : Measure Plane // IsProbabilityMeasure μ ∧ MemLp id 2 μ}

/-- Voltage mean of a joint law. -/
def x (μ : Law) : ℝ := ∫ p, p 0 ∂μ.val

/-- Recovery mean of a joint law. -/
def y (μ : Law) : ℝ := ∫ p, p 1 ∂μ.val

/-- Pushforward of the entire joint law by the recovery coordinate. -/
def recovery (μ : Law) : Measure ℝ := μ.val.map (fun p => p 1)

/-- All probability couplings with the two prescribed joint marginals. -/
def couplings (μ ν : Law) : Set (Measure (Plane × Plane)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = μ.val ∧ π.map Prod.snd = ν.val}

/-- Expected squared Euclidean separation under a transport plan. -/
def cost (π : Measure (Plane × Plane)) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) ∂π

/-- Quadratic Wasserstein distance. The product coupling has finite cost for laws in P₂. -/
def W₂ (μ ν : Law) : ℝ :=
  Real.sqrt (sInf (cost '' couplings μ ν)).toReal

/-- Continuity in W₂ relative to the time interval, including any endpoints. -/
def lawContinuous (I : Set ℝ) (μ : ℝ → Law) : Prop :=
  ∀ t ∈ I, ∀ d : ℝ, 0 < d → ∃ r : ℝ, 0 < r ∧
    ∀ s ∈ I, |s - t| < r → W₂ (μ s) (μ t) < d

/-- The cubic voltage nonlinearity in (1.1). -/
def f (v : ℝ) : ℝ := v - v ^ 3 / 3

/-- Space-time test operator adjoint to (1.2). The only second derivative is in voltage. -/
def generator (K b a ε D : ℝ) (μ : ℝ → Law) (ψ : ℝ × Plane → ℝ)
    (t : ℝ) (p : Plane) : ℝ :=
  let V := fun v : ℝ => ψ (t, !₂[v, p 1])
  let U := fun w : ℝ => ψ (t, !₂[p 0, w])
  deriv (fun s => ψ (s, p)) t +
    (f (p 0) - p 1 - K * (p 0 - x (μ t))) * deriv V (p 0) +
    ε * (p 0 + a - b * p 1) * deriv U (p 1) + D * deriv (deriv V) (p 0)

/-- Nonlinear Fokker–Planck equation in distributions on the interior of I.
The integral conditions rule out a zero supplied by a nonintegrable Bochner integral. -/
def FP (K b a ε D : ℝ) (I : Set ℝ) (μ : ℝ → Law) : Prop :=
  lawContinuous I μ ∧
  ∀ ψ : ℝ × Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ interior I ×ˢ (univ : Set Plane) →
    let G := generator K b a ε D μ ψ
    let H := fun t => ∫ p, G t p ∂(μ t).val
    (∀ t ∈ I, Integrable (G t) (μ t).val) ∧ IntegrableOn H I ∧ (∫ t in I, H t) = 0

/-- From every initial law a forward solution exists and is unique on t ≥ 0. -/
def wellPosed (K b a ε D : ℝ) : Prop :=
  ∀ q : Law, ∃ μ : ℝ → Law, μ 0 = q ∧ FP K b a ε D (Ici 0) μ ∧
    ∀ ν : ℝ → Law, ν 0 = q → FP K b a ε D (Ici 0) ν → EqOn ν μ (Ici 0)

/-- A smooth, nonnegative, time-periodic Lebesgue density at every phase. -/
def smoothDensity (μ : ℝ → Law) (P : ℝ) : Prop :=
  ∃ ρ : ℝ × Plane → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ z, 0 ≤ ρ z) ∧
    (∀ t p, ρ (t + P, p) = ρ (t, p)) ∧
    ∀ t, (μ t).val = (volume : Measure Plane).withDensity (fun p => ENNReal.ofReal (ρ (t, p)))

/-! ## The fold and the equal-height radius -/

/-- Lower endpoint of the offset interval in (1.5). -/
def a₀ (b : ℝ) : ℝ := 1 - 2 * b / 3

/-- Right derivative of the noisy fold offset at zero in (1.5). -/
def β (K b : ℝ) : ℝ := (b - 1 / 2) / K + 1 / K ^ 2

/-- Unnormalised voltage density (1.4) for positive D, input m and frozen recovery w. -/
def weight (K D m w v : ℝ) : ℝ :=
  Real.exp (((K * m - w) * v - (K - 1) * v ^ 2 / 2 - v ^ 4 / 12) / D)

/-- The normalised Gibbs law with input m has mean m. -/
def meanConsistent (K D m w : ℝ) : Prop :=
  let g := weight K D m w
  Integrable g ∧ Integrable (fun v => v * g v) ∧ 0 < (∫ v, g v) ∧
    (∫ v, v * g v) = m * (∫ v, g v)

/-- Candidate stationary curve, voltage minimum, local inverse and left landing distance.
The arguments of Φ and L are (D,x) and (D,R), respectively. -/
structure Geometry where
  dMax : ℝ
  Φ : ℝ → ℝ → ℝ
  xf : ℝ → ℝ
  star : ℝ → ℝ
  L : ℝ → ℝ → ℝ

/-- Offset at which recovery drift vanishes at the left fold. -/
def Geometry.af (g : Geometry) (b D : ℝ) : ℝ :=
  b * g.Φ D (g.xf D) - g.xf D

/-- A simple strict minimum on a fixed neighbourhood of the limiting voltage −1. -/
def Geometry.minimum (g : Geometry) (D : ℝ) : Prop :=
  g.xf D ∈ Ioo (-3 / 2) (-1 / 2) ∧ deriv (g.Φ D) (g.xf D) = 0 ∧
  0 < deriv (deriv (g.Φ D)) (g.xf D) ∧
  ∀ v ∈ Icc (-3 / 2) (-1 / 2), v ≠ g.xf D → g.Φ D (g.xf D) < g.Φ D v

/-- Equation (1.7) with its unique left root in (0,1), including D = 0. -/
def Geometry.landing (g : Geometry) (D R : ℝ) : Prop :=
  g.L D R ∈ Ioo 0 1 ∧ ∀ l ∈ Ioo (0 : ℝ) 1,
    g.Φ D (g.xf D - l) = g.Φ D (g.xf D + R) ↔ l = g.L D R

/-- The local curve, fold, slope, inverse D* and landing function on their used ranges. -/
def Geometry.valid (g : Geometry) (K b Rm η : ℝ) : Prop :=
  g.dMax ∈ Ioo 0 K ∧ g.xf 0 = -1 ∧ g.star (a₀ b) = 0 ∧
  (∀ v ∈ Icc (-4 : ℝ) 4, g.Φ 0 v = f v) ∧
  (∀ D ∈ Ioc 0 g.dMax, ∀ v ∈ Icc (-4 : ℝ) 4, ∀ w : ℝ,
    w = g.Φ D v ↔ meanConsistent K D v w) ∧
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g.Φ p.1 p.2) (Icc 0 g.dMax ×ˢ Icc (-4) 4) ∧
  ContDiffOn ℝ ∞ g.xf (Icc 0 g.dMax) ∧
  (∀ D ∈ Icc 0 g.dMax, g.minimum D ∧ ∀ R ∈ Ioc 0 Rm, g.landing D R) ∧
  HasDerivWithinAt (g.af b) (β K b) (Ici 0) 0 ∧ 0 < β K b ∧
  ∀ a ∈ Icc (a₀ b) (a₀ b + η), g.star a ∈ Icc 0 g.dMax ∧
    ∀ D ∈ Icc 0 g.dMax, g.af b D = a ↔ D = g.star a

/-! ## Deterministic comparisons and periodic laws -/

/-- The isolated cell at c = 1 and the first-order average (1.11) at c = 1 − D/K. -/
def field (c b a ε : ℝ) (p : Plane) : Plane :=
  !₂[c * p 0 - p 0 ^ 3 / 3 - p 1, ε * (p 0 + a - b * p 1)]

/-- A forward trajectory starting at p. At the initial time use the right derivative. -/
def trajectory (F : Plane → Plane) (p : Plane) (u : ℝ → Plane) : Prop :=
  u 0 = p ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t

/-- Unique equilibrium, global solution from every point, and convergence of every trajectory. -/
def globalRest (F : Plane → Plane) : Prop :=
  ∃ q : Plane, F q = 0 ∧ (∀ p, F p = 0 → p = q) ∧
    ∀ p : Plane, (∃ u, trajectory F p u) ∧
      ∀ u, trajectory F p u → Tendsto u atTop (𝓝 q)

/-- Candidate diffusivity, period, peak time and entire joint-law path. Time zero is the trough. -/
structure Cycle where
  D : ℝ
  P : ℝ
  peak : ℝ
  μ : ℝ → Law

/-- Mean voltage relative to the fold at the actual diffusivity of the cycle. -/
def Cycle.z (q : Cycle) (g : Geometry) (t : ℝ) : ℝ :=
  x (q.μ t) - g.xf q.D

/-- Maximum minus minimum mean voltage for a cycle in the specified phase convention. -/
def Cycle.osc (q : Cycle) : ℝ := x (q.μ q.peak) - x (q.μ 0)

/-- Periodic solution on all of ℝ with a single rise and fall, reaching exactly z = R. -/
def Cycle.periodic (q : Cycle) (g : Geometry) (K b a ε R : ℝ) : Prop :=
  q.D ∈ Ioc 0 g.dMax ∧ q.peak ∈ Ioo 0 q.P ∧ Function.Periodic q.μ q.P ∧
  FP K b a ε q.D univ q.μ ∧ smoothDensity q.μ q.P ∧
  q.z g q.peak = R ∧ StrictMonoOn (q.z g) (Icc 0 q.peak) ∧
  StrictAntiOn (q.z g) (Icc q.peak q.P)

/-- Distance to the full orbit, allowing any phase in a period. -/
def Cycle.distance (q : Cycle) (ν : Law) : ℝ :=
  sInf ((fun t => W₂ ν (q.μ t)) '' Icc 0 q.P)

/-- The upper diameter bound applies to every pair, the lower bound has a witnessing pair. -/
def Cycle.diameterBounds (q : Cycle) (c C R : ℝ) : Prop :=
  (∀ s ∈ Icc 0 q.P, ∀ t ∈ Icc 0 q.P, W₂ (q.μ s) (q.μ t) ≤ C * R) ∧
  ∃ s ∈ Icc 0 q.P, ∃ t ∈ Icc 0 q.P, c * R ≤ W₂ (q.μ s) (q.μ t)

/-- Lyapunov instability for the full equation. The escape radius is fixed per orbit. -/
def Cycle.unstable (q : Cycle) (K b a ε : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → ∃ ν : ℝ → Law,
    FP K b a ε q.D (Ici 0) ν ∧ q.distance (ν 0) ∈ Ioo 0 r ∧
    ∃ t : ℝ, 0 < t ∧ d ≤ q.distance (ν t)

/-- Continuity in radius at each R, uniformly over all rescaled phases.
The time at phase θ is θ times the period of the corresponding law. -/
def branchContinuous (B : ℝ → Cycle) (J : Set ℝ) : Prop :=
  ContinuousOn (fun R => (B R).P) J ∧ ContinuousOn (fun R => (B R).D) J ∧
  ∀ R ∈ J, ∀ d : ℝ, 0 < d → ∃ r : ℝ, 0 < r ∧ ∀ S ∈ J, |S - R| < r →
    ∀ θ ∈ Icc (0 : ℝ) 1, W₂ ((B S).μ (θ * (B S).P)) ((B R).μ (θ * (B R).P)) < d

/-- Two-sided comparison by the same strictly positive constants throughout the family. -/
def bounds (c C value scale : ℝ) : Prop := c * scale ≤ value ∧ value ≤ C * scale

/-- Constants, geometry and one family indexed in order by offset, recovery rate and radius. -/
structure Family where
  η : ℝ
  ε₀ : ℝ
  M₀ : ℝ
  c : ℝ
  C : ℝ
  g : Geometry
  cycle : ℝ → ℝ → ℝ → Cycle

/-- Closed radius range with the shrinking lower endpoint from Theorem 1.1. -/
def Family.radii (A : Family) (Rm ε : ℝ) : Set ℝ :=
  Icc (A.M₀ * ε ^ (1 / 6 : ℝ)) Rm

/-- The location, diameter and amplitude estimates (1.8)–(1.9). -/
def Family.estimates (A : Family) (a ε R : ℝ) : Prop :=
  let q := A.cycle a ε R
  bounds A.c A.C (q.D - A.g.star a) ε ∧ q.diameterBounds A.c A.C R ∧
  |q.osc - (R + A.g.L (A.g.star a) R)| ≤ A.C * ε * |Real.log ε| / R

/-- Both strict orderings and (1.10) for every ordered pair, with no minimal separation. -/
def Family.order (A : Family) (Rm a ε : ℝ) : Prop :=
  let B := A.cycle a ε
  let J := A.radii Rm ε
  StrictMonoOn (fun R => (B R).osc) J ∧ StrictAntiOn (fun R => (B R).D) J ∧
  ∀ R₁ ∈ J, ∀ R₂ ∈ J, R₁ < R₂ →
    bounds A.c A.C (((B R₁).D - (B R₂).D) / (R₂ ^ 2 - R₁ ^ 2))
      (ε * (A.g.star a + ε))

/-- The conclusions at one fixed offset and recovery rate. The branch equation varies only D. -/
def Family.branch (A : Family) (K b Rm a ε : ℝ) : Prop :=
  globalRest (field 1 b a ε) ∧
  A.M₀ * ε ^ (1 / 6 : ℝ) < Rm ∧ branchContinuous (A.cycle a ε) (A.radii Rm ε) ∧
  A.order Rm a ε ∧ ∀ R ∈ A.radii Rm ε,
    let q := A.cycle a ε R
    wellPosed K b a ε q.D ∧ q.periodic A.g K b a ε R ∧
    A.estimates a ε R ∧ q.unstable K b a ε

/-- All of Theorem 1.1. The constants are chosen before a, ε and all radii. -/
def Family.main (A : Family) (K b Rm : ℝ) : Prop :=
  0 < A.η ∧ 0 < A.ε₀ ∧ 1 ≤ A.M₀ ∧ 0 < A.c ∧ 0 < A.C ∧
  A.g.valid K b Rm A.η ∧ ∀ a ∈ Icc (a₀ b) (a₀ b + A.η),
    ∀ ε ∈ Ioo 0 A.ε₀, A.branch K b Rm a ε

/-! ## Fixed-marginal fast equilibria and repulsion on the rise -/

/-- Conditional Gibbs law in (5.2), expressed on every Borel rectangle.
The input is the voltage mean of the very same joint law. -/
def conditionalGibbs (K D : ℝ) (q : Law) : Prop :=
  let g := weight K D (x q)
  let Z := fun w => ∫ v, g w v
  (∀ w, Integrable (g w) ∧ 0 < Z w) ∧
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    let p := fun w => (∫ v in A, g w v) / Z w
    Measurable p ∧ q.val {z | z 0 ∈ A ∧ z 1 ∈ B} =
      ∫⁻ w in B, ENNReal.ofReal (p w) ∂(recovery q)

/-- The ε = 0 evolution on this parameter slice exists uniquely and preserves recovery. -/
def fastFlow (K b a D : ℝ) : Prop :=
  wellPosed K b a 0 D ∧ ∀ ν : ℝ → Law, FP K b a 0 D (Ici 0) ν →
    ∀ t ∈ Ici (0 : ℝ), recovery (ν t) = recovery (ν 0)

/-- Stability and local convergence in W₂ for all nearby laws in the recovery fibre. -/
def attracting (K b a D : ℝ) (q : Law) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ r : ℝ, 0 < r ∧ ∀ ν : ℝ → Law,
    FP K b a 0 D (Ici 0) ν → recovery (ν 0) = recovery q → W₂ (ν 0) q < r →
    (∀ t ∈ Ici (0 : ℝ), W₂ (ν t) q < d) ∧ Tendsto (fun t => W₂ (ν t) q) atTop (𝓝 0)

/-- Failure of Lyapunov stability in the same fibre, with arbitrarily close initial laws. -/
def unstableInFibre (K b a D : ℝ) (q : Law) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → ∃ ν : ℝ → Law,
    FP K b a 0 D (Ici 0) ν ∧ recovery (ν 0) = recovery q ∧ W₂ (ν 0) q ∈ Ioo 0 r ∧
    ∃ t : ℝ, 0 < t ∧ d ≤ W₂ (ν t) q

/-- The two open pieces of a rise, separated by z = 0. -/
inductive Side where
  | left
  | middle

/-- A stationary solution of the fast equation at the current D with prescribed marginal ζ,
the stated W₂ accuracy, and the stability behaviour of its side of the fold. -/
def tracks (side : Side) (K b a ε D C : ℝ) (μ : Law) (ζ : Measure ℝ) : Prop :=
  ∃ q : Law, recovery q = ζ ∧ FP K b a 0 D univ (fun _ => q) ∧
    conditionalGibbs K D q ∧ W₂ μ q ≤ C * Real.sqrt (ε * D) ∧
    (side = .left → attracting K b a D q) ∧ (side = .middle → unstableInFibre K b a D q)

/-- Translate the voltage coordinate of every cell by h and keep recovery unchanged. -/
def shift (h : ℝ) (p : Plane) : Plane := !₂[p 0 + h, p 1]

/-- Arbitrarily small positive shifts grow relative to the whole orbit. The perturbed
solution starts at time zero and is sampled after the unperturbed flight time t₂ − t₁. -/
def Cycle.expansion (q : Cycle) (K b a ε c t₁ t₂ : ℝ) : Prop :=
  ∀ hMax : ℝ, 0 < hMax → ∃ h ∈ Ioo 0 hMax, ∃ ν : ℝ → Law,
    (ν 0).val = (q.μ t₁).val.map (shift h) ∧ FP K b a ε q.D (Ici 0) ν ∧
    0 < q.distance (ν 0) ∧ q.distance (ν 0) ≤ h ∧
    Real.exp (c / ε) * q.distance (ν 0) ≤ q.distance (ν (t₂ - t₁))

/-- Positive-length interval [u,v] with margin d from the fold and the relevant turn.
Every closed interior interval has such a d > 0. -/
def Family.interiorArc (A : Family) (side : Side) (a R u v d : ℝ) : Prop :=
  u < v ∧ match side with
    | .left => -A.g.L (A.g.star a) R + d ≤ u ∧ v ≤ -d
    | .middle => d ≤ u ∧ v ≤ R - d

/-- Centred stationary graph φ_D at the left fold, as in (2.6). -/
def Geometry.phi (g : Geometry) (D z : ℝ) : ℝ :=
  g.Φ D (g.xf D + z) - g.Φ D (g.xf D)

/-- Slow elapsed time tends to the positive, finite integral of 1/B at D* from §5.1. -/
def Family.slowLimit (A : Family) (b a u v : ℝ) (entry exit : ℝ → ℝ) : Prop :=
  let φ := A.g.phi (A.g.star a)
  let Q := fun z => z - b * φ z
  let dt := fun z => deriv φ z / Q z
  let T := ∫ z in Icc u v, dt z
  (∀ z ∈ Icc u v, Q z ≠ 0 ∧ 0 < dt z) ∧ IntegrableOn dt (Icc u v) ∧ 0 < T ∧
    Tendsto (fun ε => ε * (exit ε - entry ε)) (𝓝[>] 0) (𝓝 T)

/-- Entry and exit on the rise in the current z coordinate, and both tracking estimates
at every intermediate time, including the endpoints. -/
def Cycle.passage (q : Cycle) (g : Geometry) (side : Side)
    (K b a ε u v t₁ t₂ C : ℝ) : Prop :=
  0 < t₁ ∧ t₁ < t₂ ∧ t₂ < q.peak ∧ q.z g t₁ = u ∧ q.z g t₂ = v ∧
  fastFlow K b a q.D ∧ ∀ t ∈ Icc t₁ t₂,
    tracks side K b a ε q.D C (q.μ t) (recovery (q.μ t)) ∧
    tracks side K b a ε q.D C (q.μ t) (Measure.dirac (y (q.μ t)))

/-- A fixed offset, radius and interior interval. The same entry and exit are used
in the slow limit, the tracking estimates and the middle-arc instability test. -/
def Family.arc (A : Family) (side : Side) (K b Rm a R u v C ε₁ : ℝ) : Prop :=
  ∃ entry exit : ℝ → ℝ, A.slowLimit b a u v entry exit ∧
    (∀ ε ∈ Ioo 0 ε₁, R ∈ A.radii Rm ε ∧
      (A.cycle a ε R).passage A.g side K b a ε u v (entry ε) (exit ε) C) ∧
    (side = .middle → ∃ c : ℝ, 0 < c ∧ ∃ ε₂ ∈ Ioc 0 ε₁, ∀ ε ∈ Ioo 0 ε₂,
      (A.cycle a ε R).expansion K b a ε c (entry ε) (exit ε))

/-- Theorem 1.2 on this family. A fixed positive margin makes the tracking bound uniform.
The growth exponent may depend on the chosen middle interval. -/
def Family.fast (A : Family) (K b Rm : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∃ ε₁ ∈ Ioc 0 A.ε₀,
    ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), ∀ R ∈ Ioc 0 Rm, ∀ side : Side, ∀ u v : ℝ,
      A.interiorArc side a R u v d → A.arc side K b Rm a R u v C ε₁

/-- Corollary 1.3 at every diffusivity of the same branch, including both endpoints. -/
def Family.contrast (A : Family) (K b Rm : ℝ) : Prop :=
  ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), ∀ ε ∈ Ioo 0 A.ε₀, ∀ R ∈ A.radii Rm ε,
    globalRest (field (1 - (A.cycle a ε R).D / K) b a ε)

/-! ## Comparison targets

Each placeholder specifies an open problem for the proof stage.
The last statement ties all three results to a single witness.
-/

/-- Theorem 1.1, including the isolated cell, uniform window and orbital instability. -/
theorem theorem_1_1 (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm := by
  sorry

/-- Theorem 1.2 on a branch with the full conclusions of Theorem 1.1. -/
theorem theorem_1_2 (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm ∧ A.fast K b Rm := by
  sorry

/-- Corollary 1.3 on a branch with the full conclusions of Theorem 1.1. -/
theorem corollary_1_3 (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm ∧ A.contrast K b Rm := by
  sorry

/-- Theorems 1.1 and 1.2 and Corollary 1.3 simultaneously, with one common branch. -/
theorem joint (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm ∧ A.fast K b Rm ∧ A.contrast K b Rm := by
  sorry

end KineticCanards
