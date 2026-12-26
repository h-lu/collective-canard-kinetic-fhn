module
public import Solution.ModerateLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact one-step expectation for a symmetric increment, continued through zero mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
variable {f g : E → ℝ}


def D₁ (f : E → ℝ) (p v : E) := fderiv ℝ f p v
def D₂ (f : E → ℝ) (p v : E) := fderiv ℝ (fderiv ℝ f) p v v

structure Probe (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  basic : Moderate f
  first : Moderate (fun p : E × E => D₁ f p.1 p.2)
  second : Moderate (fun p : E × E => D₂ f p.1 p.2)

namespace Probe

theorem test (hf : Test f) : Probe f := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  have hm := Moderate.compact hd.continuous (hf.compact.fderiv ℝ)
  have hn := Moderate.compact (hd.continuous_fderiv (by simp)) ((hf.compact.fderiv ℝ).fderiv ℝ)
  exact ⟨hf.smooth.of_le (by simp),Moderate.compact hf.cont hf.compact,
    (Moderate.identity.fst.comp hm).eval Moderate.identity.snd,
    ((Moderate.identity.fst.comp hn).eval Moderate.identity.snd).eval Moderate.identity.snd⟩

variable (hf : Probe f)
include hf

theorem along (p v : E) (t : ℝ) :
    HasDerivAt (fun s => f (p+s • v)) (D₁ f (p+t • v) v) t := by
  have hh : HasDerivAt (fun s : ℝ => p+s • v) v t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add p
  exact (hf.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ hh

theorem along₂ (p v : E) (t : ℝ) :
    HasDerivAt (fun s => D₁ f (p+s • v) v) (D₂ f (p+t • v) v) t := by
  have hh : HasDerivAt (fun s : ℝ => p+s • v) v t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add p
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.smooth.fderiv_right (by norm_num)
  have he := (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hh
  simpa only [map_zero,add_zero] using! he.clm_apply (hasDerivAt_const _ v)

theorem lift₁ {a v : F → E} (ha : Moderate a) (hv : Moderate v) :
    Moderate (fun p => D₁ f (a p) (v p)) := (ha.pair hv).comp hf.first

theorem lift₂ {a v : F → E} (ha : Moderate a) (hv : Moderate v) :
    Moderate (fun p => D₂ f (a p) (v p)) := (ha.pair hv).comp hf.second

end Probe

def rem (f : E → ℝ) (p v : E) (t : ℝ) :=
  total (fun s => (1-s)*D₂ f (p+s • (t • v)) v)

def diff (f : E → ℝ) (p b a : E) (t : ℝ) :=
  D₁ f p b + (rem f p (t • b+a) t+rem f p (t • b-a) t)/2

def gen (f : E → ℝ) (p b a : E) := D₁ f p b+D₂ f p a/2

theorem rem_zero (f : E → ℝ) (p v : E) : rem f p v 0 = D₂ f p v/2 := by
  simp only [rem,zero_smul,smul_zero,add_zero]
  rw [total.mul']
  have he : total (fun s => 1-s) = 1-1/2 := (total.sub (g := fun s => s) (f := fun _ => 1) continuousOn_const continuousOn_id).trans (by rw [total.const,total.id])
  erw [he]
  ring

theorem diff_zero (f : E → ℝ) (p b a : E) : diff f p b a 0 = gen f p b a := by
  simp only [diff,zero_smul,zero_add,zero_sub,rem_zero,gen,D₂,map_neg,
    neg_apply,neg_neg,add_self_div_two]

namespace Probe
variable (hf : Probe f)
include hf

theorem taylor (p v : E) (t : ℝ) :
    f (p+t • v) = f p+t*D₁ f p v+t^2*rem f p v t := by
  let w := t • v
  let F (s : ℝ) := f (p+s • w)+(1-s)*D₁ f (p+s • w) w
  let G (s : ℝ) := (1-s)*D₂ f (p+s • w) v
  have hc : Continuous G := (continuous_const.sub continuous_id).mul
    (hf.second.cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
      continuous_const))
  have hd (s : ℝ) : HasDerivAt F (t^2*G s) s := by
    refine ((hf.along p w s).add (((hasDerivAt_id' s).const_sub 1).mul
      (hf.along₂ p w s))).congr_deriv ?_
    simp only [G,D₂,w,map_smul,smul_apply,smul_eq_mul]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at he
  simp only [F,w,one_smul,zero_smul,sub_self,zero_mul,add_zero,sub_zero,one_mul,D₁,map_smul,smul_eq_mul] at he
  change t^2*rem f p v t = _ at he
  unfold D₁
  linarith

theorem identity (p b a : E) (t : ℝ) :
    (f (p+t • (t • b+a))+f (p+t • (t • b-a)))/2-f p = t^2*diff f p b a t := by
  rw [hf.taylor p _ t,hf.taylor p _ t,diff]
  simp only [D₁,map_add,map_sub,map_smul,smul_eq_mul]
  ring

theorem rem {a v : F → E} {t : F → ℝ} (ha : Moderate a) (hv : Moderate v) (ht : Moderate t) :
    Moderate (fun p => Response.rem f (a p) (v p) (t p)) := by
  have hs := (Moderate.identity (E := F × ℝ))
  exact Moderate.total (((Moderate.const 1).sub hs.snd).mul
    (hf.lift₂ ((hs.fst.comp ha).add (hs.snd.smul (hs.fst.comp (ht.smul hv)))) (hs.fst.comp hv)))

theorem operator {a b v : F → E} {t : F → ℝ} (ha : Moderate a) (hb : Moderate b)
    (hv : Moderate v) (ht : Moderate t) :
    Moderate (fun p => diff f (a p) (b p) (v p) (t p)) := by
  simp only [diff,div_eq_mul_inv]
  exact (hf.lift₁ ha hb).add (((hf.rem ha ((ht.smul hb).add hv) ht).add
    (hf.rem ha ((ht.smul hb).sub hv) ht)).mul (Moderate.const _))

end Probe
end KineticCanards.Response
