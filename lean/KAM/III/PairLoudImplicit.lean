import Mathlib.Analysis.Calculus.Deriv.Prod
import KAM.III.PairLoudProfileCalculus
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace KAM.III.History.Loud
open Filter Set
open scoped Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def inverseEquation (ν : E) (v : E → ℝ) (z : E × ℝ) : ℝ :=
  z.2+v (z.1+z.2 • ν)

theorem inverseEquation_smooth (ν : E) {v : E → ℝ} {n : ℕ∞} (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (inverseEquation ν v) := by
  unfold inverseEquation
  fun_prop

theorem inverseEquation_partial (ν : E) {v : E → ℝ} (hv : Differentiable ℝ v)
    (x : E) (t : ℝ) :
    fderiv ℝ (inverseEquation ν v) (x,t) (0,1) =
      1+fderiv ℝ v (x+t • ν) ν := by
  have hline : HasDerivAt (fun u : ℝ => x+u • ν) ν t := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const ν).const_add x)
  have hpair : HasDerivAt (fun u : ℝ => (x,u)) (0,1) t := by
    simpa only [id_eq] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hc : Differentiable ℝ (inverseEquation ν v) := by unfold inverseEquation; fun_prop
  have h₁ : HasDerivAt (fun u : ℝ => inverseEquation ν v (x,u))
      (fderiv ℝ (inverseEquation ν v) (x,t) (0,1)) t :=
    (hc (x,t)).hasFDerivAt.comp_hasDerivAt t hpair
  have h₂ : HasDerivAt (fun u : ℝ => inverseEquation ν v (x,u))
      (1+fderiv ℝ v (x+t • ν) ν) t := by
    simpa only [inverseEquation,id_eq,Pi.add_def,Function.comp_def] using!
      (hasDerivAt_id t).add ((hv (x+t • ν)).hasFDerivAt.comp_hasDerivAt t hline)
  exact h₁.unique h₂

theorem profile_inverse_smooth [CompleteSpace E] (ν : E) {v : E → ℝ} {s : E → ℝ}
    {n : ℕ∞} (hn : n ≠ 0) (hv : ContDiff ℝ n v)
    (hs : ∀ x, s x = -v (x+s x • ν))
    (hline : ∀ x : E, ∀ t u : ℝ, |v (x+t • ν)-v (x+u • ν)| ≤ |t-u|/2)
    (hder : ∀ x, |fderiv ℝ v x ν| ≤ 1/2) :
    ContDiff ℝ n s := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let z : E × ℝ := (x,s x)
  let F := inverseEquation ν v
  let c := 1+fderiv ℝ v (x+s x • ν) ν
  have hc : 0 < c := by
    dsimp [c]
    linarith only [(abs_le.mp (hder (x+s x • ν))).1]
  have hav := hv.differentiable (by exact_mod_cast hn)
  have hpar : fderiv ℝ F z (0,1)=c := inverseEquation_partial ν hav x (s x)
  have hInv : (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=ℝ) (Units.mk0 c hc.ne')
    refine ⟨e,?_⟩
    apply ContinuousLinearMap.ext
    intro u
    have hu : ((0,u):E×ℝ) = u • ((0,1):E×ℝ) := by simp
    rw [ContinuousLinearMap.comp_apply]
    change c*u = fderiv ℝ F z (0,u)
    rw [hu,map_smul,hpar,smul_eq_mul,mul_comm]
  have hF := (inverseEquation_smooth ν hv).contDiffAt (x:=z)
  have hn' : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  refine (hF.contDiffAt_implicitFunction hn' hInv).congr_of_eventuallyEq ?_
  have hbase : F z=0 := by
    change s x+v (x+s x • ν)=0
    linarith only [hs x]
  filter_upwards [hF.eventually_apply_implicitFunction hn' hInv] with y hy
  refine profile_inverse_unique ν v hline (hs y) ?_
  change F (y,hF.implicitFunction hn' hInv y)=F z at hy
  rw [hbase] at hy
  dsimp [F,inverseEquation] at hy
  linarith only [hy]

end

end KAM.III.History.Loud
