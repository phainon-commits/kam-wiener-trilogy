import KAM.III.ProfileBesselSecond
import Mathlib.Analysis.Convex.Deriv

/-! Strict concavity of the one-harmonic score on the small-budget interval. -/
noncomputable section
namespace KAM.III.Profile
open Set Filter KAM.I.Strip
open scoped ComplexConjugate

def harmonicScoreTerm (k : ℕ) (j : ℤ) (z : ℝ) : ℝ :=
  w j * (conj (Complex.I^(j-1).natAbs)*harmonicDerivative k (j-1) z).re

def harmonicScore (k : ℕ) (z : ℝ) : ℝ := ∑' j, harmonicScoreTerm k j z

theorem harmonicScoreTerm_norm (k : ℕ) (j : ℤ) (z : ℝ) :
    ‖harmonicScoreTerm k j z‖ ≤ w j := by
  rw [harmonicScoreTerm,norm_mul,Real.norm_of_nonneg (weight_nonneg _),Real.norm_eq_abs]
  have hp : ‖conj (Complex.I^(j-1).natAbs)‖ = 1 := by simp [norm_pow]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (weight_nonneg _)).trans ?_
  rw [norm_mul,hp,one_mul]
  exact (mul_le_mul_of_nonneg_left (harmonicDerivative_norm k (j-1) z) (weight_nonneg _)).trans_eq
    (mul_one _)

theorem harmonicScore_hasDeriv (k : ℕ) (z : ℝ) :
    HasDerivAt (harmonicScore k) (harmonicScore (k+1) z) z := by
  have hd (j : ℤ) (y : ℝ) :
      HasDerivAt (harmonicScoreTerm k j) (harmonicScoreTerm (k+1) j y) y := by
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
      ((harmonicDerivative_hasDeriv k (j-1) y).const_mul _)).const_mul _
  have hu := tendstoUniformlyOn_tsum (f:=fun j y => harmonicScoreTerm (k+1) j y) (s:=univ)
    weight_summable (fun j y _ => harmonicScoreTerm_norm (k+1) j y)
  exact hasDerivAt_of_tendstoUniformlyOn
    (f:=fun S : Finset ℤ => fun y : ℝ => ∑ j ∈ S, harmonicScoreTerm k j y)
    isOpen_univ hu (Eventually.of_forall fun S y _ => HasDerivAt.fun_sum fun j _ => hd j y)
    (fun y _ => (Summable.of_norm_bounded weight_summable (fun j => harmonicScoreTerm_norm k j y)).hasSum)
    (mem_univ z)

theorem harmonicScore_zero (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    harmonicScore 0 z = B 1 (cosinePhase z) := by
  rw [cosine_score_bessel hz hz']
  apply tsum_congr
  intro j
  unfold harmonicScoreTerm
  rw [harmonicDerivative_zero]
  have he : unitCoeff (phaseExp (cosinePhase z)) (j-1) =
      Complex.I^(j-1).natAbs*(besselJ (j-1).natAbs z:ℂ) := by
    by_cases h : 0 ≤ j-1
    · have h' : ((j-1).natAbs:ℤ) = j-1 := by omega
      exact h' ▸ cosine_bessel_positive z (j-1).natAbs
    · have h' : -(((j-1).natAbs:ℕ):ℤ) = j-1 := by omega
      nth_rw 1 [← h',cosineExp_fourier_even]
      exact cosine_bessel_positive z (j-1).natAbs
  rw [he,← mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [norm_pow]

theorem harmonicScore_second_neg {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.35) :
    harmonicScore 2 z < 0 := by
  let a := fun j => harmonicScoreTerm 2 j z
  let g := fun j : ℤ => if j=1 then (-0.46:ℝ)*W else w j/2
  have ha : Summable a := Summable.of_norm_bounded weight_summable
    (fun j => harmonicScoreTerm_norm 2 j z)
  have hgw := weight_summable.mul_right (1/2:ℝ)
  have hg : Summable g := by
    have hh : g = Function.update (fun j => w j*(1/2:ℝ)) 1 (-0.46*W) := by
      funext j
      by_cases h : j=1 <;> simp [g,h,Function.update,div_eq_mul_inv]
    rw [hh]
    exact hgw.update _ _
  have hle (j : ℤ) : a j ≤ g j := by
    by_cases h : j=1
    · subst j
      simp only [a,g,if_true,harmonicScoreTerm,sub_self,Int.natAbs_zero,pow_zero,map_one,one_mul]
      rw [mul_comm (-0.46:ℝ)]
      exact mul_le_mul_of_nonneg_left (harmonicDerivative_center_second hz hz') (weight_nonneg 1)
    · simp only [a,g,harmonicScoreTerm,if_neg h]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_conj,norm_pow,Complex.norm_I,one_pow,one_mul]
      exact (harmonicDerivative_second_norm (j-1) z).trans_eq (by norm_num)
  have h := ha.tsum_le_tsum hle hg
  have hswitch (j : ℤ) : (if j=1 then 0 else g j) = (if j=1 then 0 else w j)*(1/2:ℝ) := by
    by_cases he : j=1 <;> simp [g,he,div_eq_mul_inv]
  rw [hg.tsum_eq_add_tsum_ite 1,tsum_congr hswitch,tsum_mul_right] at h
  have hmass := weight_summable.tsum_eq_add_tsum_ite 1
  change mass = W + _ at hmass
  change harmonicScore 2 z ≤ (-0.46:ℝ)*W + (∑' j, if j=1 then 0 else w j)*(1/2:ℝ) at h
  linarith only [h,hmass,mass_lt,peak_lower]

theorem cosine_score_strictConcave :
    StrictConcaveOn ℝ (Icc (0:ℝ) 0.35) (fun z => B 1 (cosinePhase z)) := by
  have hc : Continuous (harmonicScore 0) :=
    continuous_iff_continuousAt.mpr fun x => (harmonicScore_hasDeriv 0 x).continuousAt
  have hder (k : ℕ) : deriv (harmonicScore k) = harmonicScore (k+1) :=
    funext fun x => (harmonicScore_hasDeriv k x).deriv
  have h : StrictConcaveOn ℝ (Icc (0:ℝ) 0.35) (harmonicScore 0) := by
    apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) hc.continuousOn
    intro x hx
    change deriv (deriv (harmonicScore 0)) x < 0
    rw [hder 0,hder 1]
    exact harmonicScore_second_neg hx.1 hx.2
  refine h.congr ?_
  intro z hz
  exact harmonicScore_zero z hz.1 (hz.2.trans (by norm_num))

end KAM.III.Profile
