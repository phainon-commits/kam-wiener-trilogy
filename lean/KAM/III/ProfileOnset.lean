import KAM.III.ProfileContinuity
import KAM.III.ProfileDual

/-! A one-harmonic witness for amplification above the first threshold. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

def cosineSeq (z : ℝ) (j : ℤ) : ℂ := if j = 1 ∨ j = -1 then ((z/2:ℝ):ℂ) else 0

def cosinePhase (z : ℝ) : Phase where
  seq := cosineSeq z
  weighted := summable_of_ne_finset_zero (s:={1,-1}) (fun j hj => by
    have hj' : ¬ (j=1 ∨ j=(-1:ℤ)) := fun h => hj (by simpa using h)
    simp [cosineSeq,hj'])
  real := fun j => by
    have he : (-j = 1 ∨ -j = -1) ↔ (j = 1 ∨ j = -1) := by omega
    rw [cosineSeq,cosineSeq]
    by_cases h : j = 1 ∨ j = -1
    · rw [if_pos (he.mpr h),if_pos h,Complex.conj_ofReal]
    · rw [if_neg (fun h' => h (he.mp h')),if_neg h,map_zero]
  mean_zero := by norm_num [cosineSeq]

theorem cosine_cost (z : ℝ) : (cosinePhase z).cost = |z| := by
  unfold Phase.cost KAM.I.Wiener.size
  have hfin : ∀ j ∉ ({1,-1}:Finset ℤ),
      KAM.I.Wiener.weight s j*‖(cosinePhase z).seq j‖ = 0 := by
    intro j hj
    have hj' : ¬ (j=1 ∨ j=(-1:ℤ)) := fun h => hj (by simpa using h)
    simp [cosinePhase,cosineSeq,hj']
  rw [tsum_eq_sum hfin]
  norm_num [cosinePhase,cosineSeq,KAM.I.Wiener.weight,Complex.norm_real,Real.norm_eq_abs,abs_div]

theorem coeff_linear_phase (p : Phase) (j : ℤ) :
    unitCoeff (fun x => 1+(p.val x:ℂ)*Complex.I) j =
      (if j=0 then 1 else 0) + p.seq j*Complex.I := by
  have hv (x : ℝ) : (p.val x:ℂ) = eval p.seq x := p.real.eval_real x
  have hC : Continuous (fun x : ℝ => (p.val x:ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp p.continuous).mul continuous_const
  unfold unitCoeff
  simp_rw [add_mul,one_mul]
  rw [intervalIntegral.integral_add (f:=fun x => wave (-j) x)
    (g:=fun x => (p.val x:ℂ)*Complex.I*wave (-j) x)
    ((wave_continuous (-j)).intervalIntegrable _ _)
    ((hC.mul (wave_continuous (-j))).intervalIntegrable _ _),
    integral_wave]
  simp only [neg_eq_zero]
  congr 1
  have he (x : ℝ) : ((p.val x:ℂ)*Complex.I)*wave (-j) x =
      (eval p.seq x*conj (wave j x))*Complex.I := by
    rw [hv,wave_conjugate]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,p.stripMem.fourier le_rfl j]

theorem coeff_phase_linear_error (p : Phase) (h : p.cost ≤ 1) (j : ℤ) :
    ‖unitCoeff (phaseExp p) j - ((if j=0 then 1 else 0)+p.seq j*Complex.I)‖ ≤ p.cost^2 := by
  rw [← coeff_linear_phase p]
  have hC : Continuous (phaseExp p) := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hg : Continuous (fun x : ℝ => (1:ℂ)+(p.val x:ℂ)*Complex.I) := continuous_const.add
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  apply coeff_perturb hC hg (p.cost^2) _ j
  intro x
  have hx : ‖(p.val x:ℂ)*Complex.I‖ ≤ p.cost := by
    simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using p.val_bound x
  unfold phaseExp
  rw [← sub_sub]
  exact (Complex.norm_exp_sub_one_sub_id_le (hx.trans h)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx 2)

def initialSlope : ℝ := (w 0+w 2)/2
def onset : ℝ := 2*Real.pi*W/initialSlope

theorem initialSlope_pos : 0 < initialSlope := by
  have hw : 0 < w 0 := by
    unfold w
    exact inv_pos.mpr (sq_pos_of_ne_zero (by have := golden_bounds.1; push_cast; linarith))
  exact div_pos (add_pos_of_pos_of_nonneg hw (weight_nonneg _)) (by norm_num)

theorem cosine_value {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    W+initialSlope*z-(w 0+w 1+w 2)*z^2 ≤ B 1 (cosinePhase z) := by
  let p := cosinePhase z
  have hc : p.cost = z := by dsimp [p]; rw [cosine_cost,abs_of_nonneg hz]
  have hnorm (j : ℤ) :
      ‖(if j=0 then 1 else (0:ℂ))+p.seq j*Complex.I‖ - z^2 ≤
        ‖unitCoeff (phaseExp p) j‖ := by
    have h := coeff_phase_linear_error p (hc ▸ hz') j
    rw [hc] at h
    linarith [norm_sub_norm_le ((if j=0 then 1 else 0)+p.seq j*Complex.I)
      (unitCoeff (phaseExp p) j),norm_sub_rev (unitCoeff (phaseExp p) j)
      ((if j=0 then 1 else 0)+p.seq j*Complex.I)]
  have h₀ : z/2-z^2 ≤ ‖unitCoeff (phaseExp p) (-1)‖ := by
    have h := hnorm (-1)
    norm_num [p,cosinePhase,cosineSeq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz] at h ⊢
    linarith only [h]
  have h₁ : 1-z^2 ≤ ‖unitCoeff (phaseExp p) 0‖ := by
    simpa [p,cosinePhase,cosineSeq] using hnorm 0
  have h₂ : z/2-z^2 ≤ ‖unitCoeff (phaseExp p) 1‖ := by
    have h := hnorm 1
    norm_num [p,cosinePhase,cosineSeq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz] at h ⊢
    linarith only [h]
  have hs : Summable (fun j => w j*‖unitCoeff (phaseExp p) (j-1)‖) := by
    have hd (j : ℤ) : w j*‖unitCoeff (phaseExp p) (j-1)‖ ≤ w j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (coeff_bound (f:=phaseExp p) (fun x => (phaseExp_norm p x).le) (j-1)) (weight_nonneg j)
    exact weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) hd
  refine le_trans ?_ (hs.sum_le_tsum ({0,1,2}:Finset ℤ) (fun j _ =>
    mul_nonneg (weight_nonneg _) (norm_nonneg _)))
  norm_num
  unfold initialSlope W
  nlinarith only [mul_le_mul_of_nonneg_left h₀ (weight_nonneg 0),
    mul_le_mul_of_nonneg_left h₁ (weight_nonneg 1),
    mul_le_mul_of_nonneg_left h₂ (weight_nonneg 2)]

theorem above_onset {T : ℝ} (hT : 0 < T) (h : onset < T) : W < C T := by
  let a := 2*Real.pi/T
  let M := w 0+w 1+w 2
  let e := initialSlope-a*W
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg (add_nonneg (weight_nonneg _) (weight_nonneg _)) (weight_nonneg _)
  have he : 0 < e := by
    unfold onset at h
    have he₁ := (div_lt_iff₀ initialSlope_pos).1 h
    have he₂ : a*W < initialSlope := by
      dsimp [a]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hT).2 (by linarith)
    exact sub_pos.mpr he₂
  let z := min 1 (min (1/(a+1)) (e/(2*(M+a*initialSlope+1))))
  have hz : 0 < z := by
    dsimp [z]
    exact lt_min (by norm_num) (lt_min (by positivity)
      (div_pos he (by positivity [initialSlope_pos])))
  have hz' : z ≤ 1 := min_le_left _ _
  have hza : z ≤ 1/(a+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hze : z ≤ e/(2*(M+a*initialSlope+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hm : 0 < M+a*initialSlope+1 := by positivity [initialSlope_pos]
  have hbudget : 0 ≤ 1-a*z := by
    have h := (le_div_iff₀ (show 0 < a+1 by positivity)).1 hza
    nlinarith only [h,hz]
  have hdiff : 0 < (1-a*z)*(W+initialSlope*z-M*z^2)-W := by
    have h := (le_div_iff₀ (show 0 < 2*(M+a*initialSlope+1) by positivity)).1 hze
    have hh := mul_le_mul_of_nonneg_right h hz.le
    have h1 : 0 ≤ a*M*z^3 := by positivity
    have h2 : 0 < e*z := mul_pos he hz
    have h3 : 0 ≤ z^2 := sq_nonneg z
    dsimp [e] at hh h2
    nlinarith only [hh,h1,h2,h3]
  refine (show W < (1-a*z)*(W+initialSlope*z-M*z^2) by linarith).trans_le ?_
  have hh := mul_le_mul_of_nonneg_left (cosine_value hz.le hz') hbudget
  refine hh.trans ?_
  have hp : penalty T (cosinePhase z).cost = 1-a*z := by
    unfold penalty
    rw [cosine_cost,abs_of_nonneg hz.le]
    have he' : 2*Real.pi*z/T = a*z := by dsimp [a]; ring
    rw [he',max_eq_left hbudget]
  rw [← hp]
  exact objective_le hT 1 (cosinePhase z)

end KAM.III.Profile
