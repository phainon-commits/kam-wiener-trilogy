import KAM.Supplement.NumDualFourier

/-! The explicit two-sine phase and its uniform Fourier approximation error. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.III.Profile.Certificate KAM.I.Strip

def modeDualPhase : Phase :=
  varAddPhase (modeSine 1 (by decide) modeDualAmplitudeA) (modeSine 2 (by decide) modeDualAmplitudeB)

theorem modeDualPhase_degree : degree 2 modeDualPhase := by
  intro j hj
  change (modeSine 1 (by decide) modeDualAmplitudeA).seq j +
    (modeSine 2 (by decide) modeDualAmplitudeB).seq j = 0
  rw [modeSine_degree 1 (by decide) modeDualAmplitudeA j (by omega),
    modeSine_degree 2 (by decide) modeDualAmplitudeB j hj,add_zero]

theorem modeDualTable_error {T : Array ℤ} {z : ℚ} (h : modeDualValidTable T z)
    (hz : 0 ≤ (z:ℝ)) (hz' : (z:ℝ) ≤ 1) :
    ∀ n ≤ 12, |besselJ n z-(modeDualRatRow T n:ℝ)| ≤ 1/10^18 := by
  intro n hn
  have he := List.all_eq_true.mp h n (by simpa using (show n < 13 by omega))
  have hd : modeBesselLow z n = modeDualRatRow T n ∧
      modeBesselHigh z n-modeDualRatRow T n ≤ 1/10^18 := of_decide_eq_true he
  have hl := modeBesselRounded hz (hz'.trans (by norm_num)) n
  rw [hd.1] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr hl.1)]
  have hu : ((modeBesselHigh z n-modeDualRatRow T n:ℚ):ℝ) ≤ ((1/10^18:ℚ):ℝ) :=
    Rat.cast_le.mpr hd.2
  push_cast at hu
  exact (sub_le_sub_right hl.2 _).trans hu

theorem modeDualSineApprox_error {T : Array ℤ} {z : ℚ} (h : modeDualValidTable T z)
    (hz : 0 ≤ (z:ℝ)) (hz' : (z:ℝ) ≤ 1)
    (ht : (z/2)^13/(Nat.factorial 13:ℕ) ≤ (1/10^18:ℚ)) (q : ℕ) (hq : 0 < q) (x : ℝ) :
    ‖phaseExp (modeSine q hq z) x-modeSineApprox (modeDualRatRow T) q x‖ ≤ 1/10^16 := by
  have H := modeSineApprox_error _ q hq hz hz' (modeDualTable_error h hz hz') x
  have ht' : (((z/2)^13/(Nat.factorial 13:ℕ):ℚ):ℝ) ≤ ((1/10^18:ℚ):ℝ) := Rat.cast_le.mpr ht
  push_cast at ht'
  linarith only [H,ht']

theorem modeDualApprox_error (x : ℝ) :
    ‖phaseExp modeDualPhase x-modeDualApprox x‖ ≤ 3/10^16 := by
  let f : ℂ := phaseExp (modeSine 1 (by decide) modeDualAmplitudeA) x
  let g : ℂ := phaseExp (modeSine 2 (by decide) modeDualAmplitudeB) x
  let a : ℂ := modeSineApprox (modeDualRatRow modeDualTableA) 1 x
  let b : ℂ := modeSineApprox (modeDualRatRow modeDualTableB) 2 x
  let E : ℝ := 1/10^16
  have hf : ‖f‖ = 1 := phaseExp_norm _ _
  have hg : ‖g‖ = 1 := phaseExp_norm _ _
  have ha : ‖f-a‖ ≤ E := modeDualSineApprox_error modeDualTableA_check
    (by norm_num [modeDualAmplitudeA]) (by norm_num [modeDualAmplitudeA])
    modeDualTailA_check 1 (by decide) x
  have hb : ‖g-b‖ ≤ E := modeDualSineApprox_error modeDualTableB_check
    (by norm_num [modeDualAmplitudeB]) (by norm_num [modeDualAmplitudeB])
    modeDualTailB_check 2 (by decide) x
  have haa : ‖a‖ ≤ 1+E := by
    calc
      ‖a‖ = ‖f+(a-f)‖ := by congr 1; ring
      _ ≤ ‖f‖+‖a-f‖ := norm_add_le _ _
      _ ≤ _ := by rw [hf,norm_sub_rev]; exact add_le_add le_rfl ha
  unfold modeDualPhase
  rw [varPhaseExp_add]
  change ‖f*g-a*b‖ ≤ _
  have he : f*g-a*b = (f-a)*g+a*(g-b) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,hg,mul_one]
  exact (add_le_add ha (mul_le_mul haa hb (norm_nonneg _) (by positivity))).trans
    (by norm_num [E])

theorem modeDualCoeff_error (j : ℤ) :
    ‖unitCoeff (phaseExp modeDualPhase) j-unitCoeff modeDualApprox j‖ ≤ 3/10^16 := by
  have hc : Continuous (phaseExp modeDualPhase) := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp modeDualPhase.continuous).mul continuous_const)
  exact coeff_perturb hc modeDualApprox_continuous _ modeDualApprox_error j

end KAM.Supplement
