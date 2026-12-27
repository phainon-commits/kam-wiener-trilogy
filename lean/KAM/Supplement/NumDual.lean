import KAM.Supplement.NumDualError
import KAM.Supplement.NumSingle

/-! Strict score intervals separating one observed mode from the two-sine witness. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.III.Profile.Certificate

def modeDualRows : Finset ℤ := (Finset.range 73).image modeDualOuter

theorem modeDualRows_mem (j : ℤ) : j ∈ modeDualRows ↔ j.natAbs ≤ 36 := by
  unfold modeDualRows
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hh := Finset.mem_range.mp hi
    unfold modeDualOuter
    omega
  · intro hj
    refine ⟨(j+36).toNat,Finset.mem_range.mpr (by omega),?_⟩
    unfold modeDualOuter
    omega

theorem modeDual_weight_summable : Summable (fun j : ℤ => w (j+1)) :=
  weight_summable.comp_injective (Equiv.addRight (1:ℤ)).injective

theorem modeDual_weight_tsum : (∑' j : ℤ, w (j+1)) = mass :=
  (Equiv.addRight (1:ℤ)).tsum_eq w

theorem modeDual_score_shift (p : Phase) :
    B 1 p = ∑' j : ℤ, w (j+1)*‖unitCoeff (phaseExp p) j‖ := by
  unfold B
  conv_lhs => rw [← (Equiv.addRight (1:ℤ)).tsum_eq]
  simp

def modeDualApproxScore : ℝ :=
  ∑ j ∈ modeDualRows, w (j+1)*(modeDualAbsRat j:ℝ)

theorem modeDualApproxScore_error :
    |B 1 modeDualPhase-modeDualApproxScore| ≤ 4/10^15 := by
  let a (j : ℤ) := w (j+1)*‖unitCoeff (phaseExp modeDualPhase) j‖
  let b (j : ℤ) := w (j+1)*‖unitCoeff modeDualApprox j‖
  have ha : Summable a := by
    apply modeDual_weight_summable.of_nonneg_of_le
    · exact fun j => mul_nonneg (weight_nonneg _) (norm_nonneg _)
    · intro j
      simpa only [a,mul_one] using mul_le_mul_of_nonneg_left
        (coeff_bound (fun x => (phaseExp_norm modeDualPhase x).le) j) (weight_nonneg (j+1))
  have hb : Summable b := by
    apply summable_of_ne_finset_zero (s:=modeDualRows)
    intro j hj
    have hl : 36 < j.natAbs := lt_of_not_ge (fun hn => hj ((modeDualRows_mem j).2 hn))
    simp [b,modeDualApprox_coeff_zero hl]
  have hs : (∑' j, b j) = modeDualApproxScore := by
    rw [tsum_eq_sum (s:=modeDualRows)]
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only [b]
      rw [modeDualApprox_coeff_abs]
    · intro j hj
      have hl : 36 < j.natAbs := lt_of_not_ge (fun hn => hj ((modeDualRows_mem j).2 hn))
      simp [b,modeDualApprox_coeff_zero hl]
  have he (j : ℤ) : |a j-b j| ≤ w (j+1)*(3/10^16:ℝ) := by
    dsimp only [a,b]
    rw [← mul_sub,abs_mul,abs_of_nonneg (weight_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (modeDualCoeff_error j))
      (weight_nonneg _)
  have he' := modeFiniteError ha hb modeDual_weight_summable he
  rw [hs,modeDual_weight_tsum] at he'
  rw [modeDual_score_shift]
  exact he'.trans (by linarith only [mass_lt_1137])

theorem modeDualApproxScore_rat :
    (modeDualRatScore weightLower:ℝ) ≤ modeDualApproxScore ∧
      modeDualApproxScore ≤ (modeDualRatScore weightUpper:ℝ) := by
  have hconv (W : ℤ → ℚ) :
      (modeDualRatScore W:ℝ) = ∑ j ∈ modeDualRows, (W (j+1):ℝ)*(modeDualAbsRat j:ℝ) := by
    unfold modeDualRatScore modeDualRows
    rw [modeTally_eq,Rat.cast_sum,Finset.sum_image (fun i _ k _ h => by unfold modeDualOuter at h; omega)]
    exact Finset.sum_congr rfl (fun _ _ => by push_cast; rfl)
  rw [hconv,hconv]
  constructor
  · exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
      (weight_lower_sound _) (by rw [← modeDualApprox_coeff_abs]; exact norm_nonneg _))
  · exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
      (weight_upper_sound _) (by rw [← modeDualApprox_coeff_abs]; exact norm_nonneg _))

theorem two_mode_witness_interval :
    (7.23347176157:ℝ) < B 1 modeDualPhase ∧ B 1 modeDualPhase < 7.23347176158 := by
  have hn := abs_le.mp modeDualApproxScore_error
  have hl : ((72334717615726/10^13:ℚ):ℝ) < (modeDualRatScore weightLower:ℝ) :=
    Rat.cast_lt.mpr modeDualScoreLower_check
  have hu : (modeDualRatScore weightUpper:ℝ) < ((72334717615727/10^13:ℚ):ℝ) :=
    Rat.cast_lt.mpr modeDualScoreUpper_check
  have hlo := hl.trans_le modeDualApproxScore_rat.1
  have hhi := modeDualApproxScore_rat.2.trans_lt hu
  norm_num at hlo hhi hn ⊢
  constructor
  · linarith only [hlo,hn.1]
  · linarith only [hhi,hn.2]

theorem two_mode_witness_seven_rows :
    (7.2331:ℝ) < ∑ j ∈ Finset.Icc (-3:ℤ) 3, w (j+1)*‖unitCoeff (phaseExp modeDualPhase) j‖ := by
  let S := Finset.Icc (-3:ℤ) 3
  have hs : S = (Finset.range 7).image (fun i : ℕ => (i:ℤ)-3) := by
    ext j
    unfold S
    rw [Finset.mem_Icc,Finset.mem_image]
    constructor
    · intro hj
      exact ⟨(j+3).toNat,Finset.mem_range.mpr (by omega),by omega⟩
    · rintro ⟨i,hi,rfl⟩
      have h := Finset.mem_range.mp hi
      omega
  have he : (modeDualRatSeven:ℝ) =
      ∑ j ∈ S, (weightLower (j+1):ℝ)*(modeDualAbsRat j:ℝ) := by
    unfold modeDualRatSeven
    rw [modeTally_eq,Rat.cast_sum,hs,Finset.sum_image (fun a _ b _ hab => by omega)]
    exact Finset.sum_congr rfl (fun _ _ => by push_cast; rfl)
  have hl : (modeDualRatSeven:ℝ) ≤ ∑ j ∈ S, w (j+1)*‖unitCoeff modeDualApprox j‖ := by
    rw [he]
    apply Finset.sum_le_sum
    intro j _
    rw [modeDualApprox_coeff_abs]
    exact mul_le_mul_of_nonneg_right (weight_lower_sound _) (by
      rw [← modeDualApprox_coeff_abs]
      exact norm_nonneg _)
  have hsum : (∑ j ∈ S, w (j+1)) ≤ mass := by
    simpa only [modeDual_weight_tsum] using
      modeDual_weight_summable.sum_le_tsum S (fun j _ => weight_nonneg _)
  have hterm (j : ℤ) :
      w (j+1)*‖unitCoeff modeDualApprox j‖ ≤
        w (j+1)*‖unitCoeff (phaseExp modeDualPhase) j‖+w (j+1)*(3/10^16:ℝ) := by
    have hn := (abs_norm_sub_norm_le (unitCoeff (phaseExp modeDualPhase) j)
      (unitCoeff modeDualApprox j)).trans (modeDualCoeff_error j)
    have hn' := (abs_le.mp hn).1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hn']) (weight_nonneg _)
  have hu := Finset.sum_le_sum (s:=S) (fun j _ => hterm j)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at hu
  have hcost := mul_le_mul_of_nonneg_right (hsum.trans mass_lt_1137.le)
    (show (0:ℝ) ≤ 3/10^16 by norm_num)
  have hcert : ((7233101/10^6:ℚ):ℝ) < (modeDualRatSeven:ℝ) := Rat.cast_lt.mpr modeDualSeven_check
  change (7.2331:ℝ) < ∑ j ∈ S, w (j+1)*‖unitCoeff (phaseExp modeDualPhase) j‖
  norm_num at hcert ⊢
  linarith only [hcert,hl,hu,hcost]

theorem single_two_mode_separation :
    Zsharp 1 = Zd 1 ∧ Zd 1 < B 1 modeDualPhase ∧ B 1 modeDualPhase ≤ Zd 2 :=
  ⟨Zsharp_one_eq_Zd_one,
    single_mode_interval.2.trans ((by norm_num : (7.2149766763654:ℝ) < 7.23347176157).trans
      two_mode_witness_interval.1),
    B_le_Zd modeDualPhase_degree _⟩

end KAM.Supplement
