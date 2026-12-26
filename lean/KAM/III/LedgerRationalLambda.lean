import KAM.III.LedgerRationalCutoff
import KAM.III.LedgerSignedScale

noncomputable section
namespace KAM.III

def logPower (P y : ℝ) : ℝ := Real.log y/Real.log P

theorem rpow_logPower {P y : ℝ} (hP : 1 < P) (hy : 0 < y) : P^(logPower P y)=y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hP),logPower]
  have h := Real.log_pos hP
  rw [show Real.log P*(Real.log y/Real.log P)=Real.log y by field_simp [h.ne'],Real.exp_log hy]

theorem logPower_rpow {P u : ℝ} (hP : 1 < P) : logPower P (P^u)=u := by
  unfold logPower
  rw [Real.log_rpow (zero_lt_one.trans hP),mul_div_cancel_right₀ _ (Real.log_pos hP).ne']

theorem logPower_mono {P x y : ℝ} (hP : 1 < P) (hx : 0 < x) (hxy : x ≤ y) :
    logPower P x ≤ logPower P y := by
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos hP).le

def carrierSlack (P L : ℝ) : ℝ := max 0 (alpha-logPower P L)

theorem carrierSlack_exponents {P L : ℝ} (hP : 1 < P)
    (hL : P^(1.505-b₀) ≤ L) (hL' : L ≤ lStar P) :
    0 ≤ carrierSlack P L ∧ carrierSlack P L ≤ 0.00958 ∧
      alpha ≤ logPower P L+carrierSlack P L ∧
      logPower P L+carrierSlack P L ≤ alpha+0.0008 := by
  have hp := zero_lt_one.trans hP
  have hL₀ := (Real.rpow_pos_of_pos hp (1.505-b₀)).trans_le hL
  have low := logPower_mono hP (Real.rpow_pos_of_pos hp (1.505-b₀)) hL
  rw [logPower_rpow hP] at low
  unfold lStar kStar at hL'
  rw [← Real.rpow_add hp] at hL'
  have high := logPower_mono hP hL₀ hL'
  rw [logPower_rpow hP] at high
  unfold carrierSlack
  refine ⟨le_max_left _ _,max_le (by norm_num) ?_,?_,?_⟩
  · have H : alpha-1.505+b₀ ≤ 0.00958 := by norm_num [alpha,b₀]
    linarith
  · linarith [le_max_right 0 (alpha-logPower P L)]
  · rcases le_total 0 (alpha-logPower P L) with h|h
    · rw [max_eq_right h]
      linarith
    · simpa only [max_eq_left h,add_zero] using high

theorem physical_lambda_budget {P U ν δ L : ℝ} {z : Ledger.Point}
    (hP : 1 < P) (hU : 0 < U) (hL : 0 < L) (hν : 0 < ν)
    (hu : U^2 ≤ P) (hu' : P ≤ 2*U^2)
    (hmu : z.mu/100000=logPower P ν)
    (he : z.e/100000=carrierSlack P L)
    (hl : alpha ≤ logPower P L+carrierSlack P L)
    (hh : logPower P L+carrierSlack P L ≤ alpha+0.0008)
    (hδ : U*δ/ν ∈ Set.Icc (1/2:ℝ) 2) :
    P^z.loExp/2 ≤ L*δ/U ∧ L*δ/U ≤ 4*P^z.hiExp := by
  have hp := zero_lt_one.trans hP
  have hCompute : L*ν/P = P^(logPower P L+logPower P ν-1) := by
    rw [Real.rpow_sub hp,Real.rpow_add hp,rpow_logPower hP hL,rpow_logPower hP hν,Real.rpow_one]
  have hExp : P^z.loExp ≤ L*ν/P ∧ L*ν/P ≤ P^z.hiExp := by
    rw [hCompute]
    have H₁ : 0.51457 ≤ alpha-1 := by norm_num [alpha]
    have H₂ : alpha+0.0008-1 ≤ 0.51538 := by norm_num [alpha]
    unfold Ledger.Point.loExp Ledger.Point.hiExp Ledger.Point.lo Ledger.Point.hi
    unfold Ledger.Point.mu at hmu
    exact ⟨pow_order hP.le (by linarith),pow_order hP.le (by linarith)⟩
  have hEq : L*δ/U=(L*ν/U^2)*(U*δ/ν) := by field_simp
  rw [hEq]
  have h₀ : L*ν/P ≤ L*ν/U^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hu
  have h₁ : L*ν/U^2 ≤ 2*(L*ν/P) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : 0 < U^2) hp).2
    nlinarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ L*ν by positivity)]
  constructor
  · rw [div_eq_mul_inv]
    exact mul_le_mul (hExp.1.trans h₀) (by norm_num; exact hδ.1)
      (by norm_num) (by positivity)
  · have H : L*ν/U^2*(U*δ/ν) ≤ (2*P^z.hiExp)*2 :=
      mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left hExp.2 (by norm_num))) hδ.2
        (by linarith [hδ.1]) (by positivity)
    exact H.trans_eq (by ring)

end KAM.III
