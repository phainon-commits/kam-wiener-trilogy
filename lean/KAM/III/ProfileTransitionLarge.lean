import KAM.III.ProfileLogEval

/-! Replace the large-budget constant by the profile with relative error. -/
noncomputable section
namespace KAM.III.Profile

theorem large_transition_replacement :
    ∃ M ≥ 0, ∀ {P T : ℝ}, 1 ≤ P → P^(0.0001:ℝ) ≤ T →
      K ≤ (1+M*P^(-c₀))*C T := by
  obtain ⟨M,hM,h⟩ := profile_large_budget
  refine ⟨M/6.85,div_nonneg hM (by norm_num),?_⟩
  intro P T hP hT
  have hP' := zero_lt_one.trans_le hP
  have hD : 0 < P^(0.0001:ℝ) := Real.rpow_pos_of_pos hP' _
  have hT' : 1 ≤ T := (Real.one_le_rpow hP (by norm_num)).trans hT
  have hB := (h T hT').2
  have hrate : asymptoticRate T ≤ P^(-c₀) := by
    have he : -3/(s+2) ≤ 0 := by norm_num [s,r]
    unfold asymptoticRate
    refine (Real.rpow_le_rpow_of_nonpos hD hT he).trans ?_
    rw [← Real.rpow_mul hP'.le]
    exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num [s,r,c₀])
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hrate hM)
  have hC := peak_lower.trans (W_le_C (zero_le_one.trans hT'))
  have hM' : 0 ≤ M/6.85*P^(-c₀) := by positivity
  have hM_eq : M/6.85*P^(-c₀)*6.85 = M*P^(-c₀) := by ring
  have hC' := mul_le_mul_of_nonneg_left hC hM'
  rw [hM_eq] at hC'
  nlinarith only [hB',hC']

end KAM.III.Profile
