import KAM.III.ProfileCertificateData
import KAM.III.ProfileWeights

/-! The rational endpoints enclose the algebraic weights. -/
noncomputable section
namespace KAM.III.Profile.Certificate

theorem golden_enclosed : (tauLower:ℝ) ≤ golden ∧ golden < (tauUpper:ℝ) := by
  have hg : 0 < (rootGrid:ℝ) := by norm_num [rootGrid]
  have hnat : rootLower^2 ≤ 5*rootGrid^2 := Nat.sqrt_le' _
  have hnat' : 5*rootGrid^2 < (rootLower+1)^2 := Nat.lt_succ_sqrt' _
  have hroot : (rootLower:ℝ) ≤ Real.sqrt 5*rootGrid := by
    have hq : (rootLower:ℝ)^2 ≤ 5*(rootGrid:ℝ)^2 := by exact_mod_cast hnat
    have hprod : (Real.sqrt 5*rootGrid)^2 = 5*(rootGrid:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact le_of_sq_le_sq (hq.trans_eq hprod.symm) (mul_nonneg (Real.sqrt_nonneg 5) hg.le)
  have hroot' : Real.sqrt 5*rootGrid < (rootLower:ℝ)+1 := by
    have hq : (5:ℝ)*(rootGrid:ℝ)^2 < ((rootLower:ℝ)+1)^2 := by exact_mod_cast hnat'
    have hprod : (Real.sqrt 5*rootGrid)^2 = 5*(rootGrid:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
    by_contra! h
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (rootLower:ℝ)+1) h 2
    exact (not_le.mpr (hprod ▸ hq)) hsq
  unfold tauLower tauUpper golden
  push_cast
  constructor
  · apply (div_le_iff₀ (show 0 < 2*(rootGrid:ℝ) by positivity)).2
    nlinarith only [hroot]
  · rw [tauLower]
    push_cast
    rw [← add_div]
    apply (lt_div_iff₀ (show 0 < 2*(rootGrid:ℝ) by positivity)).2
    nlinarith only [hroot']

theorem roundDown_le (q : ℚ) : roundDown q ≤ q := by
  have hg : 0 < (grid:ℚ) := by norm_num [grid]
  unfold roundDown
  exact (div_le_iff₀ hg).2 (Int.floor_le _)

theorem le_roundUp (q : ℚ) : q ≤ roundUp q := by
  have hg : 0 < (grid:ℚ) := by norm_num [grid]
  unfold roundUp
  exact (le_div_iff₀ hg).2 (Int.le_ceil _)

theorem weight_lower_sound (j : ℤ) : (weightLower j:ℝ) ≤ w j := by
  have he := golden_enclosed
  have hdist : |(j:ℝ)-golden| ≤ (outerDistance j:ℝ) := by
    unfold outerDistance
    push_cast
    apply abs_le.mpr
    refine ⟨?_,?_⟩
    · have h := le_abs_self ((tauUpper:ℝ)-(j:ℝ))
      rw [abs_sub_comm] at h
      linarith [h.trans (le_max_right |(j:ℝ)-(tauLower:ℝ)| _), he.2]
    · exact (sub_le_sub_left he.1 _).trans ((le_abs_self _).trans (le_max_left _ _))
  have hn : |(j:ℝ)-golden| > 0 := by
    obtain ⟨hl,hu⟩ := golden_bounds
    by_contra h
    have hj : (j:ℝ) = golden := sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (le_of_not_gt h) (abs_nonneg _)))
    have hf : 0 < j := by exact_mod_cast (show (0:ℝ) < (j:ℝ) by linarith)
    have hf' : j < 1 := by exact_mod_cast (show (j:ℝ) < (1:ℝ) by linarith)
    omega
  have hInv := inv_anti₀ (sq_pos_of_pos hn)
    (pow_le_pow_left₀ (abs_nonneg _) hdist 2)
  rw [sq_abs] at hInv
  unfold weightLower w
  exact (show (roundDown (((outerDistance j)^2)⁻¹):ℝ) ≤ (((outerDistance j:ℝ)^2)⁻¹) by
    have h := roundDown_le (((outerDistance j)^(2:ℕ))⁻¹); exact_mod_cast h).trans hInv

theorem grid_interval : 0 < (tauLower:ℝ) ∧ (tauUpper:ℝ) < 1 := by
  have he := golden_enclosed
  have hg := golden_tight
  have hwidth : (tauUpper:ℝ) = (tauLower:ℝ) + 1/(2*10^32) := by
    unfold tauUpper
    push_cast
    norm_num [rootGrid]
  rw [hwidth] at he
  constructor
  · linarith only [he.2,hg.1]
  · rw [hwidth]
    linarith only [he.1,hg.2]

theorem inner_pos (j : ℤ) : 0 < (innerDistance j:ℝ) := by
  obtain ⟨hl,hu⟩ := grid_interval
  have he := golden_enclosed
  unfold innerDistance
  push_cast
  apply lt_min
  · apply abs_pos.mpr
    rcases (show j ≤ 0 ∨ 1 ≤ j by omega) with hj|hj
    · have h : (j:ℝ) ≤ 0 := by exact_mod_cast hj
      linarith
    · have h : (1:ℝ) ≤ j := by exact_mod_cast hj
      linarith
  · apply abs_pos.mpr
    rcases (show j ≤ 0 ∨ 1 ≤ j by omega) with hj|hj
    · have h : (j:ℝ) ≤ 0 := by exact_mod_cast hj
      linarith
    · have h : (1:ℝ) ≤ j := by exact_mod_cast hj
      linarith

theorem inner_le_actual (j : ℤ) : (innerDistance j:ℝ) ≤ |(j:ℝ)-golden| := by
  obtain ⟨hl,hu⟩ := grid_interval
  have he := golden_enclosed
  unfold innerDistance
  push_cast
  rcases (show j ≤ 0 ∨ 1 ≤ j by omega) with hj|hj
  · have h : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    refine (min_le_left _ _).trans ?_
    rw [abs_of_nonpos (by linarith : (j:ℝ)-(tauLower:ℝ) ≤ 0),
      abs_of_nonpos (by linarith : (j:ℝ)-golden ≤ 0)]
    linarith
  · have h : (1:ℝ) ≤ j := by exact_mod_cast hj
    refine (min_le_right _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)-(tauUpper:ℝ)),
      abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)-golden)]
    linarith

theorem weight_upper_sound (j : ℤ) : w j ≤ (weightUpper j:ℝ) := by
  have hi := inner_pos j
  have hInv := inv_anti₀ (sq_pos_of_pos hi)
    (pow_le_pow_left₀ hi.le (inner_le_actual j) 2)
  rw [sq_abs] at hInv
  unfold w weightUpper
  exact hInv.trans (show (((innerDistance j:ℝ)^2)⁻¹) ≤
    (roundUp (((innerDistance j)^2)⁻¹):ℝ) by have h := le_roundUp (((innerDistance j)^(2:ℕ))⁻¹); exact_mod_cast h)

end KAM.III.Profile.Certificate



