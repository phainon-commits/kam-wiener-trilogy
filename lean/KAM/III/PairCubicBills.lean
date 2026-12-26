import KAM.III.PairCubicRows

noncomputable section
namespace KAM.III.History

theorem sparse_bill {p k W : ℝ} (hp : 1 ≤ p) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (_hk₀ : 0 ≤ k) (hW₀ : 0 ≤ W)
    (hk : k ≤ A*p^alpha) (hW : W ≤ B*p^(0.43:ℝ)) :
    k*W ≤ (A*B)*p^2 := by
  have hpos : 0 < p := zero_lt_one.trans_le hp
  have h := mul_le_mul hk hW hW₀ (mul_nonneg hA (Real.rpow_nonneg hpos.le _))
  refine h.trans ?_
  rw [show (A*p^alpha)*(B*p^(0.43:ℝ))=(A*B)*(p^alpha*p^(0.43:ℝ)) by ring,
    ← Real.rpow_add hpos, ← Real.rpow_two]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num [alpha])) (mul_nonneg hA hB)

theorem curvature_bill {p k W : ℝ} (hp : 1 ≤ p) {A B : ℝ} (hA : 0 ≤ A)
    (hW₀ : 0 ≤ W) (hk : k ≤ A*p^alpha) (hW : W ≤ B*p^(0.495:ℝ)) :
    p^(-(0.004:ℝ))*k*W ≤ (A*B)*p^2*(p^delta)^2 := by
  have hpos : 0 < p := zero_lt_one.trans_le hp
  have hh := mul_le_mul hk hW hW₀ (mul_nonneg hA (Real.rpow_nonneg hpos.le _))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hpos.le _)).trans_eq ?_
  rw [show p^(-(0.004:ℝ))*(A*p^alpha*(B*p^(0.495:ℝ))) =
      (A*B)*((p^(-(0.004:ℝ))*p^alpha)*p^(0.495:ℝ)) by ring,
    ← Real.rpow_add hpos,← Real.rpow_add hpos]
  have he : -(0.004:ℝ)+alpha+0.495=2+delta*2 := by unfold delta; ring
  rw [he,Real.rpow_add hpos, Real.rpow_mul hpos.le,Real.rpow_two,Real.rpow_two]
  ring

theorem raw_error_powers {p ρ : ℝ} (hp : 0 < p) :
    p^(-(0.004:ℝ))*ρ = (ρ/p^((1.72:ℝ)*(2-r)))*p^quietPower ∧
      p^(-(0.004:ℝ))*ρ*p^delta =
        (ρ/p^((1.72:ℝ)*(2-r)))*p^(-(36300657/7010000):ℝ) := by
  have hR := (Real.rpow_pos_of_pos hp ((1.72:ℝ)*(2-r))).ne'
  have he : p^(-(0.004:ℝ))*ρ = (ρ/p^((1.72:ℝ)*(2-r)))*p^quietPower := by
    rw [quietPower,show (1.72:ℝ)*(2-r)-0.004=(1.72:ℝ)*(2-r)+(-(0.004:ℝ)) by ring,
      Real.rpow_add hp]
    field_simp
  exact ⟨he,by rw [he,mul_assoc,← Real.rpow_add hp,loudPower_exact]⟩

end KAM.III.History
