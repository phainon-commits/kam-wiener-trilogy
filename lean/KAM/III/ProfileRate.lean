import KAM.III.ProfileWitness

/-! The choice of projection degree in the large-budget estimate. -/
noncomputable section
namespace KAM.III.Profile

def asymptoticRate (T : ℝ) := T^(-3/(s+2))

theorem rate_from_weighted_witness {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : ∀ D : ℕ, 0 < D → ∃ p : Phase,
      K-E*((D:ℝ)^3)⁻¹ ≤ B 1 p ∧ p.cost ≤ A*(D:ℝ)^(s-1))
    {T : ℝ} (hT : 1 ≤ T) :
    0 ≤ K-C T ∧ K-C T ≤
      (E+2*Real.pi*K*A*(2:ℝ)^(s-1))*asymptoticRate T := by
  have hT' := zero_lt_one.trans_le hT
  have hs : 0 < s+2 := by norm_num [s,r]
  have hs' : 0 ≤ s-1 := by norm_num [s,r]
  have hK : 0 ≤ K := (W_le_C hT'.le).trans (C_le_K hT') |>
    (fun h => (weight_nonneg 1).trans h)
  let R := T^(1/(s+2))
  let D : ℕ := ⌈R⌉₊
  have hR : 1 ≤ R := Real.one_le_rpow hT (by positivity)
  have hR' := zero_lt_one.trans_le hR
  have hDR : R ≤ (D:ℝ) := Nat.le_ceil _
  have hD : 0 < D := Nat.cast_pos.mp (hR'.trans_le hDR)
  have hD' : (D:ℝ) ≤ 2*R := by
    have hh : (D:ℝ) < R+1 := Nat.ceil_lt_add_one hR'.le
    linarith
  obtain ⟨p,hvalue,hcost⟩ := h D hD
  have hRrate : (R^3)⁻¹ = asymptoticRate T := by
    have he : -(1/(s+2)*((3:ℕ):ℝ)) = -3/(s+2) := by push_cast; ring
    unfold R asymptoticRate
    rw [← Real.rpow_natCast (T^(1/(s+2))) 3,
      ← Real.rpow_mul hT'.le (1/(s+2)) ((3:ℕ):ℝ),
      ← Real.rpow_neg hT'.le,he]
  have hRcost : R^(s-1)/T = asymptoticRate T := by
    have he : (1/(s+2))*(s-1)-1 = -3/(s+2) := by field_simp [hs.ne']; ring
    unfold R asymptoticRate
    rw [← Real.rpow_mul hT'.le (1/(s+2)) (s-1),
      ← Real.rpow_sub_one hT'.ne' ((1/(s+2))*(s-1)),he]
  have he₁ : ((D:ℝ)^3)⁻¹ ≤ asymptoticRate T := by
    rw [← hRrate]
    exact inv_anti₀ (pow_pos hR' _) (pow_le_pow_left₀ hR'.le hDR 3)
  have he₂ : (D:ℝ)^(s-1)/T ≤ (2:ℝ)^(s-1)*asymptoticRate T := by
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
      hD' hs') hT'.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hR'.le,mul_div_assoc,hRcost]
  have hlo : (1-2*Real.pi*p.cost/T)*B 1 p ≤ C T :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (B_nonneg _ _)).trans (objective_le hT' 1 p)
  have hu := mul_le_mul_of_nonneg_left (B_le_K 1 p)
    (show 0 ≤ 2*Real.pi*p.cost/T by have := p.cost_nonneg; positivity)
  have he : K-C T ≤ E*((D:ℝ)^3)⁻¹+(2*Real.pi*K)*(p.cost/T) := by
    nlinarith only [hvalue,hlo,hu,show (2*Real.pi*K)*(p.cost/T) = (2*Real.pi*p.cost/T)*K by ring]
  have hfa : p.cost/T ≤ A*((2:ℝ)^(s-1)*asymptoticRate T) := by
    refine (div_le_div_of_nonneg_right hcost hT'.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he₂ hA
  refine ⟨sub_nonneg.mpr (C_le_K hT'),he.trans ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left he₁ hE)
    (mul_le_mul_of_nonneg_left hfa (by positivity))).trans_eq (by ring)

end KAM.III.Profile
