import KAM.III.ProfileGoldenTest

/-! Assembly of both sharp linear lower rows for the actual sparse pairs. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II

theorem delayed_Q_squared {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ) :
    (h.Q j:ℝ)^2 ≤ h.U (j+1) := by
  let U : ℝ := h.U (j+1)
  let Q : ℝ := h.Q j
  have hU : 0 < U := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hQ₁ : 1 ≤ Q := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hQ := zero_lt_one.trans_le hQ₁
  have H := h.delay_eq j
  change U^(4-r) ≤ Q^(2-r) at H
  rw [show 4-r= -(1.01:ℝ) by norm_num [r],show 2-r= -(3.01:ℝ) by norm_num [r],
    Real.rpow_neg hU.le,Real.rpow_neg hQ.le] at H
  have H' := (inv_le_inv₀ (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hQ _)).mp H
  have H'' := Real.rpow_le_rpow (by positivity : 0 ≤ Q^(3.01:ℝ)) H'
    (by norm_num : 0 ≤ (1/1.01:ℝ))
  rw [← Real.rpow_mul hQ.le,← Real.rpow_mul hU.le,
    show (1.01:ℝ)*(1/1.01)=1 by norm_num,Real.rpow_one] at H''
  rw [← Real.rpow_two]
  exact (Real.rpow_le_rpow_of_exponent_le hQ₁ (by norm_num)).trans H''

theorem sparse_cluster_small_errors {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ) :
    let P : ℝ := h.P j
    let Q : ℝ := h.Q j
    let u := CF.pair hw (h.index j+1)
    (P/Q ≤ 2*P^(-0.01:ℝ)) ∧ (1/Q^2 ≤ 4*P^(-0.01:ℝ)) ∧
      |clusterTheta u-golden| ≤ 16*P^(-0.01:ℝ) := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let U : ℝ := h.U (j+1)
  let R := P^(-0.01:ℝ)
  let u := CF.pair hw (h.index j+1)
  have hP₁ : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hP := zero_lt_one.trans_le hP₁
  have hQ₁ : 1 ≤ Q := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hQ := zero_lt_one.trans_le hQ₁
  have hQR : P^(1.72:ℝ)/2 ≤ Q := (h.Q_bounds j).1
  have hPU := delayed_Q_squared h j
  change Q^2 ≤ U at hPU
  have hU : 0 < U := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have h₁ : P/Q ≤ 2*R := by
    calc
      _ ≤ P/(P^(1.72:ℝ)/2) := div_le_div_of_nonneg_left hP.le (by positivity) hQR
      _ = 2*P^(-0.72:ℝ) := by
        rw [div_div_eq_mul_div,show P*2=2*P^(1:ℝ) by rw [Real.rpow_one]; ring,
          mul_div_assoc,← Real.rpow_sub hP]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)) (by norm_num)
  have h₂ : Q/U ≤ 1/Q := by
    refine (div_le_div_of_nonneg_left hQ.le (sq_pos_of_pos hQ) hPU).trans_eq ?_
    field_simp [hQ.ne']
  have h₃ : 1/Q^2 ≤ 4*R := by
    calc
      _ ≤ 1/(P^(1.72:ℝ)/2)^2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) hQR 2)
      _ = 4*P^(-3.44:ℝ) := by
        rw [div_pow,div_div_eq_mul_div,one_mul,
          ← Real.rpow_natCast (P^(1.72:ℝ)) 2,← Real.rpow_mul hP.le,
          show (1.72:ℝ)*(2:ℕ)=3.44 by norm_num,Real.rpow_neg hP.le,div_eq_mul_inv]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hP₁ (by norm_num)) (by norm_num)
  have hθ := forward_golden_error h j
  change |clusterTheta u-golden| ≤ 4*(Q/U)^2 at hθ
  have hδ : |clusterTheta u-golden| ≤ 16*R := by
    have H := pow_le_pow_left₀ (div_nonneg hQ.le hU.le) h₂ 2
    have HH : (Q/U)^2 ≤ 1/Q^2 := H.trans_eq (by rw [div_pow,one_pow])
    linarith only [hθ,HH,h₃]
  exact ⟨h₁,h₃,hδ⟩

theorem linear_cluster_lower {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j N : ℕ)
    (hN : N+1 ≤ h.Q j) :
    ∃ q : ℕ, N < q ∧
      clusterLambda (h.P j) (h.Q j) N W*(1-512*clusterLinearError (h.P j) N) ≤
        4*Real.pi^2*Strip.K ω r q := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let k : ℝ := (N:ℝ)+1
  let R := P^(-0.01:ℝ)
  let u := CF.pair hw (h.index j+1)
  have hP : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hk : 0 < k := by unfold k; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨h₁,_,hδ⟩ := sparse_cluster_small_errors h j
  change P/Q ≤ 2*R at h₁
  change |clusterTheta u-golden| ≤ 16*R at hδ
  have hτ : (0.3:ℝ) < 1-golden := by linarith [golden_bounds.2]
  have hδ' : |clusterTheta u-golden|/(1-golden) ≤ (160/3:ℝ)*R := by
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0:ℝ)<0.3) hτ.le).trans ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.3)]
    linarith only [hδ]
  have hcost : 8*(P/Q+|clusterTheta u-golden|/(1-golden)) ≤ 512*(R+P/k) := by
    linarith only [h₁,hδ',hR,div_nonneg hP.le hk.le]
  by_cases hdom : W*Q^(2-r) ≤ gain r P Q k
  · obtain ⟨q,hq,hl⟩ := P_multiple_test h j N
    refine ⟨q,hq,?_⟩
    change max (gain r P Q k) (W*Q^(2-r))*(1-512*(R+P/k)) ≤ _
    rw [max_eq_left hdom]
    have hh : 1-512*(R+P/k) ≤ 1-8*P/k := by
      rw [mul_div_assoc]
      linarith only [hR,div_nonneg hP.le hk.le]
    exact (mul_le_mul_of_nonneg_left hh
      (by unfold gain; positivity)).trans hl
  · refine ⟨h.Q j+h.P j,by omega,?_⟩
    change max (gain r P Q k) (W*Q^(2-r))*(1-512*(R+P/k)) ≤ _
    rw [max_eq_right (le_of_not_ge hdom),mul_comm W (Q^(2-r))]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hcost])
      (by unfold W w; positivity)).trans (Q_add_P_test h j)

end KAM.III.Profile
