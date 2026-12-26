import KAM.III.LedgerSignedBudget
import KAM.III.SignedOrdered

noncomputable section
namespace KAM.III

def signedLogConstant : ℝ := 2+0.01966/(0.00005*Real.log 2)

theorem signed_log_scale {P : ℝ} {x : Ledger.Point} (hP : 1 ≤ P) (hx : Ledger.Domain x) :
    2+x.massExp*Real.log P/Real.log 2 ≤ signedLogConstant*P^(0.00005:ℝ) := by
  have ho := Ledger.signed_bounds hx
  have hm := ho.mass_hi
  have hL := Real.log_nonneg hP
  have hlog := signed_log_budget hP (show (0:ℝ)<0.00005 by norm_num)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have Hp := Real.one_le_rpow hP (by norm_num : (0:ℝ)≤0.00005)
  unfold signedLogConstant
  exact (add_le_add (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2) Hp)
    (div_le_div_of_nonneg_right (mul_le_mul hm hlog hL (by norm_num)) h₂.le)).trans_eq (by ring)

theorem signed_total_budget {P U V W E C H k Av Wv ℓ : ℝ} {x : Ledger.Point}
    (hP : 1 ≤ P) (hx : Ledger.Domain x) (hC : 1 ≤ C)
    (hU : 0 < U) (hV : P^(x.taylorExp+0.110)/C ≤ V) (hW₀ : 0 ≤ W)
    (hWV : W ≤ C*V) (hW : W/U ≤ C*P^(-4*x.shiftExp-0.00035))
    (hmesh : P^(0.5:ℝ) ≤ 2*U) (_hE₀ : 0 ≤ E)
    (hE : E ≤ C*P^(-x.massExp-0.00025))
    (hℓ : 0 ≤ ℓ) (hH : ℓ ≤ H)
    (hk₀ : 0 ≤ k) (hk : k ≤ C*H*P^x.taylorExp*P^(0.00001:ℝ))
    (hvar : Av+2*Wv ≤ C*H*P^x.chiExp*P^(0.00001:ℝ)) :
    let ε := P^(-x.massExp)
    let K := W*ℓ+2*k
    (2*k+Av+4*K+2*Wv)/(4*ε*U)+
      E*K*((2+x.massExp*Real.log P/Real.log 2)/V+3/(4*ε*U))+
      K*(2*ε/V+1/U) ≤
    (35+3*signedLogConstant)*C^3*H*P^(-x.massExp)*P^(0.00001:ℝ) := by
  let ε := P^(-x.massExp)
  let L := 2+x.massExp*Real.log P/Real.log 2
  let Q := P^(0.00001:ℝ)
  let K := W*ℓ+2*k
  have hp := zero_lt_one.trans_le hP
  have epos : 0 < ε := pow_pos_of_large hP _
  have hcp := zero_lt_one.trans_le hC
  have hℓ' := hℓ.trans hH
  have hQV : 1 ≤ Q := Real.one_le_rpow hP (by norm_num)
  have hVp := (div_pos (pow_pos_of_large hP _) hcp).trans_le hV
  have hL : 0 ≤ L := by
    have := (Ledger.signed_bounds hx).mass_pos
    have := Real.log_nonneg hP
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp [L]
    positivity
  obtain ⟨hptV,hWU,hχU,hptU⟩ := ledger_second_speed_budget hx hP hU hC hV hW hmesh
  change W/U/ε ≤ C*ε at hWU
  change P^x.chiExp/(ε*U) ≤ 2*ε at hχU
  change P^x.taylorExp/(ε*U) ≤ 2*ε at hptU
  have hC2 : C ≤ C^2 := by nlinarith [sq_nonneg (C-1)]
  have hC3 : C^2 ≤ C^3 := pow_le_pow_right₀ hC (by norm_num)
  have hC3' := hC2.trans hC3
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP
    (neg_nonpos.mpr (Ledger.signed_bounds hx).mass_pos.le)
  have hK₁ : K/V ≤ 3*C^2*H*Q := by
    have H₁ : W*ℓ/V ≤ C*H := by
      apply (div_le_iff₀ hVp).2
      exact (mul_le_mul hWV hH hℓ (mul_nonneg hcp.le hVp.le)).trans_eq (by ring)
    have H₂ : k/V ≤ C^2*H*Q := by
      change k ≤ C*H*P^x.taylorExp*Q at hk
      refine (div_le_div_of_nonneg_right hk hVp.le).trans ?_
      rw [show (C*H*P^x.taylorExp*Q)/V=(C*H*Q)*(P^x.taylorExp/V) by ring]
      exact (mul_le_mul_of_nonneg_left hptV (by positivity)).trans_eq (by ring)
    have H₃ : C*H ≤ C^2*H*Q :=
      (mul_le_mul_of_nonneg_right hC2 hℓ').trans (le_mul_of_one_le_right (by positivity) hQV)
    dsimp [K]
    rw [add_div,mul_div_assoc (2:ℝ)]
    nlinarith only [H₁,H₂,H₃]
  have hk₁ : k/(ε*U) ≤ 2*C*H*ε*Q := by
    refine (div_le_div_of_nonneg_right hk (mul_nonneg epos.le hU.le)).trans ?_
    rw [show (C*H*P^x.taylorExp*Q)/(ε*U)=(C*H*Q)*(P^x.taylorExp/(ε*U)) by ring]
    exact (mul_le_mul_of_nonneg_left hptU (by positivity)).trans_eq (by ring)
  have hk₂ : K/(ε*U) ≤ 5*C*H*ε*Q := by
    have hWU' : W/(ε*U) ≤ C*ε := by rw [div_div,mul_comm U ε] at hWU; exact hWU
    have H₁ : W*ℓ/(ε*U) ≤ C*H*ε := by
      rw [mul_div_right_comm]
      exact (mul_le_mul hWU' hH hℓ (by positivity)).trans_eq (by ring)
    have H₂ : C*H*ε ≤ C*H*ε*Q := le_mul_of_one_le_right (by positivity) hQV
    dsimp [K]
    rw [add_div,mul_div_assoc (2:ℝ)]
    nlinarith only [H₁,H₂,hk₁]
  have Hvar : (Av+2*Wv)/(ε*U) ≤ 2*C*H*ε*Q := by
    refine (div_le_div_of_nonneg_right hvar (mul_nonneg epos.le hU.le)).trans ?_
    rw [show (C*H*P^x.chiExp*Q)/(ε*U)=(C*H*Q)*(P^x.chiExp/(ε*U)) by ring]
    exact (mul_le_mul_of_nonneg_left hχU (by positivity)).trans_eq (by ring)
  have hend : (2*k+Av+4*K+2*Wv)/(4*ε*U) ≤ 7*C*H*ε*Q := by
    have heq : (2*k+Av+4*K+2*Wv)/(4*ε*U) =
        1/4*(2*(k/(ε*U))+(Av+2*Wv)/(ε*U)+4*(K/(ε*U))) := by ring
    rw [heq]
    nlinarith only [Hvar,hk₁,hk₂,show 0 ≤ C*H*ε*Q by positivity]
  have hBad : K*(2*ε/V+1/U) ≤ (6*C^2+5*C)*H*ε*Q := by
    have heq : K*(2*ε/V+1/U)=2*ε*(K/V)+ε*(K/(ε*U)) := by
      field_simp [epos.ne',hU.ne',hVp.ne']
    rw [heq]
    have H₂ := mul_le_mul_of_nonneg_left hk₂ epos.le
    have H₃ := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ 5*C*H*ε*Q by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hK₁ (show 0 ≤ 2*ε by positivity),H₂,H₃]
  have hStep : E*L ≤ C*signedLogConstant*ε := by
    have hcL : 0 ≤ signedLogConstant := by
      unfold signedLogConstant
      have := Real.log_pos (by norm_num : (1:ℝ)<2)
      positivity
    have hp' := pow_pos_of_large hP (-(0.00025:ℝ))
    have hp0 : P^(-(0.00025:ℝ)+(0.00005:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
    have HE : E ≤ C*ε*P^(-(0.00025:ℝ)) := by
      dsimp [ε]
      rw [mul_assoc,← Real.rpow_add hp,← sub_eq_add_neg]
      exact hE
    calc
      _ ≤ (C*ε*P^(-(0.00025:ℝ)))*(signedLogConstant*P^(0.00005:ℝ)) :=
        mul_le_mul HE (signed_log_scale hP hx) hL (by positivity)
      _ = C*signedLogConstant*ε*P^(-(0.00025:ℝ)+(0.00005:ℝ)) := by
        rw [Real.rpow_add hp]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hp0
  have hE' : E ≤ C*ε := by
    have H := pow_order hP (show -x.massExp-0.00025 ≤ -x.massExp by linarith)
    exact hE.trans (mul_le_mul_of_nonneg_left H hcp.le)
  have hStepErr : E*K*(L/V+3/(4*ε*U)) ≤ (3*signedLogConstant+4)*C^3*H*ε*Q := by
    rw [show E*K*(L/V+3/(4*ε*U))=(E*L)*(K/V)+(3/4)*E*(K/(ε*U)) by ring]
    have hcL : 0 ≤ signedLogConstant := by
      unfold signedLogConstant
      have := Real.log_pos (by norm_num : (1:ℝ)<2)
      positivity
    have HK₁ : 0 ≤ K/V := by dsimp [K]; positivity
    have H₁ := mul_le_mul hStep hK₁ HK₁ (by positivity)
    have H₂ := mul_le_mul (mul_le_mul_of_nonneg_left hE' (by norm_num : (0:ℝ)≤3/4)) hk₂
      (show 0 ≤ K/(ε*U) by dsimp [K]; positivity) (by positivity)
    have H₃ := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ 15/4*C^2*H*ε*Q by positivity)
    have H₄ := mul_le_mul_of_nonneg_right hC3 (show 0 ≤ 15/4*H*ε*Q by positivity)
    nlinarith only [H₁,H₂,H₃,H₄,mul_nonneg (pow_nonneg hcp.le 3) (show 0 ≤ H*ε*Q by positivity)]
  change (2*k+Av+4*K+2*Wv)/(4*ε*U)+E*K*(L/V+3/(4*ε*U))+K*(2*ε/V+1/U) ≤
    (35+3*signedLogConstant)*C^3*H*ε*Q
  have H₁ := mul_le_mul_of_nonneg_right hC3' (show 0 ≤ 12*H*ε*Q by positivity)
  have H₂ := mul_le_mul_of_nonneg_right hC3 (show 0 ≤ 6*H*ε*Q by positivity)
  nlinarith only [hend,hBad,hStepErr,H₁,H₂,mul_nonneg (pow_nonneg hcp.le 3) (show 0 ≤ H*ε*Q by positivity)]

end KAM.III
