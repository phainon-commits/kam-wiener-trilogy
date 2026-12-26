import KAM.III.SignedDriftBound
import KAM.III.LedgerSignedBudget

noncomputable section
namespace KAM.III

theorem ledger_s_bounds {x : Ledger.Point} (hx : Ledger.Domain x) :
    -0.025 ≤ x.sExp ∧ x.sExp ≤ 0.049 := by
  rcases hx with h|h|h|h|h|h|h|h <;>
    unfold Ledger.Point.sExp <;> constructor <;> linarith [h.cut,h.g1,h.w1,h.s1]

theorem drift_reserve_bounds {x : Ledger.Point} (hx : Ledger.Domain x) {ζ : ℝ}
    (hζ : ζ ≤ x.massExp) :
    let e := 3*x.sExp-x.widthExp-ζ
    x.sExp-x.betaExp+0.0001 ≤ e ∧
      x.sExp+(x.mu/100000-0.36)+0.0001 ≤ e ∧
      x.derivativeExp ζ+0.0001 ≤ e ∧
      (x.mu/100000-0.36)-x.betaExp+0.0001 ≤ e := by
  have hb := Ledger.signed_bounds hx
  have ho := Ledger.all_bounds hx
  have hs := (ledger_s_bounds hx).1
  have ht := ho.reserve
  unfold Ledger.Point.reserve at ht
  have hβ : 0.416 < x.betaExp := by unfold Ledger.Point.betaExp; linarith [ho.beta.1]
  have hres : (0.0001:ℝ) < x.betaExp+2*x.sExp-x.widthExp-x.massExp := by
    unfold Ledger.Point.betaExp Ledger.Point.sExp Ledger.Point.widthExp Ledger.Point.massExp
    linarith
  dsimp only
  refine ⟨by linarith,by linarith [hb.collar_margin],?_,by linarith [hb.collar_margin]⟩
  linarith [hb.drift_margin ζ hζ]

theorem proxy_drift_budget {P C B θ δ Ec Eb Ed Db : ℝ} {x : Ledger.Point}
    (hx : Ledger.Domain x) {ζ : ℝ} (hζ : ζ ≤ x.massExp)
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hexp : Real.exp 1 ≤ C)
    (hlarge : 128*C^10 ≤ P^(0.0001:ℝ))
    (hB : P^x.sExp/C ≤ |B|) (hB' : |B| ≤ C*P^x.sExp)
    (hθ : P^(-x.widthExp-ζ)/C ≤ |θ|)
    (_hδ₀ : 0 ≤ δ) (hδ : δ ≤ C*P^(x.mu/100000-0.5))
    (hEc : Ec ≤ C*P^(-x.betaExp)+2*C^2*P^(x.mu/100000-0.36))
    (hEb₀ : 0 ≤ Eb) (hEb : Eb ≤ C*P^(-x.betaExp))
    (hEd : Ed ≤ C*P^(x.derivativeExp ζ))
    (hDb₀ : 0 ≤ Db) (hDb : Db ≤ C*P^(0.14:ℝ)) :
    signedDriftCost δ B C Ec Eb Ed Db ≤
      Real.exp (-1)*((1/2:ℝ)/8)*(|B|^3*|θ|) := by
  let e := 3*x.sExp-x.widthExp-ζ
  let Q := P^(e-0.0001)
  have hp := zero_lt_one.trans_le hP
  have hcp := zero_lt_one.trans_le hC
  have hQ : 0 ≤ Q := (pow_pos_of_large hP _).le
  have hC3 : C^3 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num)
  have hC4 : C^4 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num)
  obtain ⟨he₁,he₂,he₃,he₄⟩ := drift_reserve_bounds hx hζ
  change x.sExp-x.betaExp+0.0001 ≤ e at he₁
  change x.sExp+(x.mu/100000-0.36)+0.0001 ≤ e at he₂
  change x.derivativeExp ζ+0.0001 ≤ e at he₃
  change (x.mu/100000-0.36)-x.betaExp+0.0001 ≤ e at he₄
  have hpow₁ : P^x.sExp*P^(-x.betaExp) ≤ Q := by
    rw [← Real.rpow_add hp]
    exact pow_order hP (by linarith only [he₁])
  have hpow₂ : P^x.sExp*P^(x.mu/100000-0.36) ≤ Q := by
    rw [← Real.rpow_add hp]
    exact pow_order hP (by linarith only [he₂])
  have hpow₃ : P^(x.derivativeExp ζ) ≤ Q := pow_order hP (by linarith only [he₃])
  have hpow₄ : P^(x.mu/100000-0.5)*P^(-x.betaExp)*P^(0.14:ℝ) ≤ Q := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    exact pow_order hP (by linarith only [he₄])
  have hTerm₁ : Real.exp 1*|B| *C*Ec ≤ 3*C^5*Q := by
    calc
      _ ≤ (C*(C*P^x.sExp)*C)*(C*P^(-x.betaExp)+2*C^2*P^(x.mu/100000-0.36)) := by
        by_cases hEc₀ : Ec < 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hEc₀.le).trans (by positivity)
        · have := le_of_not_gt hEc₀; gcongr
      _ = C^4*(P^x.sExp*P^(-x.betaExp))+2*C^5*(P^x.sExp*P^(x.mu/100000-0.36)) := by ring
      _ ≤ C^5*Q+2*C^5*Q :=
        add_le_add (mul_le_mul hC4 hpow₁ (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left hpow₂ (by positivity))
      _ = _ := by ring
  have hTerm₂ : C*(2*|B|)*(Real.exp 1*Eb) ≤ 2*C^5*Q := by
    calc
      _ ≤ C*(2*(C*P^x.sExp))*(C*(C*P^(-x.betaExp))) := by gcongr
      _ = (2*C^4)*(P^x.sExp*P^(-x.betaExp)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hC4 (by norm_num))
        hpow₁ (by positivity) (by positivity)
  have hTerm₃ : C*(Real.exp 1*Ed) ≤ C^5*Q := by
    calc
      _ ≤ C*(C*(C*P^(x.derivativeExp ζ))) := by
        by_cases hEd₀ : Ed < 0
        · exact (mul_nonpos_of_nonneg_of_nonpos hcp.le
            (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hEd₀.le)).trans (by positivity)
        · have := le_of_not_gt hEd₀; gcongr
      _ = C^3*P^(x.derivativeExp ζ) := by ring
      _ ≤ _ := mul_le_mul hC3 hpow₃ (by positivity) (by positivity)
  have hTerm₄ : C*(δ*(Real.exp 1*Eb)*Db) ≤ C^5*Q := by
    calc
      _ ≤ C*((C*P^(x.mu/100000-0.5))*(C*(C*P^(-x.betaExp)))*(C*P^(0.14:ℝ))) := by gcongr
      _ = C^5*(P^(x.mu/100000-0.5)*P^(-x.betaExp)*P^(0.14:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow₄ (by positivity)
  have hCost : signedDriftCost δ B C Ec Eb Ed Db ≤ 7*C^5*Q := by
    unfold signedDriftCost
    nlinarith only [hTerm₁,hTerm₂,hTerm₃,hTerm₄]
  have hBS : (P^x.sExp/C)^3*(P^(-x.widthExp-ζ)/C) ≤ |B|^3*|θ| :=
    mul_le_mul (pow_le_pow_left₀ (div_nonneg (pow_pos_of_large hP _).le hcp.le) hB 3) hθ
      (div_nonneg (pow_pos_of_large hP _).le hcp.le) (by positivity)
  have heq : (P^x.sExp/C)^3*(P^(-x.widthExp-ζ)/C) = P^e/C^4 := by
    rw [div_pow,← mul_div_mul_comm,show (P^x.sExp)^3=P^(x.sExp*3) by
      rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num,← Real.rpow_add hp]
    dsimp [e]
    congr 2; ring
  have hExp : 1/C ≤ Real.exp (-1) := by
    rw [one_div,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hexp
  have hMain : (7*C^5)*Q ≤ (1/C)*((1/2:ℝ)/8)*(P^e/C^4) := by
    have H := mul_le_mul_of_nonneg_right hlarge hQ
    have HE : P^(0.0001:ℝ)*Q=P^e := by
      dsimp [Q]
      rw [← Real.rpow_add hp]
      congr 1
      ring
    rw [HE] at H
    have HB : 112*C^10*Q ≤ P^e := by nlinarith only [H,mul_nonneg (pow_nonneg hcp.le 10) hQ]
    have HF : (1/C)*((1/2:ℝ)/8)*(P^e/C^4) = P^e/(16*C^5) := by
      field_simp [hcp.ne']; ring
    rw [HF]
    apply (le_div_iff₀ (show 0 < 16*C^5 by positivity)).2
    nlinarith only [HB]
  rw [heq] at hBS
  exact hCost.trans (hMain.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hExp (by norm_num)) hBS (by positivity) (by positivity)))

end KAM.III
