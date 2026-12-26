import KAM.III.ProfileRealizedPhase
import KAM.III.ProfileRealizationScale

/-! Uniform numerical envelope used by the physical phase construction. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II

def phaseInputConstant (A E : ℝ) : ℝ := E+16*Real.pi*A

theorem phase_input_bound {P Q A E z f : ℝ} (hP : 1 ≤ P)
    (hQ : P^(1.72:ℝ)/2 ≤ Q) (_hA : 0 ≤ A) (hE : 0 ≤ E)
    (hz : 0 ≤ z) (hz' : z ≤ A*P^(0.0001:ℝ)) (hf : f ≤ E*P^(-0.1548:ℝ)) :
    f+2*Real.pi*P^r/Q^3*z ≤ phaseInputConstant A E*P^(-0.1499:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hQ₀ : 0 < Q := (by positivity : 0 < P^(1.72:ℝ)/2).trans_le hQ
  have hQp := pow_le_pow_left₀ (by positivity : 0≤P^(1.72:ℝ)/2) hQ 3
  have hd : 2*Real.pi*P^r/Q^3*z ≤ 16*Real.pi*A*P^(-0.1499:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (show 0≤2*Real.pi*P^r by positivity) (by positivity : 0<(P^(1.72:ℝ)/2)^3) hQp) hz).trans ?_
    refine (mul_le_mul_of_nonneg_left hz' (by positivity)).trans_eq ?_
    rw [div_pow,div_div_eq_mul_div,← Real.rpow_natCast (P^(1.72:ℝ)),← Real.rpow_mul hp.le]
    calc
      _ = (16*Real.pi*A)*((P^r/P^((1.72:ℝ)*(3:ℝ)))*P^(0.0001:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub hp,← Real.rpow_add hp]; norm_num [r]
  have hE' := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (-0.1548:ℝ)≤ -0.1499)) hE
  unfold phaseInputConstant
  rw [add_mul]
  exact add_le_add (hf.trans hE') hd

theorem phase_payment_bound {P Q t A E z f : ℝ} (hP : 1 ≤ P)
    (hQ : 0 < Q) (ht : 0 < t) (hE : 0 ≤ E)
    (hf : f ≤ E*P^(-0.1548:ℝ)) (ht' : onset/8*P^(-0.15:ℝ) ≤ t)
    (hG : A ≤ f+2*Real.pi*P^r/Q^3*z) :
    A/t ≤ 2*Real.pi*z/clusterBudget P Q t +(8*E/onset)*P^(-0.0048:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hT : 0 < clusterBudget P Q t := by unfold clusterBudget; positivity
  have hF : f/t ≤ (8*E/onset)*P^(-0.0048:ℝ) := by
    refine ((div_le_div_of_nonneg_right hf ht.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity [onset_pos]) ht')).trans_eq ?_
    calc
      _ = (8*E/onset)*(P^(-0.1548:ℝ)/P^(-0.15:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub hp]; norm_num
  have hEq : (2*Real.pi*P^r/Q^3*z)/t = 2*Real.pi*z/clusterBudget P Q t := by
    unfold clusterBudget
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ring
  calc
    _ ≤ (f+2*Real.pi*P^r/Q^3*z)/t := div_le_div_of_nonneg_right hG ht.le
    _ ≤ _ := by
      rw [add_div,hEq,add_comm]
      exact add_le_add_right hF _

theorem phase_error_bound {P Q S L A B D E K z J : ℝ}
    (hP : 1 ≤ P) (hQ : P^(1.72:ℝ)/2 ≤ Q) (hQ' : Q ≤ 2*P^(1.72:ℝ))
    (_hL : 0 < L) (hL' : L ≤ 2*Q) (hS : 0 < S)
    (hS' : S ≤ D*P^(1.0001:ℝ)) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hz : 0 ≤ z) (hz' : z ≤ A*P^(0.0001:ℝ))
    (hJ : J = testInverseConstant*Q) :
    let C₁ := testInverseConstant^2 * (Real.exp (4*Real.pi)*(2*Real.pi))
    let M := (Real.exp (4*Real.pi)*(2*Real.pi)/Q^3)*z
    let V := E*P^(-8:ℝ)+B*P^(-1.0009:ℝ)/2+120*J^2*M+((1/128:ℝ)/S)*(K*P^(-0.1499:ℝ))
    let C₂ := D*E+D*B/2+240*D*C₁*A+K/128
    let E₁ := 8*Real.pi*E+4*Real.pi*C₁*A*(1960*K+120*C₂)
    2*Real.pi*L*(E*P^(-8:ℝ)+J^2*M*(1960*(K*P^(-0.1499:ℝ))+120*S*V)) ≤
      E₁*P^(-0.0007:ℝ) := by
  dsimp only
  let C₁ := testInverseConstant^2 * (Real.exp (4*Real.pi)*(2*Real.pi))
  let M := (Real.exp (4*Real.pi)*(2*Real.pi)/Q^3)*z
  let V := E*P^(-8:ℝ)+B*P^(-1.0009:ℝ)/2+120*J^2*M+((1/128:ℝ)/S)*(K*P^(-0.1499:ℝ))
  let C₂ := D*E+D*B/2+240*D*C₁*A+K/128
  let E₁ := 8*Real.pi*E+4*Real.pi*C₁*A*(1960*K+120*C₂)
  have hp := zero_lt_one.trans_le hP
  have hQ₀ : 0 < Q := (by positivity : 0<P^(1.72:ℝ)/2).trans_le hQ
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hJp : J^2*M = C₁*z/Q := by
    unfold C₁ M
    rw [hJ]
    field_simp
  have hJM : J^2*M ≤ 2*C₁*A*P^(-1.7199:ℝ) := by
    rw [hJp]
    refine ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz' hC₁) hQ₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<P^(1.72:ℝ)/2) hQ)).trans_eq ?_
    rw [div_div_eq_mul_div]
    calc
      _ = (2*C₁*A)*(P^(0.0001:ℝ)/P^(1.72:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub hp]; norm_num
  have hSV : S*V ≤ C₂*P^(-0.0008:ℝ) := by
    have H₁ := mul_le_mul_of_nonneg_right hS' (show 0≤E*P^(-8:ℝ) by positivity)
    have H₂ := mul_le_mul_of_nonneg_right hS' (show 0≤B*P^(-1.0009:ℝ)/2 by positivity)
    have H₃ := mul_le_mul hS' (mul_le_mul_of_nonneg_left hJM (by norm_num : (0:ℝ)≤120))
      (show 0≤120*(J^2*M) by positivity) (by positivity : 0≤D*P^(1.0001:ℝ))
    have hExp₁ : P^(1.0001:ℝ)*P^(-8:ℝ) ≤ P^(-0.0008:ℝ) := by
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    have hExp₃ : P^(1.0001:ℝ)*P^(-1.7199:ℝ) ≤ P^(-0.0008:ℝ) := by
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    have h₁ : S*(E*P^(-8:ℝ)) ≤ (D*E)*P^(-0.0008:ℝ) := H₁.trans (by
      calc
        _ = (D*E)*(P^(1.0001:ℝ)*P^(-8:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hExp₁ (by positivity))
    have h₂ : S*(B*P^(-1.0009:ℝ)/2) ≤ (D*B/2)*P^(-0.0008:ℝ) := H₂.trans_eq (by
      calc
        _ = (D*B/2)*(P^(1.0001:ℝ)*P^(-1.0009:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hp]; norm_num)
    have h₃ : S*(120*J^2*M) ≤ (240*D*C₁*A)*P^(-0.0008:ℝ) := by
      refine (show S*(120*J^2*M) ≤ D*P^(1.0001:ℝ)*(120*(2*C₁*A*P^(-1.7199:ℝ))) by
        simpa only [mul_assoc] using H₃).trans ?_
      calc
        _ = (240*D*C₁*A)*(P^(1.0001:ℝ)*P^(-1.7199:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hExp₃ (by positivity)
    have h₄ : S*((1/128:ℝ)/S*(K*P^(-0.1499:ℝ))) ≤ (K/128)*P^(-0.0008:ℝ) := by
      rw [show S*((1/128:ℝ)/S*(K*P^(-0.1499:ℝ)))=(K/128)*P^(-0.1499:ℝ) by field_simp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP (by norm_num)) (by positivity)
    unfold V C₂
    linarith only [h₁,h₂,h₃,h₄]
  have hPhase : 1960*(K*P^(-0.1499:ℝ))+120*S*V ≤ (1960*K+120*C₂)*P^(-0.0008:ℝ) := by
    have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP
      (by norm_num : (-0.1499:ℝ)≤ -0.0008)) hK
    linarith only [H,hSV]
  have hLJM : (2*Real.pi*L)*(J^2*M) ≤ (4*Real.pi*C₁*A)*P^(0.0001:ℝ) := by
    rw [hJp]
    have HH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL' (by positivity : 0≤2*Real.pi))
      (show 0≤C₁*z/Q by positivity)
    refine HH.trans ?_
    rw [show 2*Real.pi*(2*Q)*(C₁*z/Q)=4*Real.pi*C₁*z by field_simp; ring]
    exact (mul_le_mul_of_nonneg_left hz' (by positivity)).trans_eq (by ring)
  have hF : 2*Real.pi*L*(E*P^(-8:ℝ)) ≤ (8*Real.pi*E)*P^(-0.0007:ℝ) := by
    have hTwo : L ≤ 4*P^(1.72:ℝ) := by linarith only [hL',hQ']
    refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTwo (by positivity : 0≤2*Real.pi))
      (show 0≤E*P^(-8:ℝ) by positivity)).trans_eq (by ring :
        2*Real.pi*(4*P^(1.72:ℝ))*(E*P^(-8:ℝ))=(8*Real.pi*E)*(P^(1.72:ℝ)*P^(-8:ℝ)))).trans ?_
    have hExp : P^(1.72:ℝ)*P^(-8:ℝ) ≤ P^(-0.0007:ℝ) := by
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    exact mul_le_mul_of_nonneg_left hExp (by positivity)
  have hR := mul_le_mul hLJM hPhase (by positivity) (by positivity)
  rw [show (4*Real.pi*C₁*A*P^(0.0001:ℝ))*((1960*K+120*C₂)*P^(-0.0008:ℝ)) =
    (4*Real.pi*C₁*A*(1960*K+120*C₂))*P^(-0.0007:ℝ) by
      rw [show P^(-0.0007:ℝ)=P^(0.0001:ℝ)*P^(-0.0008:ℝ) by rw [← Real.rpow_add hp]; norm_num]; ring] at hR
  change 2*Real.pi*L*(E*P^(-8:ℝ)+J^2*M*(1960*(K*P^(-0.1499:ℝ))+120*S*V)) ≤ E₁*P^(-0.0007:ℝ)
  unfold E₁
  nlinarith only [hF,hR]

end KAM.III.Profile
