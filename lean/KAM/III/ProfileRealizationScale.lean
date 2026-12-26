import KAM.III.ProfileSmoothShift
import KAM.III.ProfileOnsetQuadratic
import KAM.III.ProfileClusterMain

/-! Uniform powers in the preliminary profile realization. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II Filter

theorem carrier_scale {P Q D : ℕ} {b : ℤ} {A : ℝ} (hA : 0 ≤ A)
    (hP : 1 ≤ (P:ℝ)) (hQ : (P:ℝ)^(1.72:ℝ)/2 ≤ (Q:ℝ))
    (hD : (P:ℝ)^(0.281:ℝ)/4 ≤ (D:ℝ)) (hD' : (D:ℝ) ≤ (P:ℝ)^(0.281:ℝ))
    (hb : |(b:ℝ)| ≤ A*(P:ℝ)^(0.0001:ℝ)) :
    let L := shiftedCarrier P Q D b
    let a := -(testShift P D b:ℝ)/(L:ℝ)
    (Q:ℝ) ≤ (L:ℝ) ∧
      (L:ℝ) ≤ (Q:ℝ)*(1+2*(1+A)*(P:ℝ)^(-0.7199:ℝ)) ∧
      |a| ≤ (8*A+2)*(P:ℝ)^(-1.0009:ℝ) := by
  let L := shiftedCarrier P Q D b
  let n := testShift P D b
  let x : ℝ := P
  have hx : 0 < x := zero_lt_one.trans_le hP
  have hD₀ : 0 < (D:ℝ) := (by positivity : 0 < x^(0.281:ℝ)/4).trans_le hD
  have hQ₀ : 0 < (Q:ℝ) := (by positivity : 0 < x^(1.72:ℝ)/2).trans_le hQ
  have hPlus : x^(1.0001:ℝ) ≤ (Q:ℝ)*(2*x^(-0.7199:ℝ)) := by
    have H := mul_le_mul_of_nonneg_right hQ (show 0≤2*x^(-0.7199:ℝ) by positivity)
    rw [show x^(1.72:ℝ)/2*(2*x^(-0.7199:ℝ))=x^(1.0001:ℝ) by
      calc
        _ = x^(1.72:ℝ)*x^(-0.7199:ℝ) := by ring
        _ = _ := by rw [← Real.rpow_add hx]; norm_num] at H
    exact H
  by_cases hb₀ : 0 ≤ b
  · have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb₀
    have hL : (L:ℝ)=(Q:ℝ)+(b:ℝ)*x := by simp [L,shiftedCarrier_positiveBranch hb₀,x]
    have H := mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ A*x^(0.0001:ℝ) by rwa [abs_of_nonneg hb'] at hb) hx.le
    rw [show A*x^(0.0001:ℝ)*x=A*x^(1.0001:ℝ) by
      calc
        _ = A*(x^(0.0001:ℝ)*x^(1:ℝ)) := by rw [Real.rpow_one,mul_assoc]
        _ = _ := by rw [← Real.rpow_add hx]; norm_num] at H
    refine ⟨by rw [hL]; exact le_add_of_nonneg_right (by positivity),?_,?_⟩
    · have hExtra : 0 ≤ 2*(Q:ℝ)*x^(-0.7199:ℝ) := by positivity
      nlinarith only [hL,H,mul_le_mul_of_nonneg_left hPlus hA,hExtra]
    · simp [testShift,hb₀]
      positivity
  · have hb₀' := lt_of_not_ge hb₀
    have hbNeg : (b:ℝ) ≤ 0 := by exact_mod_cast hb₀'.le
    have hbCost : 0 ≤ -(b:ℝ)*x := mul_nonneg (neg_nonneg.mpr hbNeg) hx.le
    obtain ⟨hL,hL'⟩ := shiftedCarrier_negativeBranch (Nat.cast_pos.mp hD₀) hb₀' (P:=P) (Q:=Q)
    have hL₁ : (Q:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
    have hL₂ : (L:ℝ)<(Q:ℝ)+(D:ℝ) := by exact_mod_cast hL'
    have hL₀ := hQ₀.trans_le hL₁
    have hDpow : (D:ℝ) ≤ x^(1.0001:ℝ) :=
      hD'.trans (Real.rpow_le_rpow_of_exponent_le hP (by norm_num))
    have hn₀ : 0 ≤ (n:ℝ) := by
      unfold n testShift
      rw [if_neg hb₀]
      exact (div_nonneg hbCost hD₀.le).trans (Int.le_ceil _)
    have hN : (n:ℝ) ≤ (4*A+1)*x^(0.7191:ℝ) := by
      rw [abs_of_nonpos hbNeg] at hb
      have hdB : (-(b:ℝ)*x)/(D:ℝ) ≤ 4*A*x^(0.7191:ℝ) := by
        have H := div_le_div_of_nonneg_left hbCost (by positivity) hD
        have H' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hx.le)
          (show 0≤x^(0.281:ℝ)/4 by positivity)
        refine (H.trans H').trans_eq ?_
        calc
          _ = (4*A)*((x^(0.0001:ℝ)*x^(1:ℝ))/x^(0.281:ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hx,← Real.rpow_sub hx]; norm_num
      have hN' := Int.ceil_lt_add_one (-(b:ℝ)*x/(D:ℝ))
      have hOne := Real.one_le_rpow hP (by norm_num : 0≤(0.7191:ℝ))
      unfold n testShift
      rw [if_neg hb₀]
      linarith only [hN',hdB,hOne]
    refine ⟨hL₁,?_,?_⟩
    · nlinarith only [hL₂,hDpow,hPlus,mul_nonneg hA (show 0 ≤ 2*(Q:ℝ)*x^(-0.7199:ℝ) by positivity)]
    · change |-(n:ℝ)/(L:ℝ)| ≤ _
      rw [abs_div,abs_of_pos hL₀,abs_neg,abs_of_nonneg hn₀]
      refine (div_le_div₀ (hn₀.trans hN) hN (by positivity : 0<x^(1.72:ℝ)/2) (hQ.trans hL₁)).trans_eq ?_
      calc
        _ = (8*A+2)*(x^(0.7191:ℝ)/x^(1.72:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_sub hx]; norm_num

theorem realization_budget_floor {P Q t : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hQ' : Q ≤ 2*P^(1.72:ℝ)) (ht : 0 < t) (hC : C (clusterBudget P Q t) ≠ W) :
    (onset/8)*P^(-0.15:ℝ) ≤ t := by
  have hT : 0 < clusterBudget P Q t := by unfold clusterBudget; positivity
  have hn : onset < clusterBudget P Q t := lt_of_not_ge (fun H => hC (below_onset hT H))
  have hQcube := pow_le_pow_left₀ hQ.le hQ' 3
  have he : (2*P^(1.72:ℝ))^3 = 8*P^(5.16:ℝ) := by
    rw [mul_pow,← Real.rpow_natCast (P^(1.72:ℝ)),← Real.rpow_mul hP.le]
    norm_num
  rw [he] at hQcube
  have H := hn.le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQcube ht.le)
    (Real.rpow_nonneg hP.le r))
  unfold clusterBudget at H
  have h : onset ≤ 8*t*P^(0.15:ℝ) := H.trans_eq (by
    calc
      _ = (8*t)*(P^(5.16:ℝ)/P^r) := by ring
      _ = _ := by rw [← Real.rpow_sub hP]; norm_num [r])
  calc
    _ = onset/(8*P^(0.15:ℝ)) := by rw [Real.rpow_neg hP.le]; field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [h])

end KAM.III.Profile
