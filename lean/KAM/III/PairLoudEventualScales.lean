import KAM.III.PairLoudBasicScales

noncomputable section
namespace KAM.III.History
open Loud LoudPhase Filter

private theorem later_power {e : ℝ} (he : 0 < e) (C : ℝ) :
    ∀ᶠ j in atTop, C ≤ ((blocks j).U.curr:ℝ)^e :=
  tendsto_atTop.mp ((tendsto_rpow_atTop he).comp blocks_U_tendsto) C

theorem Block.carrierP_ratio (b : Block) :
    (b.P.curr:ℝ) ≤ 4*(b.U.curr:ℝ)^(2-lengthPower)*b.k := by
  let u := (b.U.curr:ℝ)
  have hu : 0 < u := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hh := mul_le_mul_of_nonneg_left b.carrier_power_bounds.1
    (show 0 ≤ 4*u^(2-lengthPower) by positivity)
  refine b.P_le_twice_square.trans ?_
  convert hh using 1
  rw [show 4*u^(2-lengthPower)*(u^lengthPower/2)=
      2*(u^(2-lengthPower)*u^lengthPower) by ring,
    ← Real.rpow_add hu,sub_add_cancel,Real.rpow_two]

theorem Block.center_B_upper (b : Block) (h : b.loud=true) :
    (b.B.curr:ℝ) ≤ (2:ℝ)^p*(b.U.curr:ℝ)^p := by
  have hB : 0 < (b.B.curr:ℝ) := Nat.cast_pos.mpr (b.B_valid.1.trans_le b.B_valid.2)
  have H := (Real.rpow_le_rpow (sq_nonneg (b.B.curr:ℝ)) (b.D_square.1.trans
    (b.loud_D_scale h).2) (by norm_num : (0:ℝ)≤1/2))
  rw [← Real.rpow_two,← Real.rpow_mul hB.le,show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_mul (Nat.cast_nonneg _),show dExponent*(1/2)=p by unfold p; ring] at H
  exact H

theorem center_small_eventually (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ j in atTop, ∀ h : (blocks j).loud=true,
      let b := blocks j
      let d := b.loudCenters h A
      (b.P.curr:ℝ) ≤ (b.k:ℝ)/10 ∧ d.ratio ≤ 1/2 ∧ 0 ≤ d.c*d.B ∧ d.c*d.B ≤ 1/2 := by
  have h₁ : 0 < lengthPower-2 := by norm_num [lengthPower,l₀,alpha]
  have h₂ : 0 < 1-χ := by norm_num [χ,a,l₀,alpha,mu]
  have h₃ : 0 < 1-mu-p := by norm_num [p,dExponent,mu]
  let C : ℝ := 4*(2:ℝ)^mu*(2:ℝ)^p
  filter_upwards [later_power h₁ 40,later_power h₂ (6*A),later_power h₃ (2*C)] with j hP hM hB h
  let b := blocks j
  let d := b.loudCenters h A
  let U := (b.U.curr:ℝ)
  have hU : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hP' : 4*U^(2-lengthPower) ≤ 1/10 := by
    rw [show 2-lengthPower=-(lengthPower-2) by ring,Real.rpow_neg hU.le,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hU _)).mpr (by linarith only [hP])
  have hM' : 3*A*U^(χ-1) ≤ 1/2 := by
    rw [show χ-1=-(1-χ) by ring,Real.rpow_neg hU.le,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hU _)).mpr (by linarith only [hM])
  obtain ⟨_,hR,hc,hc'⟩ := b.center_basic_bounds h A hA
  have hB' : 0 ≤ (d.B:ℝ) := Nat.cast_nonneg b.B.curr
  have hB'' : d.c*d.B ≤ C*U^(mu-1+p) := by
    calc
      _ ≤ (4*(2:ℝ)^mu*U^(mu-1))*((2:ℝ)^p*U^p) :=
        mul_le_mul hc' (b.center_B_upper h) hB' (by positivity)
      _ = _ := by
        rw [show 4*(2:ℝ)^mu*U^(mu-1)*((2:ℝ)^p*U^p)=C*(U^(mu-1)*U^p) by dsimp [C]; ring,
          ← Real.rpow_add hU]
  refine ⟨b.carrierP_ratio.trans ((mul_le_mul_of_nonneg_right hP' (Nat.cast_nonneg _)).trans_eq (by ring)),
    hR.trans hM',mul_nonneg hc.le hB',hB''.trans ?_⟩
  rw [show mu-1+p=-(1-mu-p) by ring,Real.rpow_neg hU.le,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hU _)).2 (by linarith only [hB])

end KAM.III.History
