import KAM.III.SignedSquare
import KAM.III.SignedPhysicalReturns
import KAM.III.LedgerSignedBudget

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Finset

theorem signed_square_root_budget {A H P C : ℝ} {x : Ledger.Point}
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hsq : A^2 ≤ (C*H*P^(-x.shiftExp))^2) :
    A ≤ C*H*P^(-x.shiftExp) :=
  le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (mul_nonneg hC hH) (pow_pos_of_large hP _).le) hsq

theorem signed_one_from_pair_bounds {a : ℤ → ℂ} {s : Finset ℤ} {ω P X₀ l r C : ℝ}
    {U : ℕ} {pU : ℤ} {x : Ledger.Point}
    (ret : PhysicalReturns ω P U pU x) (hx : Ledger.Domain x)
    (hP : 1 ≤ P) (hU : 0 < U) (hmesh : P^(0.5:ℝ) ≤ 2*(U:ℝ)) (hlr : l ≤ r)
    (hC : 1 ≤ C)
    (ha : ∀ i ∉ s, a i=0) (ha₁ : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hs : ∀ i ∈ s, (i:ℝ)/U+X₀ ∈ Set.Icc l r)
    (hc : ∀ i < ⌊P^x.massExp⌋₊, ∀ j < ⌊P^x.massExp⌋₊, i ≠ j →
      ‖cellCorrelation a s (ret.orbit.gridLabel U pU i-ret.orbit.gridLabel U pU j)‖/U ≤
        C*(r-l+P^(-x.countExp))*P^(0.00002:ℝ)*(cellDistance i j:ℝ)⁻¹) :
    ‖∑ i ∈ s, a i‖/U ≤ (1000*C)*(r-l+P^(-x.countExp))*P^(-x.shiftExp) := by
  let H := r-l+P^(-x.countExp)
  let N := ⌊P^x.massExp⌋₊
  let J := ret.orbit.gridLabel U pU
  let δ : ℝ := 0.00004
  have hδ : 0 < δ := by norm_num
  have hp := zero_lt_one.trans_le hP
  have hb := Ledger.signed_bounds hx
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hu : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hC' := zero_lt_one.trans_le hC
  have hF := signed_floor_budget (Real.one_le_rpow hP hb.mass_pos.le)
  have hN : 0 < N := hF.1
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hmesh' : 1/(U:ℝ) ≤ 2*P^(-x.countExp) := by
    have hh : P^x.countExp ≤ 2*(U:ℝ) := (pow_order hP (by
      linarith [hb.count_taylor,hb.taylor_hi])).trans hmesh
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hu (Real.rpow_pos_of_pos hp _)).mpr (by linarith)
  have hwidth : 6*P^(-x.widthExp) ≤ 6*P^(-x.countExp) :=
    mul_le_mul_of_nonneg_left (pow_order hP (neg_le_neg hb.count_width)) (by norm_num)
  have hS := signed_second_average (U := (U:ℝ)) (width := 6*P^(-x.widthExp))
    (C := C*H*P^(0.00002:ℝ)) hu hN hlr
    (mul_nonneg (by norm_num) (pow_pos_of_large hP _).le)
    (by positivity) J ha ha₁ hs (fun i hi => by
      simpa only [abs_div,abs_of_pos hu] using ret.centered i hi) hc
  have hParent : r-l+2*(6*P^(-x.widthExp))+1/(U:ℝ) ≤ 15*H := by
    dsimp [H]
    linarith [hwidth,hmesh',pow_pos_of_large hP (-x.countExp),sub_nonneg.mpr hlr]
  have hBase : r-l+1/(U:ℝ) ≤ 2*H := by dsimp [H]; linarith [hmesh']
  have hlogN : Real.log N ≤ x.massExp*Real.log P := by
    have H := Real.log_le_log hn hF.2.2
    rw [Real.log_rpow hp] at H
    exact H
  have hharm : cellHarmonic N ≤ 1000*P^δ := by
    have hlog := signed_log_budget hP hδ
    have hm := mul_le_mul_of_nonneg_right hb.mass_hi (Real.log_nonneg hP)
    have hpow := pow_pos_of_large hP δ
    have hh := cellHarmonic_le N
    have he := (le_div_iff₀ hδ).mp hlog
    dsimp [δ] at he hpow ⊢
    linarith only [he,hm,hlogN,hh,hpow]
  have hInner : r-l+1/(U:ℝ)+2*(C*H*P^(0.00002:ℝ))*cellHarmonic N ≤
      2002*C*H*P^(0.00006:ℝ) := by
    have hpow : P^(0.00002:ℝ)*P^δ = P^(0.00006:ℝ) := by
      rw [← Real.rpow_add hp]
      norm_num [δ]
    have hG : 2*H ≤ 2*C*H*P^(0.00006:ℝ) := by
      have H' : 2*H ≤ (2*C)*H :=
        mul_le_mul_of_nonneg_right (by linarith) hH
      exact H'.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hP (by norm_num)))
    have hI : 2*(C*H*P^(0.00002:ℝ))*cellHarmonic N ≤
        2000*C*H*P^(0.00006:ℝ) := by
      refine (mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ 2*(C*H*P^(0.00002:ℝ)))).trans_eq ?_
      rw [show 2*(C*H*P^(0.00002:ℝ))*(1000*P^δ) =
          (2000*C*H)*(P^(0.00002:ℝ)*P^δ) by ring,hpow]
    linarith only [hBase,hG,hI]
  have hmain : (‖∑ i ∈ s, a i‖/(U:ℝ))^2 ≤
      (15*H)*(2002*C*H*P^(0.00006:ℝ))/(P^x.massExp/2) := by
    refine hS.trans ?_
    have hPos : 0 ≤ r-l+1/(U:ℝ)+2*(C*H*P^(0.00002:ℝ))*cellHarmonic N :=
      add_nonneg (add_nonneg (sub_nonneg.mpr hlr) (one_div_nonneg.mpr hu.le))
        (mul_nonneg (by positivity) (cellHarmonic_nonneg _))
    have hNum := mul_le_mul hParent hInner hPos (by positivity : 0 ≤ 15*H)
    refine (div_le_div_of_nonneg_right hNum hn.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity)
      (div_pos (pow_pos_of_large hP _) (by norm_num)) hF.2.1
  apply signed_square_root_budget hP (by positivity) hH
  refine hmain.trans ?_
  have he : (0.00006:ℝ)-x.massExp ≤ -2*x.shiftExp := by linarith [x.mass_balance]
  have hPow := mul_le_mul_of_nonneg_left (pow_order hP he) (show 0 ≤ 60060*C*H^2 by positivity)
  have heq : (15*H)*(2002*C*H*P^(0.00006:ℝ))/(P^x.massExp/2) =
      (60060*C*H^2)*P^(0.00006-x.massExp) := by
    rw [Real.rpow_sub hp]
    ring
  rw [heq]
  refine hPow.trans ?_
  rw [show (-2:ℝ)*x.shiftExp=(-x.shiftExp)*2 by ring,Real.rpow_mul hp.le,Real.rpow_two,mul_pow,mul_pow]
  have hC₂ : 60060*C ≤ (1000*C)^2 := by nlinarith [sq_nonneg (C-1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg H)) (sq_nonneg _)

end KAM.III
