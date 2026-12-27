import KAM.III.ProfileHigherRows
import KAM.Supplement.NumScalar

/-! Exact auxiliary numerical comparisons in the paired-jump supplement. -/
noncomputable section
namespace KAM.Supplement

open KAM.III Profile Profile.Certificate Finset

/-- The higher clusters have the sharper elementary bound used in the text. -/
theorem higher_rows_sum_lt_45_div_16 :
    (∑' n : ℕ, ((n:ℝ)+2)^(-r)*(∑' j : ℤ, higherWeight (n+2) j)) < 45/16 := by
  let f (n : ℕ) := (((n:ℝ)+2)^3)⁻¹
  let g (n : ℕ) := (((n:ℝ)+2)^5)⁻¹
  let H (n : ℕ) := ((n:ℝ)+2)^(-r)*(∑' j : ℤ, higherWeight (n+2) j)
  have hf : Summable f ∧ (∑' n, f n) ≤ 1/4 := by
    simpa only [Nat.cast_ofNat,show (2*((2:ℝ)-1)*2)⁻¹=1/4 by norm_num] using
      cubic_inverse_tail 2 (by norm_num)
  have hfTail : (∑' n, f (n+1)) ≤ 1/12 := by
    have h := (cubic_inverse_tail 3 (by norm_num)).2
    change (∑' n : ℕ, (((((n+1:ℕ):ℝ)+2)^3)⁻¹)) ≤ _
    push_cast
    simpa only [add_assoc,show (1:ℝ)+2=3 by norm_num,Nat.cast_ofNat,
      show (2*((3:ℝ)-1)*3)⁻¹=1/12 by norm_num] using h
  have hgs : Summable g := hf.1.of_nonneg_of_le (fun n => by dsimp [g]; positivity) (fun n => by
    unfold g f
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num))
  have hgTail (n : ℕ) : g (n+1) ≤ (1/9)*f (n+1) := by
    let x : ℝ := ((n+1:ℕ):ℝ)+2
    have hx : 3 ≤ x := by unfold x; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    change (x^5)⁻¹ ≤ (1/9)*(x^3)⁻¹
    rw [← one_div,← one_div,div_mul_div_comm,one_mul]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    rw [show x^5=x^3*x^2 by ring,mul_comm 9]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-3)]) (by positivity)
  have hg : (∑' n, g n) ≤ 1/32+(1/9)*(1/12) := by
    rw [← hgs.sum_add_tsum_nat_add 1,sum_range_one]
    have hs := (summable_nat_add_iff 1).2 hf.1
    have hg' := ((summable_nat_add_iff 1).2 hgs).tsum_le_tsum hgTail (hs.mul_left (1/9:ℝ))
    rw [tsum_mul_left] at hg'
    have hf' := mul_le_mul_of_nonneg_left hfTail (by norm_num : 0 ≤ (1:ℝ)/9)
    norm_num [g] at *
    linarith only [hg',hf']
  have hH (n : ℕ) : H n ≤ 9*f n+12*g n := by
    let x : ℝ := (n:ℝ)+2
    have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hx₀ := zero_lt_one.trans_le hx
    have hrow := (higherWeight_sum (n+2) (by omega)).2
    push_cast at hrow
    change x^(-r)*(∑' j : ℤ, higherWeight (n+2) j) ≤ 9*(x^3)⁻¹+12*(x^5)⁻¹
    calc
      _ ≤ x^(-r)*(9*x^2+12) := mul_le_mul_of_nonneg_left hrow (by positivity)
      _ ≤ x^(-5:ℝ)*(9*x^2+12) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [r])) (by positivity)
      _ = _ := by rw [Real.rpow_neg hx₀.le,Real.rpow_ofNat]; field_simp [hx₀.ne']
  have hmajor := (hf.1.mul_left (9:ℝ)).add (hgs.mul_left (12:ℝ))
  have hHs := hmajor.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
    (tsum_nonneg fun _ => inv_nonneg.mpr (sq_nonneg _))) hH
  have hu := hHs.tsum_le_tsum hH hmajor
  rw [Summable.tsum_add (hf.1.mul_left (9:ℝ)) (hgs.mul_left (12:ℝ)),tsum_mul_left,tsum_mul_left] at hu
  change (∑' n, H n) < 45/16
  linarith only [hu,hf.2,hg]

private def exactPilotRows : Finset ℤ := Finset.Icc (-4) 6
private def exactPilotLower (j : ℤ) : ℚ :=
  weightLower j * max 0 (modeBesselLow (9/20) (j-1).natAbs)

private theorem exactPilotLower_sum : (7.2149:ℚ) < ∑ j ∈ exactPilotRows, exactPilotLower j := by
  decide +kernel

/-- The fixed sample used to exhibit a score strictly above 7.2149. -/
theorem cosine_sample_gt_72149 : (7.2149:ℝ) < B 1 (cosinePhase 0.45) := by
  have hz : 0 ≤ (0.45:ℝ) := by norm_num
  have hz' : (0.45:ℝ) ≤ 1 := by norm_num
  let f (j : ℤ) := w j * besselJ (j-1).natAbs 0.45
  have hf : Summable f := by
    simpa only [f,bessel_norm hz hz'] using phaseScore_summable (cosinePhase 0.45) 1
  have hnonneg (j : ℤ) : 0 ≤ f j := mul_nonneg (weight_nonneg j) (besselJ_nonneg hz hz' _)
  have hRat : (7.2149:ℝ) < ∑ j ∈ exactPilotRows, (exactPilotLower j:ℝ) := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr exactPilotLower_sum
    push_cast at h
    exact h
  have hTerm (j : ℤ) : (exactPilotLower j:ℝ) ≤ f j := by
    have he : (((9/20:ℚ):ℝ)) = (0.45:ℝ) := by norm_num
    have h := (modeBesselRounded (by norm_num : 0 ≤ ((9/20:ℚ):ℝ))
      (by norm_num : ((9/20:ℚ):ℝ) ≤ 1.5) (j-1).natAbs).1
    rw [he] at h
    have hpos : 0 ≤ besselJ (j-1).natAbs 0.45 := besselJ_nonneg hz hz' _
    have hc : ((max (0:ℚ) (modeBesselLow (9/20) (j-1).natAbs):ℚ):ℝ) ≤ besselJ (j-1).natAbs 0.45 := by
      rcases le_total (0:ℚ) (modeBesselLow (9/20) (j-1).natAbs) with hm|hm
      · rwa [max_eq_right hm]
      · simpa only [max_eq_left hm,Rat.cast_zero] using hpos
    have hw : 0 ≤ (weightLower j:ℝ) := by exact_mod_cast modeWeightLower_nonneg j
    unfold exactPilotLower f
    rw [Rat.cast_mul]
    calc
      _ ≤ (weightLower j:ℝ)*besselJ (j-1).natAbs 0.45 := mul_le_mul_of_nonneg_left hc hw
      _ ≤ _ := mul_le_mul_of_nonneg_right (weight_lower_sound j) hpos
  rw [cosine_score_bessel hz hz']
  exact hRat.trans_le ((Finset.sum_le_sum (fun j _ => hTerm j)).trans
    (hf.sum_le_tsum exactPilotRows (fun j _ => hnonneg j)))

end KAM.Supplement
