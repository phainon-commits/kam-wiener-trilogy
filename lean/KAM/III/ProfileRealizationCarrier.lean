import KAM.III.ProfileLinearLower
import KAM.II.ColumnRows

/-! Carrier normalization and retention of the signed golden rows. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Finset

theorem retained_rows_central {P Q H L : ℕ} (hL : 0 < L)
    (hBand : (H:ℝ)*(P:ℝ)+|(L:ℝ)-Q| ≤ (L:ℝ)/2) :
    ∀ n ∈ Icc (-(H:ℤ)) (H:ℤ), (Q:ℤ)+n*(P:ℤ) ∈ centralRows L := by
  intro n hn
  have hn' : |(n:ℝ)| ≤ (H:ℝ) := abs_le.mpr
    ⟨by exact_mod_cast (mem_Icc.mp hn).1,by exact_mod_cast (mem_Icc.mp hn).2⟩
  rw [KAM.II.central_mem hL]
  push_cast
  rw [show (Q:ℝ)+(n:ℝ)*P-L=(n:ℝ)*P+((Q:ℝ)-L) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (P:ℝ) from Nat.cast_nonneg P),
      abs_sub_comm (Q:ℝ)]
    exact (add_le_add (mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg _)) le_rfl).trans hBand)

theorem carrier_relative_power {Q L x δ : ℝ} (hQ : 0 < Q) (hQ' : Q ≤ L)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hL : L ≤ Q*(1+x))
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    Q^(2-r)*(1-(63*x+δ)) ≤ Q^2*L^(-r)*(1-δ) := by
  have h11 : 1 ≤ 1+x := by linarith
  have hX (n : ℕ) (hn : n ≠ 0) : x^n ≤ x := by
    simpa only [pow_one] using (pow_le_pow_of_le_one hx hx₁ (show 1 ≤ n by omega))
  have hPow : (1+x)^6 ≤ 1+63*x := by
    nlinarith only [hX 2 (by decide),hX 3 (by decide),hX 4 (by decide),hX 5 (by decide),hX 6 (by decide)]
  have hBase : 1-63*x ≤ (1+x)^(-r) := by
    rw [Real.rpow_neg (by positivity)]
    have hI : (1+63*x)⁻¹ ≤ ((1+x)^r)⁻¹ := inv_anti₀ (by positivity)
      (((Real.rpow_le_rpow_of_exponent_le h11 (by norm_num [r] : r≤6)).trans_eq
        (by rw [Real.rpow_ofNat])).trans hPow)
    refine (le_trans ?_ hI)
    rw [inv_eq_one_div,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg x]
  have hL₀ := hQ.trans_le hQ'
  have hProduct : Q^(2-r)*(1-63*x) ≤ Q^2*L^(-r) := by
    calc
      _ ≤ Q^(2-r)*(1+x)^(-r) := mul_le_mul_of_nonneg_left hBase (by positivity)
      _ = Q^2*(Q*(1+x))^(-r) := by
        rw [Real.mul_rpow hQ.le (by positivity),← Real.rpow_two Q,← mul_assoc,← Real.rpow_add hQ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL₀ hL (by norm_num [r])) (by positivity)
  have hE : 1-(63*x+δ) ≤ (1-63*x)*(1-δ) := by
    nlinarith only [mul_nonneg hx hδ]
  exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hProduct (sub_nonneg.mpr hδ₁))

theorem realization_theta_error {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ) :
    let δ := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
    0 ≤ δ ∧ δ ≤ 512*(h.P j:ℝ)^(-0.01:ℝ) := by
  obtain ⟨_,_,hθ⟩ := sparse_cluster_small_errors h j
  have hg : 0.3<(1-golden) := by linarith [golden_bounds.2]
  have hpos : 0 < (1-golden) := by linarith only [hg]
  refine ⟨by positivity,?_⟩
  have H := div_le_div_of_nonneg_right hθ hpos.le
  refine (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤8)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hpos]
  have hr : 0 ≤ (h.P j:ℝ)^(-0.01:ℝ) := by positivity
  nlinarith only [hr,mul_nonneg hr (show 0≤1-golden-0.3 by linarith only [hg])]

end KAM.III.Profile
