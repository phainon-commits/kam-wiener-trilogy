import KAM.III.ProfilePhaseForcePack

/-! Strip cost of the sparse physical phase source. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II
open Wiener (X)

theorem phase_force_strip_cost {ω : ℝ} {P D S : ℕ} {Q L : ℝ}
    (hP : 0 < P) (hS : 0 < S) (hDS : P*D ≤ S) (hQ : 0 < Q) (hL : Q ≤ L)
    (herr : err ω (P:ℤ) ≤ Q⁻¹) (p : Phase)
    (hdeg : ∀ j : ℤ, D < j.natAbs → p.seq j=0) :
    size (2/S) (Jet.delta ω (phaseDisplacement P L p)) ≤
      (Real.exp (4*Real.pi)*(2*Real.pi)/Q^3)*p.cost := by
  let a := Jet.delta ω (phaseDisplacement P L p)
  let M := Real.exp (4*Real.pi)*(2*Real.pi)/Q^3
  have hM : 0 ≤ M := by unfold M; positivity
  have hBound (j : ℤ) : Strip.mass (2/S) a ((P:ℤ)*j) ≤ M*(Wiener.weight s j*‖p.seq j‖) := by
    by_cases hj : j=0
    · simp [hj,Strip.mass,a,Jet.delta_coeff,phaseDisplacement_zero,p.mean_zero]
    by_cases hJ : D < j.natAbs
    · simp [a,Strip.mass,Jet.delta_coeff,show phaseDisplacement P L p ((P:ℤ)*j)=0 by
        rw [mul_comm,phaseDisplacement_row hP,hdeg j hJ,zero_div],hdeg j hJ]
    have hj₁ : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hP₁ : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
    have hPr : 0 < (P:ℝ)^r := by positivity
    have hPr' : (P:ℝ)^r ≤ Wiener.weight r ((P:ℤ)*j) := by
      unfold Wiener.weight
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num [r])
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hj₁).trans (le_max_right _ _)
    have hA : (P:ℝ)^r*‖a ((P:ℤ)*j)‖ ≤
          (2*Real.pi*(P:ℝ)^r/Q^3)*(Wiener.weight s j*‖p.seq j‖) := by
      refine (mul_le_mul_of_nonneg_right hPr' (norm_nonneg _)).trans ?_
      unfold a
      rw [mul_comm (P:ℤ),Jet.delta_coeff,phaseDisplacement_row hP,← mul_div_assoc]
      exact phase_force_weight hP hQ hL herr p j
    have hnorm : ‖a ((P:ℤ)*j)‖ ≤
        (2*Real.pi/Q^3)*(Wiener.weight s j*‖p.seq j‖) := by
      apply le_of_mul_le_mul_left _ hPr
      exact hA.trans_eq (by ring)
    have hI : |((((P:ℤ)*j):ℤ):ℝ)| ≤ (S:ℝ) := by
      have hK : |(j:ℝ)| = (j.natAbs:ℝ) := by
        rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),hK]
      exact_mod_cast (Nat.mul_le_mul_left P (le_of_not_gt hJ)).trans hDS
    have hW : Strip.weight (2/S) ((P:ℤ)*j) ≤ Real.exp (4*Real.pi) := by
      unfold Strip.weight
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul_of_nonneg_left hI (show 0≤2*Real.pi*(2/(S:ℝ)) by positivity)).trans_eq ?_
      field_simp
      norm_num
    exact (mul_le_mul hW hnorm (norm_nonneg _) (by positivity)).trans_eq (by unfold M; ring)
  have H := sum_dilated_majorant hP (Strip.mass_nonneg (2/(S:ℝ)) a)
    (fun k hk => by simp [Strip.mass,a,Jet.delta_coeff,phaseDisplacement,hk])
    (p.weighted.mul_left M)
    (fun k => mul_nonneg hM (mul_nonneg (Wiener.weight_pos s k).le (norm_nonneg _)))
    hBound
  exact H.2.trans_eq tsum_mul_left

end KAM.III.Profile
