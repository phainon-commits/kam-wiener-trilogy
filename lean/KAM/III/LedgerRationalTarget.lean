import KAM.III.RationalChordComparison
import KAM.III.LedgerRationalCenter

noncomputable section
namespace KAM.III

theorem rational_B₀_error {P U ν τ δ k s L ε N μ w : ℝ} {p : ℝ → ℝ} {u : ℝ}
    (hP : 1 ≤ P) (hU : 0 < U) (hδ : 0 < δ) (hN : 1 ≤ N) (hμ : 0 ≤ μ)
    (hν : ν=P^μ) (hτ : τ=ν/U) (hU' : P^(0.5:ℝ) ≤ 2*U)
    (hδ' : ν/(2*U) ≤ δ) (hk : |k| ≤ N*P^(0.495:ℝ))
    (hs : U*|s| ≤ N*P^(-0.437+μ-w))
    (_hL : L ≤ N*P^(0.995:ℝ)) (_hε : ε ≤ N*P^(-0.437-w))
    (hlin : |p (u+s)-p u-k*s| ≤ L*s^2)
    (hq : |δ-τ|/τ ≤ ε) :
    |-(p (u+s)-p u)/δ-(-k*s/τ)| ≤ 6*N^3*P^(-0.379+μ-2*w) := by
  have hp := zero_lt_one.trans_le hP
  have hN₀ := zero_le_one.trans hN
  have hν₀ : 0 < ν := by rw [hν]; positivity
  have hτ₀ : 0 < τ := by rw [hτ]; positivity
  let q := P^(-0.437+μ-w)
  let R := P^(-0.379+μ-2*w)
  have hS : |s| ≤ N*q/U := (le_div_iff₀ hU).2 (by rwa [mul_comm])
  have hS₂ : s^2 ≤ (N*q/U)^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hS 2
    rwa [sq_abs] at H
  have hiU : 1/U ≤ 2*P^(-(0.5:ℝ)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hU (pow_pos_of_large hP _)).2 (by simpa only [one_mul] using hU')
  have hInv : δ⁻¹ ≤ (2*U)/ν := by
    have h := inv_anti₀ (div_pos hν₀ (by positivity : 0 < 2*U)) hδ'
    rwa [inv_div] at h
  have hL₀ : 0 ≤ L*s^2 := (abs_nonneg _).trans hlin
  have hε₀ : 0 ≤ ε := (div_nonneg (abs_nonneg _) hτ₀.le).trans hq
  have H := rational_target_log_error hδ hτ₀ hlin hq
  have h₁ : (L*s^2)/δ ≤ 4*N^3*R := by
    calc
      _ ≤ (N*P^(0.995:ℝ)*(N*q/U)^2)*((2*U)/ν) := by
        rw [div_eq_mul_inv]
        refine mul_le_mul ?_ hInv (inv_nonneg.mpr hδ.le) (by positivity)
        exact (mul_le_mul_of_nonneg_right _hL (sq_nonneg s)).trans
          (mul_le_mul_of_nonneg_left hS₂ (by positivity))
      _ = (2*N^3*(P^(0.995:ℝ)*q^2)/ν)*(1/U) := by field_simp [hU.ne']
      _ ≤ (2*N^3*(P^(0.995:ℝ)*q^2)/ν)*(2*P^(-(0.5:ℝ))) :=
        mul_le_mul_of_nonneg_left hiU (by dsimp [q]; positivity)
      _ = 4*N^3*R := by
        dsimp [q,R]
        rw [hν,← Real.rpow_two (P^(-0.437+μ-w)),← Real.rpow_mul hp.le,← Real.rpow_add hp,
          mul_div_assoc,← Real.rpow_sub hp]
        rw [show 2*N^3*P^(0.995+(-0.437+μ-w)*2-μ)*(2*P^(-(0.5:ℝ))) =
            4*N^3*(P^(0.995+(-0.437+μ-w)*2-μ)*P^(-(0.5:ℝ))) by ring,
          ← Real.rpow_add hp]
        congr 2
        ring
  have h₂ : (|k*s| * ε)/δ ≤ 2*N^3*R := by
    calc
      _ ≤ (N*P^(0.495:ℝ)*(N*q/U)*(N*P^(-0.437-w)))*((2*U)/ν) := by
        rw [abs_mul,div_eq_mul_inv]
        refine mul_le_mul ?_ hInv (inv_nonneg.mpr hδ.le) (by dsimp [q]; positivity)
        exact mul_le_mul (mul_le_mul hk hS (abs_nonneg _) (by positivity)) _hε hε₀
          (by dsimp [q]; positivity)
      _ = 2*N^3*(P^(0.495:ℝ)*q*P^(-0.437-w)/ν) := by field_simp [hU.ne']
      _ ≤ _ := by
        dsimp [q,R]
        rw [hν,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_sub hp]
        exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
  change _ ≤ 6*N^3*R
  refine H.trans ?_
  rw [add_div]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end KAM.III
