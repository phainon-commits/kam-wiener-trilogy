import KAM.III.ProfileTransitionColumn

/-! The analytic single-column estimate on the output sublattice. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip

theorem resonant_columns_lift (S : Finset ℤ) (h h' : ℝ → ℝ)
    (hh : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') (hper : h 1 = h 0+1)
    {P : ℕ} (hP : 0 < P) {j : ℤ} (hj : j ≠ 0) {δ F R : ℝ}
    (hδ : 0 < δ) (hsep : 2*δ*|(j:ℝ)| < P) (hR : 0 ≤ R)
    (hF : ∀ x, |h' x-1| ≤ F)
    (hweight : ∀ n ∈ S, (|(n:ℝ)*(P:ℝ)|/|(j:ℝ)|)^r ≤ R) :
    (∑ n ∈ S, (|(n:ℝ)*(P:ℝ)|/|(j:ℝ)|)^r *
        ‖unitCoeff (fun x => wave j (h x)) (n*P)‖) ≤ (1+δ)^r+(S.card:ℝ)*R*F/δ := by
  have hFc := fun n => lifted_column_fourier h h' hh hc hper hF (n*(P:ℤ)) j
  apply resonant_sum S (fun n => unitCoeff (fun x => wave j (h x)) (n*P))
    (by exact_mod_cast hP) (by exact_mod_cast hj) hδ hsep ((abs_nonneg _).trans (hF 0)) hR _ _ hweight
  · intro n _
    exact coeff_bound (f:=fun x => wave j (h x)) (fun x => by simp [wave_real]) _
  · intro n _
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using hFc n

theorem near_weight_bound {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (1+δ)^r ≤ 1+63*δ := by
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+δ)
    (by norm_num [r] : r ≤ 6)).trans ?_
  rw [show (6:ℝ) = (6:ℕ) by norm_num,Real.rpow_natCast]
  have h2 : δ^2 ≤ δ := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hδ' hδ
  have hpow (n : ℕ) : δ^(n+1) ≤ δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hδ).trans (by simpa only [pow_two] using h2)
  have h3 : δ^3 ≤ δ := hpow 2
  have h4 : δ^4 ≤ δ := hpow 3
  have h5 : δ^5 ≤ δ := hpow 4
  have h6 : δ^6 ≤ δ := hpow 5
  rw [show (1+δ)^6 = 1+6*δ+15*δ^2+20*δ^3+15*δ^4+6*δ^5+δ^6 by ring]
  linarith only [h2,h3,h4,h5,h6]

end KAM.III.Profile

