import KAM.III.ProfileCertificateGraph
import KAM.III.ProfileCertificateBounds
import KAM.III.ProfileMultiplier

/-! Outward rounding preserves the lower comparison of signed edges. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def actualEdge (j k : ℤ) : ℝ :=
  if j ≤ 0 ∧ 0 < k then -(p (k-j).natAbs:ℝ)*w j*w k
  else (p (k-j).natAbs:ℝ)*w j*w k

theorem weightLower_nonneg (j : ℤ) : 0 ≤ weightLower j := by
  unfold weightLower roundDown
  have h : (0:ℚ) ≤ ((outerDistance j)^2)⁻¹ * (grid:ℚ) := by positivity
  exact div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr h) (by positivity)

theorem edge_lower_sound (j k : ℤ) : (edge j k:ℝ) ≤ actualEdge j k := by
  have hp : 0 ≤ (p (k-j).natAbs:ℝ) := by exact_mod_cast p_nonneg (k-j).natAbs
  unfold edge actualEdge
  split_ifs with h
  · push_cast
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    have hj := weight_upper_sound j
    have hk := weight_upper_sound k
    have hu := mul_le_mul (mul_le_mul_of_nonneg_left hj hp) hk (weight_nonneg k)
      (mul_nonneg hp ((weight_nonneg j).trans hj))
    have hh := le_roundUp (p (k-j).natAbs * weightUpper j*weightUpper k)
    exact hu.trans (by exact_mod_cast hh)
  · have hj := weight_lower_sound j
    have hk := weight_lower_sound k
    have hk₀ : 0 ≤ (weightLower k:ℝ) := by exact_mod_cast weightLower_nonneg k
    have hCast := roundDown_le (p (k-j).natAbs * weightLower j*weightLower k)
    exact (show (roundDown (p (k-j).natAbs * weightLower j*weightLower k):ℝ) ≤
      (p (k-j).natAbs:ℝ)*(weightLower j:ℝ)*(weightLower k:ℝ) by exact_mod_cast hCast).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hj hp) hk hk₀ (mul_nonneg hp (weight_nonneg j)))

theorem actual_form_nonneg (hp : ∀ x, 0 ≤ quadratic 30 (fun i j => (form i j:ℝ)) x) (x : ℕ → ℂ) :
    0 ≤ ∑ v ∈ pairs, actualEdge v.1 v.2*
      ‖∑ i ∈ Finset.range 30, (incidence v i:ℂ)*x i‖^2 := by
  refine (complex_form_nonneg hp x).trans (Finset.sum_le_sum (fun v _ => ?_))
  exact mul_le_mul_of_nonneg_right (edge_lower_sound v.1 v.2) (sq_nonneg _)

end KAM.III.Profile.Certificate

