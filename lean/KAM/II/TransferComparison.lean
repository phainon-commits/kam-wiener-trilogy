import KAM.II.TransferTheorem
import KAM.II.TransferLargest
import KAM.II.TransferProjection
import KAM.II.EnvelopeMixed
import KAM.II.EnvelopeOutside
import KAM.II.UniformTheorem

/-! Separation of scalar estimates from the two supremum arguments. -/
noncomputable section
namespace KAM.II.Transfer
open Window
variable {τ γ r s G S F M Y Z R X W E k : ℝ}

def mixing (τ γ r s : ℝ) := mixedCost τ γ r s (largestFactor τ γ r s)
theorem mixing_pos (τ γ r s : ℝ) : 0 < mixing τ γ r s :=
  mixedCost_pos _ _ _ _ (largestFactor_pos _ _ _ _).le

def comparison (τ γ r s : ℝ) :=
  max 1 (max (outsideCost (r-s)) (max (|eachFactor r s γ| * outsideCost (r-s))
    (factor γ r s * (2+mixing τ γ r s))))

theorem comparison_one (τ γ r s : ℝ) : 1 ≤ comparison τ γ r s :=
  le_max_left _ _

theorem comparison_pos (τ γ r s : ℝ) : 0 < comparison τ γ r s :=
  zero_lt_one.trans_le (comparison_one _ _ _ _)

theorem comparison_out (τ γ r s : ℝ) :
    outsideCost (r-s) ≤ comparison τ γ r s :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem comparison_each (τ γ r s : ℝ) :
    |eachFactor r s γ| * outsideCost (r-s) ≤ comparison τ γ r s :=
  le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))

theorem comparison_in (τ γ r s : ℝ) :
    factor γ r s * (2+mixing τ γ r s) ≤ comparison τ γ r s :=
  le_trans (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))

theorem compare_point (hy : 0 ≤ Y) (he : 0 ≤ E)
    (hf : 0 ≤ F) (hm : 0 ≤ M) (hb : F*(2+M) ≤ k)
    (hw : 0 ≤ W) (hw' : W ≤ 1)
    (hx : X ≤ F*(Z + R)) (hz : W*Z ≤ 2*Y) (hr : 0 ≤ R) (hr' : R ≤ M*E) :
    W*X ≤ k*(Y+E) := by
  have h₁ := (mul_le_of_le_one_left hr hw').trans hr'
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hz h₁) hf
  have h₃ := mul_le_mul_of_nonneg_left hx hw
  have h₄ := mul_le_mul_of_nonneg_right hb (add_nonneg hy he)
  linarith only [h₂,h₃,h₄,show 0 ≤ F*M*Y by positivity,show 0 ≤ F*E by positivity]

end KAM.II.Transfer
