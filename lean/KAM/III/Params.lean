import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact real parameters for the paired jumps. -/
noncomputable section
namespace KAM.III

def r : ℝ := 501/100
def alpha : ℝ := 26543/17525
def kStar (p : ℝ) := p ^ alpha
def lStar (p : ℝ) := kStar p * p ^ (0.0008 : ℝ)
def b₀ : ℝ := 0.0000004
def c₀ : ℝ := 0.0000002

theorem alpha_eq : alpha = (2 + 1.72*r)/(r+2) := by norm_num [r,alpha]

theorem kStar_pos {p : ℝ} (h : 0 < p) : 0 < kStar p := Real.rpow_pos_of_pos h _

theorem lStar_pos {p : ℝ} (h : 0 < p) : 0 < lStar p :=
  mul_pos (kStar_pos h) (Real.rpow_pos_of_pos h _)

theorem loss_eq : b₀ / 2 = c₀ := by norm_num [b₀,c₀]

end KAM.III
