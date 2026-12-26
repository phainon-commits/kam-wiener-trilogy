import KAM.III.Params
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace KAM.III.History

def delta : ℝ := (alpha-1.505-0.004)/2

def quietPower : ℝ := (1.72:ℝ)*(2-r)-0.004

theorem delta_exact : delta = 3911/1402000 ∧ 0 < delta := by
  norm_num [delta,alpha]

theorem quietPower_exact : quietPower = -5.1812 := by
  norm_num [quietPower,r]

theorem loudPower_exact : quietPower+delta = -(36300657/7010000) := by
  norm_num [quietPower,delta,alpha,r]

theorem active_linear_exponent :
    2+2*(1.72:ℝ)-alpha*(r+2) = (1.72:ℝ)*(2-r) := by
  norm_num [alpha,r]

theorem singleton_small_exponent :
    (alpha-0.004+0.43)/2-1 < 0 := by norm_num [alpha]

theorem curvature_exponent :
    (alpha-0.004+0.495)/2-1 = delta := by
  unfold delta
  ring

theorem future_delay_exponent :
    (100:ℝ)*(4-r) ≤ 2-r := by norm_num [r]

theorem tune_exponents (l₀ a χ : ℝ)
    (hl : l₀=2*alpha-3) (ha : a=(l₀+0.0025)/2) (hχ : χ=0.018-a) :
    0.029158<l₀ ∧ l₀<0.029159 ∧
      0.002170<χ ∧ χ<0.002171 ∧
      0 < (l₀-0.0025)/2-χ ∧
      0.6625-1-0.0025-χ < 0 ∧ 0.0025-1+0.6625/2 < (0:ℝ) := by
  subst l₀
  subst a
  subst χ
  norm_num [alpha]

end KAM.III.History
