import KAM.III.RationalGlobalCutoff

noncomputable section
namespace KAM.III
open KAM.I.Strip MeasureTheory Set

theorem rational_global_cost {P C₅ K V E Λ β ζ l r : ℝ}
    (hP : 1 ≤ P) (hC : 0 ≤ C₅) (hK : 0 ≤ K) (hV : 0 ≤ V) (_hE : 0 ≤ E)
    (hβ : 0 ≤ β) (hlen : r-l ≤ 1) (hΛ : 0 < Λ)
    {A' : ℝ → ℂ} (hVar : (∫ z in l..r, ‖A' z‖) ≤ V+E*P^ζ) :
    let e := (0.059+β)/5
    (((r-l)*((1+C₅)*P^e)+1)*rationalIBPCost 1 K+2*(∫ z in l..r, ‖A' z‖))/
      (P^(-β)*(‖mode 1‖*Λ)) ≤
      (((2+C₅)*rationalIBPCost 1 K+2*V)*P^e+2*E*P^ζ)/(P^(-β)*(‖mode 1‖*Λ)) := by
  dsimp only
  let e := (0.059+β)/5
  have he : 1 ≤ P^e := Real.one_le_rpow hP (by dsimp [e]; linarith)
  have hIBP : 0 ≤ rationalIBPCost 1 K := by unfold rationalIBPCost; positivity
  have hF : (r-l)*((1+C₅)*P^e)+1 ≤ (2+C₅)*P^e := by
    calc
      _ ≤ 1*((1+C₅)*P^e)+P^e :=
        add_le_add (mul_le_mul_of_nonneg_right hlen (by positivity)) he
      _ = _ := by ring
  have H₁ := mul_le_mul_of_nonneg_right hF hIBP
  have H₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*V by positivity)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  dsimp only [e] at H₁ H₂
  nlinarith only [H₁,H₂,hVar]

theorem rational_preliminary_exponents {w a ζ β : ℝ} (ha : a ≤ 0.01458)
    (hcases : (β=0.19 ∧ ζ=0.216) ∨ (β=0.27 ∧ ζ=0.011)) :
    β+max ((0.059+β)/5) ζ+a+0.0484+0.00193-0.505+b₀-w ≤ -w-0.034 := by
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · linarith only [ha,rational_initial_error_exponents.1]
  · linarith only [ha,rational_initial_error_exponents.2.1]

end KAM.III
