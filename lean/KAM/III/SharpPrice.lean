import KAM.III.SharpFarInvoice
import KAM.III.SharpFocusedInvoice

/-! A single radius for both Jacobi costs and all four mass payments. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def commonCost (a b c : ℝ) :=
  1024*pay + 1024*spanFactor + lowCost a + extremeCost + normalCost b + focusedCost c

theorem common_bounds {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let D := commonCost a b c
    1024 ≤ D ∧ 1024*pay ≤ D ∧ 1024*spanFactor ≤ D ∧
    lowCost a ≤ D ∧ extremeCost ≤ D ∧ normalCost b ≤ D ∧ focusedCost c ≤ D := by
  have h₁ := pay_ge
  have h₂ := span_ge
  have h₃ := lowCost_pos ha
  have h₄ := extremeCost_pos
  have h₅ := normalCost_pos hb
  have h₆ := focusedCost_pos hc
  dsimp only [commonCost]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem price_ready {D m : ℝ} (hd : 1024 ≤ D) (hp : 0 < P) (h₁ : 1024*pay ≤ D)
    (h₂ : 1024*spanFactor ≤ D) (hm : 0 ≤ m) (ht : m ≤ 1/D)
    (he : (P:ℝ)^(-0.0005:ℝ) ≤ 1/D) :
    (P:ℝ)^(-0.01:ℝ) ≤ 1/1024 ∧ price P m ≤ 1/40 ∧ widthCost P m ≤ 1/16 := by
  have hd₀ : 0 < D := by linarith
  have hx := (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp : 1 ≤ (P:ℝ))
    (by norm_num : (-0.01:ℝ) ≤ -0.0005)).trans he
  refine ⟨hx.trans (one_div_le_one_div_of_le (by norm_num) hd),?_,?_⟩
  · have hh₁ := mul_le_mul_of_nonneg_right h₁ hm
    have hh₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (P:ℝ)^(-0.01:ℝ))
    unfold price debt
    linarith only [hh₁,hh₂,(le_div_iff₀ hd₀).mp ht,(le_div_iff₀ hd₀).mp hx]
  have hh₁ := mul_le_mul_of_nonneg_right h₂ hm
  have hh₂ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (P:ℝ)^(-0.0005:ℝ))
  unfold widthCost
  linarith only [hh₁,hh₂,(le_div_iff₀ hd₀).mp ht,(le_div_iff₀ hd₀).mp he]

theorem low_invoice (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hft : ‖f‖ ≤ t) (hP : h.P j ≤ N+1) (hN : N < L) (hQ : 8*L < h.Q j)
    (hbig : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (ha : 0 ≤ A) (hb : price (h.P j) ‖proj N f‖ ≤ 1/40) (hu : lowCost A*t ≤ 1)
    (hc : (L:ℝ) ≤ lStar (h.P j) →
      projectedMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 f)) ≤
        1+A*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)) (z : ℂ) (hz : ‖z‖ = 1) :
    Invoice (h.P j) (h.Q j) N t ‖proj N f‖ ‖column ω r 0 f (cosine L z hz)‖ (lowCost A) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hm := (Wiener.proj_norm N f).trans hft
  have hh := lowCost_pos ha
  have hx := error_pos hp
  apply visible_invoice hp hq (norm_nonneg _) hm hh.le hu
  refine (low_column h reg hf ht he hP hN hQ hbig hs ha hb hc z hz).trans ?_
  exact mul_le_mul (lambda_low h j N ((norm_nonneg _).trans hm))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (nonlinear_range hp hP).1) hh.le)) (by positivity)
    (lambda_pos hp hq N t).le

end KAM.III.Sharp
