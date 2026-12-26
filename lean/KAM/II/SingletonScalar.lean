import KAM.II.PickDomain
import KAM.II.TransferComparison

/-! Scalar estimates for the singleton and unrestricted comparisons. -/
noncomputable section
namespace KAM.II
open I I.Strip

def pickFactor (A D : ℝ) := 4^(A+2)*D

def singletonLower (γ r s D : ℝ) :=
  let A := r-s
  let H := pickFactor A D
  1+Window.fallback γ A+2*H+2*H*Transfer.factor γ r s*(4+gainCost A)+gainCost A

def arithmeticUpper (τ γ r s U : ℝ) :=
  1+Transfer.comparison τ γ r s +
    Transfer.factor γ r s * (gainCost (r-s) + U*(gainCost (r-s)+1))

def absorption (τ γ C r s U D : ℝ) :=
  pickFactor (r-s) D * Transfer.factor γ r s * Transfer.slopeCost τ γ C r s * U

variable {τ γ C r s D U X H B K Y T G S M R v Z : ℝ}

theorem pickFactor_pos (A : ℝ) (hd : 0 < D) : 0 < pickFactor A D := by
  unfold pickFactor
  positivity

theorem singletonLower_ge (γ r s : ℝ) (hd : 0 < D) :
    1 ≤ singletonLower γ r s D ∧ Window.fallback γ (r-s) ≤ singletonLower γ r s D ∧
    2*pickFactor (r-s) D ≤ singletonLower γ r s D ∧
    2*pickFactor (r-s) D*Transfer.factor γ r s*(4+gainCost (r-s))+gainCost (r-s)
      ≤ singletonLower γ r s D := by
  have h₁ := Window.fallback_pos γ (r-s)
  have h₂ := pickFactor_pos (r-s) hd
  have h₃ := gainCost_pos (r-s)
  have h₄ := Transfer.factor_positive γ r s
  have h₅ := mul_pos (mul_pos (mul_pos zero_lt_two h₂) h₄)
    (by positivity : 0 < 4+gainCost (r-s))
  unfold singletonLower
  dsimp only
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem arithmeticUpper_ge (τ γ r s : ℝ) (hu : 0 < U) :
    1 ≤ arithmeticUpper τ γ r s U ∧
    Transfer.comparison τ γ r s ≤ arithmeticUpper τ γ r s U ∧
    Transfer.factor γ r s * (gainCost (r-s) + U*(gainCost (r-s)+1))
      ≤ arithmeticUpper τ γ r s U := by
  have h₁ := Transfer.comparison_pos τ γ r s
  have h₂ := gainCost_pos (r-s)
  have h₃ := Transfer.factor_positive γ r s
  have h₄ : 0 < Transfer.factor γ r s * (gainCost (r-s)+U*(gainCost (r-s)+1)) :=
    by positivity
  unfold arithmeticUpper
  exact ⟨by linarith,by linarith,by linarith⟩

theorem absorb_gain (hh : 0 ≤ H) (hb : 0 ≤ B) (ht : 0 ≤ T) (_hu : 0 ≤ U)
    (hk : 0 ≤ K) (hy : 0 ≤ Y) (hx : 0 ≤ X)
    (hs : H*B*T*U ≤ 1/2) (hp : X ≤ H*(G*S))
    (hl : G*S ≤ B*(v+Z+G*(1+T*M))) (hv : v ≤ 2*Y) (hz : Z ≤ 2*Y)
    (hg : G ≤ K*Y) (hm : G*M ≤ U*(K*Y+X)) :
    X ≤ (2*H*B*(4+K)+K)*Y := by
  have h₁ := hp.trans (mul_le_mul_of_nonneg_left hl hh)
  have h₂ := mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hh hb) ht)
  have h₃ := mul_le_mul_of_nonneg_right hs (add_nonneg (mul_nonneg hk hy) hx)
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv hz) hg)
    (mul_nonneg hh hb)
  linarith only [h₁,h₂,h₃,h₄]

theorem coarse_gain (hb : 0 ≤ B) (hg : G ≤ K*Y) (hm : G*M ≤ U*(K*Y+Y))
    (hv : v ≤ B*G*(1+M)) : v ≤ B*(K+U*(K+1))*Y := by
  linarith only [hv,mul_le_mul_of_nonneg_left (add_le_add hg hm) hb]

end KAM.II
