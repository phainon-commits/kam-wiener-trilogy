import KAM.II.TransferSpec

/-! Absorbing the resonant part of the transfer error. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer
variable {N : ℕ} {P Q B t : ℝ} {w : Window ω N}

variable {A D E T S M G V Y R H₀ : ℝ}

structure Factors (A D E T B : ℝ) : Prop where
  d : 0 ≤ D
  small : T ≤ 1/40
  nonneg : 0 ≤ T
  main : A ≤ B/2
  err : E ≤ B/2
  pos : 0 ≤ B
  pair : 2*D ≤ B
  extra : 2*D*E ≤ B
  absorb : 2*D*E*T ≤ 1

theorem factors (h : Shell.Regime ω τ γ C r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ht' : t ≤ threshold τ γ C r s) :
    Factors (mainCost s) (lowerCost s Window.residueConstant) (errorCost γ r s)
      (slopeCost τ γ C r s * t) (factor γ r s) := by
  have hd := lowerCost_pos s
  have hc := slopeCost_pos h s
  have hb := factor_pos γ r hs
  have hp := abs_nonneg (mainCost s)
  have he := abs_nonneg (errorCost γ r s)
  have h₁ := mul_nonneg hd.le he
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (errorCost γ r s)) hd.le
  have hm : 2*lowerCost s Window.residueConstant*errorCost γ r s ≤ factor γ r s := by
    unfold factor
    dsimp only
    linarith
  rw [threshold,abs_of_pos hc,le_div_iff₀ (by positivity)] at ht'
  have h₃ := mul_nonneg ht hb.le
  have h₄ := mul_nonneg (mul_nonneg hc.le ht) hb.le
  refine ⟨hd.le,by linarith,by positivity,?_,?_,hb.le,?_,hm,?_⟩
  · unfold factor
    dsimp only
    linarith [le_abs_self (mainCost s)]
  · unfold factor
    dsimp only
    linarith [le_abs_self (errorCost γ r s)]
  · unfold factor
    dsimp only
    linarith
  · have h₅ := mul_nonneg hc.le ht
    linarith [mul_le_mul_of_nonneg_right hm h₅]

namespace Factors
variable (h : Factors A D E T B)
include h

theorem upper (hg : 0 ≤ G) (hs : 0 ≤ S) (hr : 0 ≤ R)
    (hv : V ≤ A*S*G + E*(1+T*S+R)*G) :
    V ≤ B*G*(S+1+R) := by
  have ht := h.nonneg
  have hb := h.pos
  have h₁ := mul_le_mul_of_nonneg_right h.main (mul_nonneg hs hg)
  have h₂ := mul_le_mul_of_nonneg_right h.err
    (show 0 ≤ (1+T*S+R)*G by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (show T ≤ 1 by linarith [h.small])
    (show 0 ≤ B*G*S by positivity)
  linarith only [h₁,h₂,h₃,hv,show 0 ≤ B*G*(1+R) by positivity]

theorem lower (hg : 0 ≤ G) (hs : 0 ≤ S) (hr : 0 ≤ R) (hy : 0 ≤ Y)
    (hv : G*S ≤ D*(Y+E*(1+T*S+R)*G)) :
    G*S ≤ B*(Y+G*(1+R)) := by
  linarith only [hv,mul_le_mul_of_nonneg_right h.pair hy,
    mul_le_mul_of_nonneg_right h.extra (show 0 ≤ G*(1+R) by positivity),
    mul_le_mul_of_nonneg_right h.absorb (mul_nonneg hg hs)]

theorem rough (hg : 0 ≤ G) (hm : 0 ≤ M) (hy : 0 ≤ Y)
    (hv : G*S ≤ D*(Y+E*(1+T*M)*G)) :
    G*S ≤ B*(Y+G*(1+T*M)) := by
  have ht := h.nonneg
  have hb := h.pos
  linarith only [hv,mul_le_mul_of_nonneg_right h.pair hy,
    mul_le_mul_of_nonneg_right h.extra (show 0 ≤ G*(1+T*M) by positivity),
    show 0 ≤ B*(Y+G*(1+T*M)) by positivity]

end Factors
end Transfer
end KAM.II
