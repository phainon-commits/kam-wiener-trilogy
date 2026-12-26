import KAM.III.FlowPrefix

/-! A same-strip absorption estimate, uniform in the radius of the force. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


def edgeCost (x g : ℝ) := 2*(invCost*(2+4*g)+1+2*x)
def forcingCost (x g : ℝ) := 2+4*g+edgeCost x g

structure Budget (p Γ M B x g : ℝ) : Prop where
  hp : 0 < p
  hΓ : 0 ≤ Γ
  hM : 0 ≤ M
  hB : 0 ≤ B
  hx : 0 ≤ x
  hg : 0 ≤ g
  residual : M*B^2 ≤ Γ
  shift₃ : 4*Γ*x*p^2 ≤ 1
  shift : M*(x*p^2)*((g+2)*Γ) ≤ 1
  drift : 4*M*x*p*B ≤ 1
  absorb : 12*invCost*p*M*B ≤ 1/4
  linear : 12*p*M*B ≤ 1

variable {p Γ M B x g X E w : ℝ}

theorem edgeCost_pos (hx : 0 ≤ x) (hg : 0 ≤ g) : 0 < edgeCost x g := by
  unfold edgeCost; have := invCost_pos; positivity

theorem Budget.bill (h : Budget p Γ M B x g) (hw : 0 ≤ w) (hX : X ≤ x*p^2*w)
    (hX₀ : 0 ≤ X) (_hE : 0 ≤ E) :
    sourceBill M M B (g*Γ) (2*g*w) X E ≤ (2+4*g)*w+12*M*B*E := by
  have hm := h.hM
  have hg := h.hg
  have ht := h.hΓ
  have h₀ : g*Γ+M*B^2+M*B^2 ≤ (g+2)*Γ := by linarith [h.residual]
  have h₁ : M*X*(g*Γ+M*B^2+M*B^2) ≤ w := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hX hm) h₀ (by positivity)
      ((mul_nonneg hm hX₀).trans (mul_le_mul_of_nonneg_left hX hm))).trans ?_
    exact le_trans (le_of_eq (by ring : M*(x*p^2*w)*((g+2)*Γ) = M*(x*p^2)*((g+2)*Γ)*w))
      (mul_le_of_le_one_left hw h.shift)
  have h₂ : 4*(M*B^2*X) ≤ w := by
    have hq := mul_le_of_le_one_left hw h.shift₃
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h.residual hX hX₀ ht)
      (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    linarith only [hq]
  unfold sourceBill remBill
  linarith only [h₁,h₂]

theorem Budget.absorption (h : Budget p Γ M B x g) (hw : 0 ≤ w)
    (hX : X ≤ x*p^2*w) (hX₀ : 0 ≤ X) (hE : 0 ≤ E)
    (he : E ≤ invCost*p * sourceBill M M B (g*Γ) (2*g*w) X E +
      (4*(M*X)*B+1/4*E) + p⁻¹ * (2 * (x*p^2*w))) :
    E ≤ edgeCost x g*p*w ∧
      sourceBill M M B (g*Γ) (2*g*w) X E ≤ forcingCost x g*w := by
  have hp := h.hp
  have hm := h.hM
  have hb := h.hB
  have hv := invCost_pos
  have hs := h.bill hw hX hX₀ hE
  have h₁ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ invCost*p)
  have h₂ : 4*(M*X)*B ≤ p*w := by
    have ht := mul_le_of_le_one_left (mul_nonneg hp.le hw) h.drift
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hX hm) (by norm_num : (0:ℝ) ≤ 4)) hb
    linarith only [hu,ht]
  have h₃ := mul_le_mul_of_nonneg_right h.absorb hE
  have h₄ : p⁻¹*(2*(x*p^2*w)) = 2*x*p*w := by field_simp
  have hv' : E ≤ edgeCost x g*p*w := by
    unfold edgeCost
    linarith only [he,h₁,h₂,h₃,h₄]
  refine ⟨hv',hs.trans ?_⟩
  have h₅ := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 12*M*B)
  have h₆ := mul_le_of_le_one_left (mul_nonneg (edgeCost_pos h.hx h.hg).le hw) h.linear
  unfold forcingCost
  linarith only [h₅,h₆]

end KAM.III.Flow
