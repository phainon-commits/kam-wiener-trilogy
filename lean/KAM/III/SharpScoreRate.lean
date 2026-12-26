import KAM.III.SharpBuildSplit
import KAM.III.SharpScoreTail
import KAM.III.ProfileTransitionTailRate

/-! A common power for the retained and omitted transition errors. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def baseLoss := 50*5+2*Packet.unitSlope*5*4*initialCost
def phaseFactor := 1+relCost
def tailLoss := 4*(phaseFactor^2+phaseFactor)
def scoreLoss := ((baseLoss+relCost+baseLoss*relCost)*Profile.mass+
  Profile.mass*(tailLoss+remainderCost))+64

theorem baseLoss_pos : 0 < baseLoss := by
  have h₁ : 0 ≤ Packet.unitSlope := norm_nonneg _
  have h₂ := initialCost_pos
  unfold baseLoss
  positivity

theorem phaseFactor_pos : 0 < phaseFactor := add_pos_of_pos_of_nonneg one_pos relCost_nn

theorem tailLoss_pos : 0 < tailLoss := by
  have := phaseFactor_pos
  unfold tailLoss
  positivity

theorem scoreLoss_pos : 0 < scoreLoss := by
  have := baseLoss_pos
  have := relCost_nn
  have := Profile.mass_nonneg
  have := tailLoss_pos
  have := remainderCost_pos
  unfold scoreLoss
  positivity

theorem split_size (p : Phase) (hp : 0 < P) (hT : 0 < T)
    (hT' : T ≤ (P:ℝ)^(0.0001:ℝ)) {x : ℝ} (hx : x ≤ 1)
    (hb : 2*Real.pi*p.cost/T ≤ (1+relCost*error P)*x) :
    p.cost ≤ phaseFactor*(P:ℝ)^(0.0001:ℝ) := by
  have hc := relCost_nn
  have he := error_pos hp
  have hh : 2*Real.pi*p.cost/T ≤ phaseFactor :=
    (hb.trans (mul_le_of_le_one_right (by positivity) hx)).trans
      (add_le_add (le_refl _) (mul_le_of_le_one_right hc (error_le hp)))
  exact (le_mul_of_one_le_left p.cost_nonneg (by linarith [Real.pi_gt_three] :
    1 ≤ 2*Real.pi)).trans (((div_le_iff₀ hT).mp hh).trans
      (mul_le_mul_of_nonneg_left hT' phaseFactor_pos.le))

theorem score_rate (p : Phase) (hp : 0 < P)
    (hc : p.cost ≤ phaseFactor*(P:ℝ)^(0.0001:ℝ)) :
    let δ := baseLoss*(P:ℝ)^(-0.009:ℝ)
    let ε := relCost*error P
    (δ+ε+δ*ε)*Profile.mass+
      Profile.mass*(2*(p.cost^2+p.cost)/(depth P:ℝ)+remainderCost*error P)+64*error P ≤
        scoreLoss*error P := by
  have ha := baseLoss_pos
  have hb := relCost_nn
  have he := error_pos hp
  have hm := Profile.mass_nonneg
  have hh := tailLoss_pos
  have h₀ := mul_le_mul_of_nonneg_left (save hp (by norm_num [c₀] : (-0.009:ℝ) ≤ -c₀)) ha.le
  have h₁ := mul_le_mul h₀ (mul_le_of_le_one_right hb (error_le hp))
    (mul_nonneg hb he.le) (mul_nonneg ha.le he.le)
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add
    (add_le_add h₀ (le_refl (relCost*error P))) h₁) hm
  have h₃ : 2*(p.cost^2+p.cost)/(depth P:ℝ) ≤ tailLoss*error P :=
    (transition_tail_rate p (Nat.one_le_cast.mpr hp) phaseFactor_pos.le hc).trans
      (mul_le_mul_of_nonneg_left (save hp (by norm_num [c₀])) hh.le)
  have h₄ := mul_le_mul_of_nonneg_left h₃ hm
  dsimp only [scoreLoss]
  linarith only [h₂,h₄]

theorem scaled_card (hp : 0 < P) :
    ((Finset.Icc (-(2*(depth P:ℤ))) (2*(depth P:ℤ))).card:ℝ) ≤
      5*(P:ℝ)^(0.001:ℝ) := by
  have ht : (Finset.Icc (-(2*(depth P:ℤ))) (2*(depth P:ℤ))).card ≤ 5*depth P := by
    rw [Int.card_Icc]
    have := depth_pos hp
    omega
  exact (show ((Finset.Icc (-(2*(depth P:ℤ))) (2*(depth P:ℤ))).card:ℝ) ≤
    5*depth P by exact_mod_cast ht).trans (mul_le_mul_of_nonneg_left (depth_bounds hp).2 (by norm_num))

end KAM.III.Sharp
