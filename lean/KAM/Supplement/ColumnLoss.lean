import KAM.Supplement.RiskSample
import KAM.III.SharpMiddleColumn
import KAM.III.SharpSingleBand
import KAM.III.SharpLow

/-! One loss tending to zero for the three physical column ranges. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile KAM.III.Sharp

def rowCap (ω : ℝ) (P Q : ℕ) (x : ℝ) : Prop :=
  clusterLambda P Q (cut P) W ≤ (Q:ℝ)^(2-r)*x ∧
  ∀ i : ℕ, cut P < i → 4*π^2*Strip.K ω r i ≤ (Q:ℝ)^(2-r)*x

def columnLoss (P : ℕ) (A R : ℝ) : ℝ :=
  (2000*R+farCost)*widthCost P (rad P) +
    (lowCost A*R+middleCost+omitCost)*(rad P+Sharp.error P)

lemma width_upper {m : ℝ} (hm : m ≤ rad P) :
    widthCost P m ≤ widthCost P (rad P) :=
  mul_le_mul_of_nonneg_left (add_le_add_left hm _) (zero_le_one.trans span_ge)

lemma price_upper {m : ℝ} (hm : m ≤ rad P) :
    price P m ≤ price P (rad P) :=
  mul_le_mul_of_nonneg_left (add_le_add_left hm _) pay_pos.le

lemma column_loss_le {A R : ℝ} (hp : 0 < P) (ha : 0 ≤ A) (hR : 0 ≤ R) {m : ℝ}
    (hm : 0 ≤ m) (ht : m ≤ rad P) :
    let δ := widthCost P m
    let y := m+Sharp.error P
    lowCost A*R*y ≤ columnLoss P A R ∧
    2000*R*δ+middleCost*y ≤ columnLoss P A R ∧
    (64*R+farCost)*δ+omitCost*y ≤ columnLoss P A R := by
  have hδ := width_upper ht
  have hδ' := width_pos hp hm
  have hy := add_le_add_left ht (Sharp.error P)
  have hn := error_pos hp
  have hp' := rad_pos hp
  have hf := farCost_pos
  have hc := middleCost_pos
  have hl := lowCost_pos ha
  have ho := omitCost_pos
  have hL : lowCost A*R*(m+Sharp.error P) ≤
      (lowCost A*R+middleCost+omitCost)*(rad P+Sharp.error P) :=
    mul_le_mul (by linarith) hy (by positivity) (by positivity)
  have hM : middleCost*(m+Sharp.error P) ≤
      (lowCost A*R+middleCost+omitCost)*(rad P+Sharp.error P) :=
    mul_le_mul (by linarith [mul_nonneg hl.le hR]) hy (by positivity) (by positivity)
  have hO : omitCost*(m+Sharp.error P) ≤
      (lowCost A*R+middleCost+omitCost)*(rad P+Sharp.error P) :=
    mul_le_mul (by linarith [mul_nonneg hl.le hR]) hy (by positivity) (by positivity)
  refine ⟨hL.trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (hδ'.le.trans hδ))), add_le_add ?_ hM,add_le_add ?_ hO⟩
  · exact mul_le_mul (by linarith) hδ hδ'.le (by positivity)
  · exact mul_le_mul (by linarith) hδ hδ'.le (by positivity)

end KAM.Supplement
