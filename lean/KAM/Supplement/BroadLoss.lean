import KAM.Supplement.BroadLow
import KAM.Supplement.BroadMid
import KAM.Supplement.ColumnSum

/-! A single vanishing bound for all three ranges of hidden columns. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

open KAM.III.Profile KAM.III.Sharp

variable (η H : ℝ)

def columnLossR (P : ℕ) (A R : ℝ) : ℝ :=
  (2000*R+(H*farCost))*widthCost P (H^2*rad P) +
    (lowCostR η A*R+(H*middleCost)+(H*omitCost))*((H^2*rad P)+Sharp.error P)

lemma width_upperR {m : ℝ} (hm : m ≤ (H^2*rad P)) :
    widthCost P m ≤ widthCost P (H^2*rad P) :=
  mul_le_mul_of_nonneg_left (add_le_add_left hm _) (zero_le_one.trans span_ge)

lemma price_upperR {m : ℝ} (hm : m ≤ (H^2*rad P)) :
    price P m ≤ price P (H^2*rad P) :=
  mul_le_mul_of_nonneg_left (add_le_add_left hm _) pay_pos.le

lemma column_loss_leR (hH : 1 ≤ H) {A R : ℝ} (hp : 0 < P) (ha : 0 ≤ A) (hR : 0 ≤ R) {m : ℝ}
    (hm : 0 ≤ m) (ht : m ≤ (H^2*rad P)) :
    let δ := widthCost P m
    let y := m+Sharp.error P
    lowCostR η A*R*y ≤ columnLossR η H P A R ∧
    2000*R*δ+(H*middleCost)*y ≤ columnLossR η H P A R ∧
    (64*R+(H*farCost))*δ+(H*omitCost)*y ≤ columnLossR η H P A R := by
  have hδ := width_upperR H ht
  have hδ' := width_pos hp hm
  have hy := add_le_add_left ht (Sharp.error P)
  have hn := error_pos hp
  have hp' := rad_pos hp
  have HH : 0 < H := zero_lt_one.trans_le hH
  have hf := mul_pos HH farCost_pos
  have hc := mul_pos HH middleCost_pos
  have hl := lowCostR_pos η ha
  have ho := mul_pos HH omitCost_pos
  have hL : lowCostR η A*R*(m+Sharp.error P) ≤
      (lowCostR η A*R+(H*middleCost)+(H*omitCost))*((H^2*rad P)+Sharp.error P) :=
    mul_le_mul (by linarith) hy (by positivity) (by positivity)
  have hM : (H*middleCost)*(m+Sharp.error P) ≤
      (lowCostR η A*R+(H*middleCost)+(H*omitCost))*((H^2*rad P)+Sharp.error P) :=
    mul_le_mul (by linarith [mul_nonneg hl.le hR]) hy (by positivity) (by positivity)
  have hO : (H*omitCost)*(m+Sharp.error P) ≤
      (lowCostR η A*R+(H*middleCost)+(H*omitCost))*((H^2*rad P)+Sharp.error P) :=
    mul_le_mul (by linarith [mul_nonneg hl.le hR]) hy (by positivity) (by positivity)
  refine ⟨hL.trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (hδ'.le.trans hδ))), add_le_add ?_ hM,add_le_add ?_ hO⟩
  · exact mul_le_mul (by linarith) hδ hδ'.le (by positivity)
  · exact mul_le_mul (by linarith) hδ hδ'.le (by positivity)

theorem low_score_payR (hH : 1 ≤ H) {x R A m v a D : ℝ}
    (hp : 0 < P) (ha : 0 ≤ A) (hd : 0 ≤ D) (hx : 0 ≤ x)
    (hr : x ≤ R) (hm : 0 ≤ m) (ht : m ≤ (H^2*rad P))
    (hl : a ≤ D*x) (hv : v ≤ a*(1+lowCostR η A*(m+Sharp.error P))) :
    v ≤ D*(x+columnLossR η H P A R) := by
  have hl' := lowCostR_pos η ha
  have he := error_pos hp
  have hh := (column_loss_leR η H hH hp ha (hx.trans hr) hm ht).1
  refine hv.trans ((mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ lowCostR η A * (m+Sharp.error P) by positivity)
  linarith only [hr',hh]

theorem middle_score_payR (hH : 1 ≤ H) {x R A m v D : ℝ}
    (hp : 0 < P) (ha : 0 ≤ A) (hd : 0 ≤ D) (hx : 0 ≤ x)
    (hr : x ≤ R) (hm : 0 ≤ m) (ht : m ≤ (H^2*rad P))
    (hv : v ≤ D*x*(1+2000*widthCost P m)+(H*middleCost)*D*(m+Sharp.error P)) :
    v ≤ D*(x+columnLossR η H P A R) := by
  have hh := (column_loss_leR η H hH hp ha (hx.trans hr) hm ht).2.1
  have hr' := mul_le_mul_of_nonneg_right hr (width_pos hp hm).le
  have hb : x*(1+2000*widthCost P m)+(H*middleCost)*(m+Sharp.error P) ≤
      x+columnLossR η H P A R := by linarith only [hr',hh]
  linarith only [hv,mul_le_mul_of_nonneg_left hb hd]

theorem far_score_payR (hH : 1 ≤ H) {x R A m v D : ℝ}
    (hp : 0 < P) (ha : 0 ≤ A) (hd : 0 ≤ D) (hx : 0 ≤ x)
    (hr : x ≤ R) (hm : 0 ≤ m) (ht : m ≤ (H^2*rad P))
    (hv : v ≤ D*x*(1+64*widthCost P m)+(H*farCost)*D*widthCost P m+
      (H*omitCost)*D*(m+Sharp.error P)) :
    v ≤ D*(x+columnLossR η H P A R) := by
  have hh := (column_loss_leR η H hH hp ha (hx.trans hr) hm ht).2.2
  have hr' := mul_le_mul_of_nonneg_right hr (width_pos hp hm).le
  have hb : x*(1+64*widthCost P m)+(H*farCost)*widthCost P m+(H*omitCost)*(m+Sharp.error P) ≤
      x+columnLossR η H P A R := by linarith only [hr',hh]
  linarith only [hv,mul_le_mul_of_nonneg_left hb hd]


end KAM.Supplement
