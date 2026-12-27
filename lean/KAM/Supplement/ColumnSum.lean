import KAM.Supplement.ColumnLoss

/-! Paying the three explicit errors from one uniform majorant. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile KAM.III.Sharp

theorem low_score_pay {x R A m v a D : ℝ}
    (hp : 0 < P) (ha : 0 ≤ A) (hd : 0 ≤ D) (hx : 0 ≤ x)
    (hr : x ≤ R) (hm : 0 ≤ m) (ht : m ≤ rad P)
    (hl : a ≤ D*x) (hv : v ≤ a*(1+lowCost A*(m+Sharp.error P))) :
    v ≤ D*(x+columnLoss P A R) := by
  have hl' := lowCost_pos ha
  have he := error_pos hp
  have hh := (column_loss_le hp ha (hx.trans hr) hm ht).1
  refine hv.trans ((mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ lowCost A * (m+Sharp.error P) by positivity)
  linarith only [hr',hh]

theorem middle_score_pay {x R A m v D : ℝ}
    (hp : 0 < P) (ha : 0 ≤ A) (hd : 0 ≤ D) (hx : 0 ≤ x)
    (hr : x ≤ R) (hm : 0 ≤ m) (ht : m ≤ rad P)
    (hv : v ≤ D*x*(1+2000*widthCost P m)+middleCost*D*(m+Sharp.error P)) :
    v ≤ D*(x+columnLoss P A R) := by
  have hh := (column_loss_le hp ha (hx.trans hr) hm ht).2.1
  have hr' := mul_le_mul_of_nonneg_right hr (width_pos hp hm).le
  have hb : x*(1+2000*widthCost P m)+middleCost*(m+Sharp.error P) ≤
      x+columnLoss P A R := by linarith only [hr',hh]
  linarith only [hv,mul_le_mul_of_nonneg_left hb hd]

theorem far_score_pay {x R A m v D : ℝ}
    (hp : 0 < P) (ha : 0 ≤ A) (hd : 0 ≤ D) (hx : 0 ≤ x)
    (hr : x ≤ R) (hm : 0 ≤ m) (ht : m ≤ rad P)
    (hv : v ≤ D*x*(1+64*widthCost P m)+farCost*D*widthCost P m+
      omitCost*D*(m+Sharp.error P)) :
    v ≤ D*(x+columnLoss P A R) := by
  have hh := (column_loss_le hp ha (hx.trans hr) hm ht).2.2
  have hr' := mul_le_mul_of_nonneg_right hr (width_pos hp hm).le
  have hb : x*(1+64*widthCost P m)+farCost*widthCost P m+omitCost*(m+Sharp.error P) ≤
      x+columnLoss P A R := by linarith only [hr',hh]
  linarith only [hv,mul_le_mul_of_nonneg_left hb hd]

end KAM.Supplement
