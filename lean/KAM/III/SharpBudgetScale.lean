import KAM.III.SharpPickEval
import KAM.III.SharpLatePath
import KAM.III.SharpFocused

/-! Conversion into the budget variable with the original leading factor. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {m δ : ℝ}

def relCost := compose (36*spanFactor) resLoss

theorem relCost_nn : 0 ≤ relCost :=
  compose_nn (mul_nonneg (by norm_num) (zero_le_one.trans span_ge)) resLoss_pos.le

theorem Focus.crude (hh : Focus Q L δ) (hδ : δ ≤ 1/16) : (L:ℝ) ≤ 2*Q := by
  have hl := (abs_le.mp hh).2
  linarith only [hl,mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg Q),Nat.cast_nonneg (α:=ℝ) Q]

theorem Focus.fine (hh : Focus Q L (widthCost P m)) (hp : 0 < P) (hq : 0 < Q)
    (hm : m ≤ t) (ht : t ≤ 8*(P:ℝ)^(-0.1499:ℝ)) :
    (L:ℝ)/Q ≤ 1+36*spanFactor*error P := by
  have he := (hm.trans ht).trans
    (mul_le_mul_of_nonneg_left (save hp (by norm_num [c₀])) (by norm_num))
  have hδ := (width_error (m:=m) hp).trans (mul_le_mul_of_nonneg_left
    (add_le_add he (le_refl (error P))) (zero_le_one.trans span_ge))
  rw [div_le_iff₀ (by positivity)]
  linarith only [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg Q)]

theorem relative_exact (hp : 0 < P) (hq : 0 < Q) (ht : 0 < t) (L : ℕ) (m : ℝ) :
    2*Real.pi*(2*Real.pi*(L:ℝ)*(resPrice P Q resLoss*m))/clusterBudget P Q t =
      ((L:ℝ)/Q*(1+resLoss*decay P))*(m/t) := by
  rw [resPrice,clusterBudget,unitScale,Real.rpow_neg (Nat.cast_nonneg _)]
  field_simp
  <;> ring

theorem relative_profile (hp : 0 < P) (hq : 0 < Q) (ht : 0 < t)
    (hm : 0 ≤ m) (hmt : m ≤ t) (ht' : t ≤ 8*(P:ℝ)^(-0.1499:ℝ))
    (hh : Focus Q L (widthCost P m)) (hr : RealSeq F)
    (hb : Bound (priced P) F (resPrice P Q resLoss*m)) :
    2*Real.pi*(profile P L F hr).cost/clusterBudget P Q t ≤
      (1+relCost*error P)*(m/t) := by
  have hE := error_pos hp
  have hS := zero_lt_one.trans_le span_ge
  have hR := resLoss_pos
  have hT := budget_pos hp hq ht
  have hd := decay_pos hp
  have hd' : decay P ≤ error P := save hp (by norm_num [c₀])
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (profile_cost hp L hr hb) (by positivity)) hT.le).trans ?_
  rw [relative_exact hp hq ht]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg hm ht.le)
  apply (mul_le_mul (hh.fine hp hq hmt ht')
    (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hd' hR.le))
    (by positivity) (by positivity)).trans
  exact compose_le (by positivity) hR.le hE.le ((error_le hp).trans (by norm_num))

def remainderCost := 4*Real.pi*(lateLoss+awayLoss)

theorem remainderCost_pos : 0 < remainderCost :=
  mul_pos (by positivity) (add_pos lateLoss_pos awayLoss_pos)

theorem relative_remainder (hp : 0 < P) (ht : 0 < t)
    (hT : clusterBudget P Q t ≤ (P:ℝ)^(0.0001:ℝ)) (hl : (L:ℝ) ≤ 2*Q) :
    2*Real.pi*(L:ℝ)*((lateLoss+awayLoss)*unitScale P Q*decay P*t) ≤
      remainderCost*error P := by
  have ha := lateLoss_pos
  have hb := awayLoss_pos
  have hc := remainderCost_pos
  have hd := decay_pos hp
  have hs : 0 ≤ unitScale P Q := by unfold unitScale; positivity
  have hh : clusterBudget P Q t*decay P ≤ error P := by
    apply (mul_le_mul_of_nonneg_right hT hd.le).trans
    rw [decay,← Real.rpow_add (Nat.cast_pos.mpr hp)]
    exact save hp (by norm_num [c₀])
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 2*Real.pi)) (by positivity)).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh hc.le)
  rw [unitScale,Real.rpow_neg (Nat.cast_nonneg _),clusterBudget,remainderCost]
  ring

end KAM.III.Sharp
