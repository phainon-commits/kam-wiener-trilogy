import KAM.III.FlowAbsorb
import KAM.III.HighBand

/-! Uniformity of the absorption hypotheses for all sufficiently large P. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter
variable {p m t x g : ℝ}

def cap (m p : ℝ) := m * p^(0.14:ℝ)
def window (x g p t : ℝ) := 2 * edgeCost x g * p * High.gamma p t

theorem gamma_nn (hp : 0 < p) (ht : 0 ≤ t) : 0 ≤ High.gamma p t :=
  mul_nonneg ht (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)

theorem cap_one (hm : 1 ≤ m) (hp : 1 ≤ p) : 1 ≤ cap m p :=
  one_le_mul_of_one_le_of_one_le hm (Real.one_le_rpow hp (by norm_num))

theorem cap_decay (hp : 1 ≤ p) (hm : 0 ≤ m) (ht : t ≤ 1) {c : ℝ}
    (hc : 0 ≤ c) (h : c*m ≤ p^(0.2:ℝ)) :
    c*cap m p*p^2*High.gamma p t ≤ 1 := by
  have hp' := zero_lt_one.trans_le hp
  unfold cap High.gamma High.H
  rw [← Real.rpow_mul hp'.le,← Real.rpow_two p]
  have hi := Real.rpow_pos_of_pos hp' (0.49999 * -r)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hi.le ht) (by positivity)) ?_
  rw [← mul_assoc c m, mul_assoc (c*m),mul_assoc (c*m),← Real.rpow_add hp',← Real.rpow_add hp']
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← Real.rpow_add hp']
  exact Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num [r])

theorem beyond (c : ℝ) : ∀ᶠ p : ℝ in atTop, c ≤ p^(0.2:ℝ) :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.2)).eventually (eventually_ge_atTop c)

theorem budget_late (hx : 0 ≤ x) (hg : 0 ≤ g) (hm : 1 ≤ m) :
    ∀ᶠ p : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Budget p (High.gamma p t) (cap m p) (window x g p t) x g := by
  let L := 2 * edgeCost x g
  have hL : 0 < L := mul_pos (by norm_num) (edgeCost_pos hx hg)
  have hi := invCost_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ),beyond (L^2*m),beyond (4*x*m),
    beyond (x*(g+2)*m),beyond (4*x*L*m),beyond (48*invCost*L*m),beyond (12*L*m)]
    with p hp h₁ h₂ h₃ h₄ h₅ h₆
  intro t ht ht'
  have hp' := zero_lt_one.trans_le hp
  have hM := cap_one hm hp
  have hΓ := gamma_nn hp' ht
  have b {c : ℝ} (he : c*m ≤ p^(0.2:ℝ)) (hc : 0 ≤ c) :=
    cap_decay hp (zero_le_one.trans hm) ht' hc he
  have he : window x g p t = L*p*High.gamma p t := rfl
  rw [he]
  refine ⟨hp',hΓ,zero_le_one.trans hM,by positivity,hx,hg,?_,?_,?_,?_,?_,?_⟩
  · have h := mul_le_of_le_one_left hΓ (b h₁ (by positivity))
    linarith only [h]
  · have h := b h₂ (by positivity)
    have k := mul_le_mul_of_nonneg_right hM
      (show 0 ≤ 4*x*p^2*High.gamma p t by positivity)
    linarith only [h,k]
  · linarith only [b h₃ (by positivity)]
  · linarith only [b h₄ (by positivity)]
  · linarith only [b h₅ (by positivity)]
  · linarith only [b h₆ (by positivity)]

end KAM.III.Flow
