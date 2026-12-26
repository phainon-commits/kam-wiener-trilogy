import KAM.III.FlowThreshold

/-! Allocating the slow strip before composing at the fast scale. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter KAM.II KAM.III.Moment KAM.III.Lattice
variable {ω p t V x y z m n a e : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j L K : ℕ}

namespace Threshold
variable (d : Threshold p)
include d

theorem slope_budget :
    1/8 + firstRate p / slowScale p + (firstRate p + secondRate p / slowScale p) / earlyCost p ≤ 1/2 := by
  have h₁ := (d.four.mul (d.curvature.div 0.05)).small (by norm_num [slack])
  have h₂ := ((d.fee (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).mul
    ((d.curvature.plus (d.jerk.div 0.05) d.two).div 0.168)).small (by norm_num [slack])
  unfold slowScale earlyCost
  linarith only [h₁,h₂]

theorem room (hK : 0 < K) (hL : K ≤ L) (hH : (K:ℝ) ≤ High.H p)
    (hV : p^(0.5:ℝ) ≤ 2*V) (hx : Under p x (-0.5049)) :
    reach L + 5/V + x ≤ Slow.width K := by
  have hp := d.pos
  have hv : 0 < V := by linarith [Real.rpow_pos_of_pos hp (0.5:ℝ)]
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hkk := (Under.power d.one 0.49999).lower hk.le hH
  have h₁ := (d.bulk.mul (hkk.mul hx)).small (by norm_num [slack])
  have h₂ := ((d.bulk.mul hkk).relax (by norm_num [slack] : slack+0.49999 ≤ 0.5)).le.trans hV
  have h₃ : 5/V ≤ (1/4096:ℝ)/K := by
    rw [div_le_div_iff₀ hv hk]
    linarith only [h₂]
  have h₄ : x ≤ (1/4096:ℝ)/K := (le_div_iff₀ hk).mpr (by linarith only [h₁])
  refine (add_le_add (add_le_add (reach_anti hK hL) h₃) h₄).trans ?_
  unfold reach c₁ Slow.width
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) hk.le

theorem separated (hV : Under p V 0.5) : 8*V < p := by
  have he := ((d.fee (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul hV).relax
    (by norm_num [slack] : slack+0.5 ≤ 1)
  have hl := he.le
  rw [Real.rpow_one] at hl
  linarith only [hl,d.pos]

end Threshold

theorem root_P (h : SparsePairs hw) (j : ℕ) : (h.P j:ℝ)^(0.5:ℝ) ≤ 2*(h.U j:ℝ) := by
  rw [show (0.5:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  have hl : (h.P j:ℝ) ≤ 2*(h.U j:ℝ)^2 := by exact_mod_cast (h.P_bounds j).2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (h.U j:ℝ)]⟩

theorem passage_of_stage {C : ℝ} (s : Stage h C t j K L) (d : Threshold (h.P (j+1))) :
    Passage h j L :=
  ⟨by exact_mod_cast d.separated (Under.pair h (j+1)),s.Lpos,s.hi⟩

end KAM.III.Flow
