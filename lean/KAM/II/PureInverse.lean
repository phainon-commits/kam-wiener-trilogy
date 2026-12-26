import KAM.II.PureUpper

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton

theorem inverse_profile {u : Seq} (hu : Mem (1/2) u) (hur : RealSeq u)
    (a m A B X : ℝ) (ha : 0 ≤ a) (hX : 0 ≤ X)
    (haA : a ≤ A*m) (huX : size (1/2) u ≤ X*a) (hs : X*a ≤ 1/8)
    (z : ℂ) (he : size (1/2) (u-unitWave (-a) z) ≤ B*m*a) :
    ∃ v, Mem (1/8) v ∧ RealSeq v ∧ size (1/8) v ≤ X*a ∧
      size (1/8) (v-unitWave a z) ≤ (B+4*X^2*A)*m*a ∧
      Function.RightInverse (Shell.realLift v) (Shell.realLift u) := by
  have h₁ : (1/8:ℝ) + 1/8 = 1/4 := by norm_num
  have h₂ : (1/2:ℝ) - 1/4 = 1/4 := by norm_num
  obtain ⟨hD,hDb⟩ := derivative_cost hu (show 0 < (1/4:ℝ) by norm_num)
  rw [h₂] at hD hDb
  have h₃ := hu.restrict (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hh : D (-u) = -(D u) := by funext j; simp [D,Coeff.diagonal_apply]
  have hu₀ : Mem ((1/8:ℝ)+1/8) (-u) := by rw [h₁]; exact h₃.1.neg
  have hu₁ : Mem ((1/8:ℝ)+1/8) (D (-u)) := by rw [h₁,hh]; exact hD.neg
  have hNeg (R : ℝ) (w : Seq) : size R (-w) = size R w := by
    simp only [size, mass, Pi.neg_apply, norm_neg]
  have hs₀ : size ((1/8:ℝ)+1/8) (-u) ≤ X*a := by rw [h₁,hNeg]; exact h₃.2.trans huX
  have hs₁ : size ((1/8:ℝ)+1/8) (D (-u)) ≤ 4*X*a := by
    rw [h₁,hh,hNeg]
    calc
      _ ≤ (1/4:ℝ)⁻¹ * size (1/2) u := hDb
      _ ≤ (1/4:ℝ)⁻¹ * (X*a) := by gcongr
      _ = _ := by ring
  obtain ⟨v,hv,hV,hfix,hid⟩ := inverse_strip (ρ := 1/8) (R := 1/8)
    (by norm_num) hu₀ hu₁ (hs₀.trans hs) (hs₁.trans (by linarith))
  have hVr : RealSeq v :=
    inverse_real_fixed (by norm_num) hu₀ hu₁ (hs₀.trans hs) (hs₁.trans (by linarith))
      hur.opposite hv (hV.trans (hs₀.trans hs)) hfix
  have hVc := hV.trans hs₀
  have hVw : size (1/8) (v+u) ≤ (4*X*a)*(X*a) := by
    have h := compose_diff hv (mem_zero (1/8)) (by norm_num : (0:ℝ) ≤ 1/8)
      (hVc.trans hs) (by simp [size,mass] : size (1/8) (0:Seq) ≤ 1/8) hu₀ hu₁
    rw [hfix, compose_zero (by norm_num : (0:ℝ) ≤ 1/8) (hu₀.restrict (by norm_num : (1/8:ℝ) ≤ 1/8+1/8)).1, sub_neg_eq_add,sub_zero] at h
    exact h.trans (mul_le_mul hs₁ hVc (size_nonneg _ _) (by positivity))
  have hR : Function.RightInverse (Shell.realLift v) (Shell.realLift u) := by
    intro x
    have hx := (hid (x:ℂ) (by simp)).2
    rw [eval_neg,sub_neg_eq_add] at hx
    apply Complex.ofReal_injective
    rw [Shell.axis_embedding hur, Shell.axis_embedding hVr, Newton.lift, Newton.lift]
    exact hx
  refine ⟨v,hv,hVr,hVc,?_ ,hR⟩
  have hOpp : unitWave a z = -unitWave (-a) z := by simp [unitWave]
  rw [hOpp,sub_neg_eq_add,show v+unitWave (-a) z = (v+u)-(u-unitWave (-a) z) by abel]
  have hu' := (hu.sub (mem_unitWave (-a) z (1/2))).1.restrict (by norm_num : (1/8:ℝ) ≤ 1/2)
  have H := ((hv.add (hu.restrict (by norm_num : (1/8:ℝ) ≤ 1/2)).1).1.sub hu'.1).2
  refine H.trans ((add_le_add hVw (hu'.2.trans he)).trans ?_)
  calc
    _ = (4*X^2*a)*a+B*m*a := by ring
    _ ≤ (4*X^2*(A*m))*a+B*m*a := by gcongr
    _ = _ := by ring

end KAM.II.Pure

