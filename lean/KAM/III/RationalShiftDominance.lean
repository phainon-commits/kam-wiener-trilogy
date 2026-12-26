import KAM.III.RationalActualCutoff

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set

theorem rational_secant_one_side {f d : ℝ → ℝ} {x y L : ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (d t) t)
    (h : (∀ t ∈ Icc x y, L ≤ d t) ∨ (∀ t ∈ Icc x y, d t ≤ -L)) :
    L*(y-x) ≤ |f y-f x| := by
  rcases eq_or_lt_of_le hxy with hEq|hLt
  · subst y; simp
  have hc : ContinuousOn f (Icc x y) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope f hLt hc
    (fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(hf c (Ioo_subset_Icc_self hc')).deriv] at he
  have hS : 0 < y-x := sub_pos.mpr hLt
  rw [← (eq_div_iff hS.ne').mp he,abs_mul,abs_of_pos hS]
  refine mul_le_mul_of_nonneg_right ?_ hS.le
  rcases h with h|h
  · exact (h c (Ioo_subset_Icc_self hc')).trans (le_abs_self _)
  · linarith only [h c (Ioo_subset_Icc_self hc'),neg_le_abs (d c)]

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem fast_slope_shift_lower {ν τ X x s t W : ℝ} (hU : 0 < U) (hν : 0 < ν)
    (hW : 0 < W) (hst : s ≤ t) (hDom : 16*C^2*P^(0.0484:ℝ) ≤ W)
    (hArc : (∀ y ∈ Icc s t, W/C ≤ Flow.liftJet v 2 (x+y)) ∨
      (∀ y ∈ Icc s t, Flow.liftJet v 2 (x+y) ≤ -(W/C))) :
    let D := fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1) U ν τ X x
    ((U/ν)*(W/(4*C)))*(t-s) ≤ |D t-D s| := by
  let H := fun y => X+τ+Flow.liftJet v 0 (x+y)
  let Q := fun y => Flow.slopeJet u 1 (H y)*(Flow.liftJet v 1 (x+y))^2
  let R := fun y => Flow.slopeJet u 0 (H y)*Flow.liftJet v 2 (x+y)
  have hC : 0 < C := zero_lt_one.trans_le J.positive
  have hR₀ : 0 ≤ U/ν := div_nonneg hU.le hν.le
  have hQ (y : ℝ) : |Q y| ≤ W/(4*C) := by
    have hb : (Flow.liftJet v 1 (x+y))^2 ≤ (2:ℝ)^2 :=
      pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1/2).trans (J.psi _).1) (J.psi _).2 2
    unfold Q
    rw [abs_mul,abs_of_nonneg (sq_nonneg (Flow.liftJet v 1 (x+y)))]
    refine (mul_le_mul (J.first _) hb (sq_nonneg _) (by
      exact (abs_nonneg (Flow.slopeJet u 1 (H y))).trans (J.first (H y)))).trans ?_
    apply (le_div_iff₀ (by positivity : 0 < 4*C)).2
    nlinarith only [hDom]
  apply rational_secant_one_side (d := fun y => (U/ν)*(Q y+R y)) hst
  · intro y _
    exact fastSlope_hasDeriv_shift (fun q => J.dA 0 q) (fun q => J.dψ 0 q) (fun q => J.dψ 1 q)
  rcases hArc with hArc|hArc
  · left
    intro y hy
    apply mul_le_mul_of_nonneg_left _ hR₀
    have h₁ : W/(2*C) ≤ R y := by
      have H' := mul_le_mul (J.slope (H y)).1 (hArc y hy) (by positivity)
        ((by norm_num : (0:ℝ) ≤ 1/2).trans (J.slope (H y)).1)
      exact (show W/(2*C)=(1/2)*(W/C) by ring).le.trans H'
    have h₂ : W/(2*C)=2*(W/(4*C)) := by ring
    linarith only [h₁,h₂,(abs_le.mp (hQ y)).1]
  · right
    intro y hy
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hR₀
    have h₁ : W/(2*C) ≤ -R y := by
      have H' := mul_le_mul (J.slope (H y)).1 (show W/C ≤ -Flow.liftJet v 2 (x+y) by
        linarith [hArc y hy]) (by positivity) ((by norm_num : (0:ℝ) ≤ 1/2).trans (J.slope (H y)).1)
      rw [mul_neg] at H'
      exact (show W/(2*C)=(1/2)*(W/C) by ring).le.trans H'
    have h₂ : W/(2*C)=2*(W/(4*C)) := by ring
    linarith only [h₁,h₂,(abs_le.mp (hQ y)).2]

end Flow.EndpointJets
end KAM.III
