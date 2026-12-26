import KAM.III.RationalCurvatureLocal
import KAM.III.LedgerRationalGap

noncomputable section
namespace KAM.III
open Set KAM.I KAM.I.Strip

theorem rational_patch_spread {f f' : ℝ → ℝ} {P g M a b x y : ℝ}
    (hP : 1 ≤ P) (hM : 0 ≤ M) (hg : 0.091 ≤ g) (hwidth : b-a ≤ P^(-g))
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hD : ∀ t ∈ Icc a b, |f' t| ≤ M*P^(0.059:ℝ))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hHit : |f x| ≤ 2*P^(-(0.27:ℝ))) :
    |f y| ≤ (2+M)*P^(-(0.032:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  have hS : Icc (min x y) (max x y) ⊆ Icc a b :=
    Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  have H := rational_jet_secant (x := x) (y := y) hf (fun t ht => hD t (hS ht))
  have hXY : |y-x| ≤ P^(-g) := by
    have Hb : |y-x| ≤ b-a := abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩
    exact Hb.trans hwidth
  have H₀ : |f y-f x| ≤ M*P^(-(0.032:ℝ)) := by
    refine H.trans ((mul_le_mul_of_nonneg_left hXY (by positivity)).trans ?_)
    rw [mul_assoc,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hM
  have H₁ := abs_add_le (f y-f x) (f x)
  rw [sub_add_cancel] at H₁
  have H₂ := mul_le_mul_of_nonneg_left
    (pow_order hP (by norm_num : -(0.27:ℝ) ≤ -0.032)) (by norm_num : (0:ℝ)≤2)
  rw [add_mul]
  linarith

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem fast_curvature_collar {x y W : ℝ} (hP : 1 ≤ P) (hU : 0 < U)
    (hxy : |y-x| ≤ P^(-(0.091:ℝ))/U)
    (hW : 2*C^2*P^(0.4040501:ℝ) ≤ W) :
    |Flow.liftJet v 2 y-Flow.liftJet v 2 x| ≤ W/(2*C) := by
  have hp := zero_lt_one.trans_le hP
  have hC : 0 < C := zero_lt_one.trans_le J.positive
  have H := rational_lipschitz_of_deriv (J.dψ 2) (fun t => by
    simpa only [pow_one] using J.chart 1 (by norm_num) t) x y
  refine H.trans ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans ?_)
  calc
    _ = C*(P^(0.4950501:ℝ)*P^(-(0.091:ℝ))) := by field_simp [hU.ne']; ring
    _ = C*P^(0.4040501:ℝ) := by rw [← Real.rpow_add hp,show (0.4950501:ℝ)+ -0.091=0.4040501 by norm_num]
    _ ≤ _ := (le_div_iff₀ (by positivity : 0 < 2*C)).2 (by nlinarith only [hW])

end Flow.EndpointJets
end KAM.III
