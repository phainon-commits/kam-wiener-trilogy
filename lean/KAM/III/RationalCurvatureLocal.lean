import KAM.III.RationalLogSize

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem logCurvature_global_bound (x : ℝ) :
    |logCurvature u x| ≤ 2*C*P^(0.0484:ℝ) := by
  have hp : 0 < physicalSlope u x := (show (0:ℝ)<1/2 by norm_num).trans_le (J.slope x).1
  have h₀ : 1/2 ≤ physicalSlope u x := (J.slope x).1
  have h₁ := J.first x
  rw [Flow.slope_jet_one] at h₁
  unfold logCurvature
  rw [abs_div,abs_of_pos hp]
  exact (div_le_div₀ ((abs_nonneg _).trans h₁) h₁ (by norm_num) h₀).trans_eq (by ring)

theorem logCurvature_lipschitz (hP : 1 ≤ P) (x y : ℝ) :
    |logCurvature u y-logCurvature u x| ≤ (2*C+4*C^2)*P^(0.14:ℝ)*|y-x| := by
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  have h₀ (z : ℝ) : 0 < Flow.slopeJet u 0 z :=
    (show (0:ℝ)<1/2 by norm_num).trans_le (J.slope z).1
  have hd (z : ℝ) : HasDerivAt (logCurvature u)
      ((Flow.slopeJet u 2 z*Flow.slopeJet u 0 z-(Flow.slopeJet u 1 z)^2)/(Flow.slopeJet u 0 z)^2) z := by
    have H := (J.dA 1 z).div (J.dA 0 z) (h₀ z).ne'
    change HasDerivAt (fun y => Flow.slopeJet u 1 y/Flow.slopeJet u 0 y)
      ((Flow.slopeJet u 2 z*Flow.slopeJet u 0 z-Flow.slopeJet u 1 z*Flow.slopeJet u 1 z)/(Flow.slopeJet u 0 z)^2) z at H
    unfold logCurvature
    simpa only [Flow.slope_jet_one,Flow.slope_jet_zero,pow_two] using H
  refine rational_lipschitz_of_deriv hd ?_ x y
  exact rational_logRatio_deriv_bound hP hC (by norm_num) (fun z => (J.slope z).1)
    J.first (fun z => by simpa only [pow_zero,mul_one] using J.rest 0 (by norm_num) z)

theorem chord_log_near (hP : 1 ≤ P) {x y δ : ℝ} (hδ : 0 < δ) :
    |chordLog u δ x-logCurvature u y| ≤
      (2*C+4*C^2)*P^(0.14:ℝ)*(|x-y|+δ) := by
  refine rational_chord_to_point hδ (fun z _ => J.log_slope_deriv z) ?_
  intro z hz
  refine (J.logCurvature_lipschitz hP y z).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by have := J.positive; positivity)
  have H := abs_sub_le z x y
  rw [abs_of_nonneg (sub_nonneg.mpr hz.1)] at H
  linarith only [H,hz.2]

theorem fast_chord_argument_small {x δ t s : ℝ} (hδ : 0 < δ)
    (hSize : δ*(2*C*P^(0.0484:ℝ))+(2*C*P^(0.495:ℝ))*|s| ≤ 1) :
    let B := -(Real.log (Flow.liftJet v 1 (t+s))-Real.log (Flow.liftJet v 1 t))/δ
    |δ*(chordLog u δ x-B)| ≤ 1 := by
  have hSa : |logSlope u (x+δ)-logSlope u x| ≤ (2*C*P^(0.0484:ℝ))*δ := by
    have H := rational_lipschitz_of_deriv J.log_slope_deriv J.logCurvature_global_bound x (x+δ)
    rwa [add_sub_cancel_left,abs_of_pos hδ] at H
  have hSb : |Real.log (Flow.liftJet v 1 (t+s))-Real.log (Flow.liftJet v 1 t)| ≤ 2*C*P^(0.495:ℝ)*|s| := by
    have hD (y : ℝ) : |Flow.liftJet v 2 y/Flow.liftJet v 1 y| ≤ 2*C*P^(0.495:ℝ) := by
      have hp : 0 < Flow.liftJet v 1 y := (show (0:ℝ)<1/2 by norm_num).trans_le (J.psi y).1
      rw [abs_div,abs_of_pos hp]
      exact (div_le_div₀ ((abs_nonneg _).trans (J.sharp y)) (J.sharp y)
        (by norm_num) (J.psi y).1).trans_eq (by ring)
    have H := rational_lipschitz_of_deriv J.log_fast_slope_hasDeriv hD t (t+s)
    rwa [add_sub_cancel_left] at H
  dsimp only
  rw [show δ*(chordLog u δ x- -(Real.log (Flow.liftJet v 1 (t+s))-Real.log (Flow.liftJet v 1 t))/δ) =
    (logSlope u (x+δ)-logSlope u x)+(Real.log (Flow.liftJet v 1 (t+s))-Real.log (Flow.liftJet v 1 t)) by
      unfold chordLog
      field_simp [hδ.ne']; ring]
  exact ((abs_add_le _ _).trans (add_le_add hSa hSb)).trans (by rwa [mul_comm _ δ])

theorem slope_derivative_from_chord {x δ t B σ d₀ d₁ d₂ : ℝ}
    (hP : 1 ≤ P) (hδ : 0 < δ) (ht : t ∈ Icc x (x+δ))
    (hB : |B| ≤ d₀*P^σ) (hHit : |chordLog u δ x-B| ≤ d₁*P^σ)
    (hδ' : (2*C+4*C^2)*P^(0.14:ℝ)*(2*δ) ≤ d₂*P^σ) :
    |Flow.slopeJet u 1 t| ≤ 2*(d₀+d₁+d₂)*P^σ := by
  have hT : |x-t| ≤ δ := by rw [abs_sub_comm x t,abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
  have H₀ := (J.chord_log_near hP hδ (y := t)).trans
    ((mul_le_mul_of_nonneg_left (by linarith only [hT]) (by have := J.positive; positivity)).trans hδ')
  have hAbs : |logCurvature u t| ≤ (d₀+d₁+d₂)*P^σ := by
    have H := abs_sub_le (logCurvature u t) (chordLog u δ x) 0
    have H' := abs_sub_le (chordLog u δ x) B 0
    simp only [sub_zero] at H
    rw [abs_sub_comm (logCurvature u t)] at H
    simp only [sub_zero] at H'
    linarith only [H,H',H₀,hHit,hB]
  have hA : 0 < physicalSlope u t := (show (0:ℝ)<1/2 by norm_num).trans_le (J.slope t).1
  have he : Flow.slopeJet u 1 t=physicalSlope u t*logCurvature u t := by
    rw [Flow.slope_jet_one]
    unfold logCurvature
    field_simp [hA.ne']
  rw [he,abs_mul,abs_of_pos hA]
  have H := mul_le_mul (J.slope t).2 hAbs (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  exact H.trans_eq (by ring)

end Flow.EndpointJets
end KAM.III