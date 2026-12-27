import KAM.Supplement.BandExponent
import KAM.III.LatticeInverse

/-! Uniform power margin in the two-inversion and freezing remainders. -/
noncomputable section
namespace KAM.Supplement
open KAM.III

theorem band_response_rates {P Q M W V E J S c m w v e j s : ℝ}
    (hp : 0 < P) (hp₁ : 1 ≤ P) (hQ₀ : 0 ≤ Q) (hQ : Q ≤ 2*P^(1.72:ℝ))
    (hc : 0 < c) (hM₀ : 0 ≤ M) (hW₀ : 0 ≤ W) (hV₀ : 0 ≤ V)
    (hE₀ : 0 ≤ E) (hJ₀ : 0 ≤ J) (hS₀ : 0 ≤ S)
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hj : 0 ≤ j) (hs : 0 ≤ s)
    (hM : M ≤ m*bandScale P) (hW : W ≤ w*bandScale P)
    (hV : V ≤ v*bandScale P*P^(-0.497:ℝ)) (hE : E ≤ e*P^(-1:ℝ))
    (hJ : J ≤ j*Q) (hS : S ≤ s*P) :
    Q*(76200000*J^4*M^2*S+
      (6*(4*Lattice.offCost c*P*J*W+10*J^2*E*W+
        10*J*(4*Lattice.offCost c*P*M+J*V))+8*J^2*E*W)) ≤
      (32*(76200000*j^4*m^2*s)+
        4*(24*Lattice.offCost c*j*w+240*Lattice.offCost c*j*m)+
        8*(68*j^2*e*w)+8*(60*j^2*v))*P^(-0.2276:ℝ) := by
  have hΓ : 0 ≤ bandScale P := by rw [band_scale_eq hp]; positivity
  have hO := (Lattice.offCost_pos hc).le
  have hF := band_freeze_power hp hQ₀ hQ
  have hO₁ := band_off_power hp hQ₀ hQ
  have hL := band_late_power hp hQ₀ hQ
  have hR := (mul_le_mul_of_nonneg_right (band_amplitude_power hp hQ₀ hQ)
    (Real.rpow_pos_of_pos hp (-1:ℝ)).le).trans_eq (show
      8*P^(0.2462:ℝ)*P^(-1:ℝ) = 8*P^(-0.7538:ℝ) by
      rw [mul_assoc,← Real.rpow_add hp]; norm_num)
  have hO₂ := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (-0.4738:ℝ) ≤ -0.2276)
  have hL₁ := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (-0.2508:ℝ) ≤ -0.2276)
  have hR₁ := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (-0.7538:ℝ) ≤ -0.2276)
  calc
    _ ≤ Q*(76200000*(j*Q)^4*(m*bandScale P)^2*(s*P)+
        (6*(4*Lattice.offCost c*P*(j*Q)*(w*bandScale P)+
          10*(j*Q)^2*(e*P^(-1:ℝ))*(w*bandScale P)+
          10*(j*Q)*(4*Lattice.offCost c*P*(m*bandScale P)+(j*Q)*(v*bandScale P*P^(-0.497:ℝ))))+
          8*(j*Q)^2*(e*P^(-1:ℝ))*(w*bandScale P))) := by gcongr
    _ = (76200000*j^4*m^2*s)*(Q^5*P*(bandScale P)^2)+
        (24*Lattice.offCost c*j*w+240*Lattice.offCost c*j*m)*(Q^2*P*bandScale P)+
        (68*j^2*e*w)*(Q^3*bandScale P*P^(-1:ℝ))+
        (60*j^2*v)*(Q^3*bandScale P*P^(-0.497:ℝ)) := by ring
    _ ≤ (76200000*j^4*m^2*s)*(32*P^(-0.2276:ℝ))+
        (24*Lattice.offCost c*j*w+240*Lattice.offCost c*j*m)*(4*P^(-0.2276:ℝ))+
        (68*j^2*e*w)*(8*P^(-0.2276:ℝ))+(60*j^2*v)*(8*P^(-0.2276:ℝ)) := by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hF (by positivity))
        (mul_le_mul_of_nonneg_left (hO₁.trans (mul_le_mul_of_nonneg_left hO₂ (by norm_num)))
          (by positivity)))
        (mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left hR₁ (by norm_num)))
          (by positivity)))
        (mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left hL₁ (by norm_num)))
          (by positivity))
    _ = _ := by ring

end KAM.Supplement
