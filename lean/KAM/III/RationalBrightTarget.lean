import KAM.III.RationalActualCenter
import KAM.III.RationalBandTarget
import KAM.III.RationalNearGeometry
import KAM.III.BrightLayer

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rational_half_scale_div {P U : ℝ} (hP : 0 < P) (hU : 0 < U)
    (h : P^(0.5:ℝ) ≤ 2*U) :
    P/U ≤ 2*P^(0.5:ℝ) := by
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hP.le (0.5:ℝ))
  rw [← Real.rpow_add hP,show (0.5:ℝ)+0.5=1 by norm_num,Real.rpow_one] at H
  apply (div_le_iff₀ hU).2
  nlinarith only [H]

theorem rational_bright_target_factors {u v : Seq} {P C T M N A w x : ℝ} {U : ℕ}
    {F : ℝ → ℝ} (J : Flow.EndpointJets u v U P C)
    (B : Bright.Layer P U T (Flow.liftJet v 2) F M N)
    (hP : 1 ≤ P) (hU : 0 < (U:ℝ)) (hU₀ : P^(0.5:ℝ) ≤ 2*U)
    (hU₁ : (U:ℝ) ≤ P^(0.5:ℝ)) (hT : T=P^(0.5-A+w)) (hw : w ≤ A)
    {I : Cells.Arc U} (hI : I∈B.arcs) (hx : x∈Bright.haloSet P I) :
    let k := Flow.liftJet v 2 x/Flow.liftJet v 1 x
    k ≠ 0 ∧ P/U/|k| ≤ 4*P^(A-w) ∧ |k| *((U:ℝ)/P) ≤ 20 ∧
      P^(-A+w)/4 ≤ |k| *((U:ℝ)/P) := by
  let k := Flow.liftJet v 2 x/Flow.liftJet v 1 x
  have hp := zero_lt_one.trans_le hP
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hk := B.collar_abs hT₀.le hI hx
  have hψ : 0 < Flow.liftJet v 1 x := (by norm_num : (0:ℝ)<1/2).trans_le (J.psi x).1
  have hkl : T/2 ≤ |k| := by
    rw [show |k|=|Flow.liftJet v 2 x|/(Flow.liftJet v 1 x) by rw [abs_div,abs_of_pos hψ]]
    exact div_le_div₀ (by positivity) hk.1 hψ (J.psi x).2
  have hkh : |k| ≤ 20*T := by
    rw [show |k|=|Flow.liftJet v 2 x|/(Flow.liftJet v 1 x) by rw [abs_div,abs_of_pos hψ]]
    exact (div_le_div₀ (by positivity) hk.2 (by norm_num) (J.psi x).1).trans_eq (by ring)
  have hk₀ : 0 < |k| := (div_pos hT₀ (by norm_num)).trans_le hkl
  have hPU := rational_half_scale_div hp hU hU₀
  have hScale : P/U/|k| ≤ 4*P^(A-w) := by
    refine (div_le_div₀ (by positivity) hPU (div_pos hT₀ (by norm_num)) hkl).trans_eq ?_
    rw [hT,show 2*P^(0.5:ℝ)/(P^(0.5-A+w)/2)=4*(P^(0.5:ℝ)/P^(0.5-A+w)) by ring,
      ← Real.rpow_sub hp,show (0.5:ℝ)-(0.5-A+w)=A-w by ring]
  have hUP : (U:ℝ)/P ≤ P^(-(0.5:ℝ)) := calc
    _ ≤ P^(0.5:ℝ)/P := div_le_div_of_nonneg_right hU₁ hp.le
    _ = _ := by
      have h := Real.rpow_sub hp (0.5:ℝ) 1
      rw [Real.rpow_one,show (0.5:ℝ)-1= -0.5 by norm_num] at h
      exact h.symm
  have hu' : |k| *((U:ℝ)/P) ≤ 20 := by
    refine (mul_le_mul hkh hUP (by positivity) (by positivity)).trans ?_
    rw [hT,mul_assoc,← Real.rpow_add hp,show 0.5-A+w+ -0.5 = -A+w by ring]
    exact (mul_le_mul_of_nonneg_left (pow_order hP (show -A+w≤0 by linarith)) (by norm_num)).trans_eq
      (by rw [Real.rpow_zero,mul_one])
  have hInv : P^(-A+w)/4 ≤ |k| *((U:ℝ)/P) := by
    have H := (inv_anti₀ (show 0 < P/U/|k| by positivity) hScale)
    have he : (4*P^(A-w))⁻¹ = P^(-A+w)/4 := by
      rw [show -A+w=-(A-w) by ring,Real.rpow_neg hp.le]
      ring
    rw [he] at H
    exact H.trans_eq (by field_simp [hp.ne',hU.ne',abs_pos.mp hk₀])
  exact ⟨abs_pos.mp hk₀,hScale,hu',hInv⟩

end KAM.III
