import KAM.III.RationalWeightedKernel
import KAM.III.RationalPartCutoff
import KAM.III.RationalGlobalCost
import KAM.III.RationalSmoothCutoff

noncomputable section
namespace KAM.III
open Set KAM.I.Strip MeasureTheory

theorem rational_first_kernel_error {u v Jt Jd : Seq} {P C : ℝ} {U ν : ℕ}
    (J : Flow.EndpointJets u v U P C) (I : Cells.Arc U) (n : ℤ)
    {L s N μ w β ζ V E K : ℝ} {a : ℝ → ℝ} {A' : ℝ → ℂ}
    (hP : 1 ≤ P) (hU : 0 < (U:ℝ)) (hU₀ : P^(0.5:ℝ) ≤ 2*U)
    (hU₁ : (U:ℝ) ≤ P^(0.5:ℝ)) (hU' : P^(0.4950501:ℝ) ≤ U)
    (hL : 0 < L) (hν : (ν:ℝ)=P^μ) (hμ : 0 ≤ μ) (hμ' : μ ≤ 0.156)
    (hw : 0 ≤ w) (hN : 0 ≤ N) (hLarge : 4*N ≤ P^(0.437:ℝ))
    (hs : (U:ℝ)*|s| ≤ N*P^(-0.437+μ-w)) (hβ : 0 ≤ β)
    (hV₀ : 0 ≤ V) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hχB : ∀ t, |rationalCutoff t| ≤ 1) (hχD : ∀ t, |deriv rationalCutoff t| ≤ K)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (hAmp : let g (z : ℝ) := physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) s n+
                           physicalCorrection Jd L U (z/U) ((ν:ℝ)/U) s n
      let A := rationalAmplitude (rationalWeightProduct a ((U:ℝ)*s)) g
      (∀ z, HasDerivAt A (A' z) z) ∧ Continuous A' ∧ (∀ z, ‖A z‖ ≤ 1) ∧
      (∫ z in (U:ℝ)*I.lo s..(U:ℝ)*I.hi s, ‖A' z‖) ≤ V+E*P^ζ) :
    let M := rationalSlopeMask u v U ν n s (P^(-β)) rationalCutoff
    let K₀ := rationalNearKernel I a (Flow.liftJet u 0) v Jt Jd L ν n s
    let C₅ := rationalJetCost C*(2+N)
    let B := (2+C₅)*rationalIBPCost 1 K+2*V
    ‖∫ z in (0:ℝ)..1, (K₀ z-M z*K₀ z)‖ ≤
      ((B*P^((0.059+β)/5)+2*E*P^ζ)/(P^(-β)*(‖mode 1‖*(L*(ν:ℝ)/U^2))))/(U:ℝ) := by
  dsimp only
  let a₀ := (U:ℝ)*I.lo s
  let b₀ := (U:ℝ)*I.hi s
  let M := rationalSlopeMask u v U ν n s (P^(-β)) rationalCutoff
  have hlen : b₀-a₀ ≤ 1 := by
    by_cases h : I.lo s ≤ min I.right (I.right-s)
    · have hb : I.hi s ≤ I.right := by rw [Cells.Arc.hi,max_eq_right h]; exact min_le_left _ _
      have ha : 0 ≤ I.lo s := I.start.trans (le_max_left _ _)
      have hR : (U:ℝ)*I.right ≤ 1 := by
        have H := mul_le_mul_of_nonneg_left I.last hU.le
        simpa only [Cells.step,one_div,mul_inv_cancel₀ hU.ne'] using H
      dsimp [a₀,b₀]
      linarith only [mul_le_mul_of_nonneg_left hb hU.le,mul_nonneg hU.le ha,hR]
    · simp only [b₀,a₀,Cells.Arc.hi,max_eq_left (le_of_not_ge h),sub_self,zero_le_one]
  have hab : a₀ ≤ b₀ := mul_le_mul_of_nonneg_left (I.lo_le_hi s) hU.le
  have hν₀ : 0 < (ν:ℝ) := by rw [hν]; positivity
  have hEq (z : ℝ) : rationalNearKernel I a (Flow.liftJet u 0) v Jt Jd L ν n s z -
      M z*rationalNearKernel I a (Flow.liftJet u 0) v Jt Jd L ν n s z =
      (1-M z)*rationalNearKernel I a (Flow.liftJet u 0) v Jt Jd L ν n s z := by
    rw [sub_mul,one_mul]
  rw [intervalIntegral.integral_congr (fun z _ => hEq z)]
  rw [rational_kernel_weighted_exact I hU]
  have H := J.global_cutoff_arc (X := (n:ℝ)/U) (β := β) hP hU hU₀ hU₁ hU' hL hν rfl
    hμ hμ' hw hN hLarge hs hab zero_le_one hK rationalCutoff_hasDeriv
    rationalCutoff_deriv_continuous hχB hχD (fun _ => rationalCutoff_one) (fun _ => rationalCutoff_zero)
    hslow hAmp.1 hAmp.2.1 (fun z _ => hAmp.2.2.1 z)
  apply div_le_div_of_nonneg_right _ hU.le
  dsimp only at H
  simp only [M,rationalSlopeMask,signedWave]
  simp only [Complex.ofReal_sub,Complex.ofReal_one] at H
  exact H.trans (rational_global_cost hP
    (mul_nonneg (rationalJetCost_nonneg (zero_le_one.trans J.positive)) (by positivity))
    hK hV₀ hE hβ hlen (by positivity) hAmp.2.2.2)
end KAM.III
