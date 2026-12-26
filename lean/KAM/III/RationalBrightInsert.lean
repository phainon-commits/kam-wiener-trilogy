import KAM.III.RationalNearCosts
import KAM.III.RationalBrightFineTotal
import KAM.III.RationalCorrectionData
import KAM.III.RationalPartErrors

noncomputable section
namespace KAM.III
open Classical Finset Set MeasureTheory KAM.I.Strip KAM.II

theorem rational_bright_insert {P U L ν : ℕ} {ω t ell w C T K M R Kχ G : ℝ}
    {u v Jt Jd : Seq} {A : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (actual : Cells.Actual U ω P t C u v Jt Jd)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (budget : RationalFineBudget P C R)
    (hP : 1 < (P:ℝ)) (hU' : (P:ℝ)^(0.4950501:ℝ) ≤ U) (hU₂ : (U:ℝ)^2 ≤ P)
    (hT : T=(P:ℝ)^(0.5-rationalA+w)) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hN : 8*R ≤ (P:ℝ)^(0.437:ℝ)) (hLarge : 32*C < (P:ℝ)^(0.0194:ℝ))
    (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    (hJet : Flow.jetCost ≤ (P:ℝ)^(0.2049:ℝ))
    (i : Fin 8) (cls : ℤ → Fin 8) (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958)
    (hG : 0 ≤ G)
    (hGroups : ((rationalPlanGroups P U (slowLag P ell i) T R w).card:ℝ) ≤ G*(1+Real.log P)^2)
    (hKχ : 0 ≤ Kχ) (hχB : ∀ x, |rationalCutoff x| ≤ 1) (hχD : ∀ x, |deriv rationalCutoff x| ≤ Kχ)
    (hv : Continuous (value v)) :
    let a := Bright.normalizedWeight U A
    let Jc := Cells.plan (U:=U) P (id : Cells.Arc U → Cells.Arc U) cls i
    (∑ b ∈ Cells.layout P U bright.arcs, ‖∫ z in (0:ℝ)..1,
      (rationalChunkKernel (Jc b) a (Flow.liftJet u 0) v Jt Jd L P ν R w z-
        rationalFinalKernel (Jc b) a u v Jd P ν L R w T ell i z)‖) ≤
      (rationalEarlyCost C R K Kχ+rationalFineCost C K Kχ G budget.N budget.M)*
        (P:ℝ)^(-w-0.00012) := by
  let J := actual.data.jets
  let D := Flow.jetCost*U^3*High.gamma P t
  let E := rationalEarlyCost C R K Kχ
  let G₀ := rationalFineCost C K Kχ G budget.N budget.M
  let V := Cells.layout P U bright.arcs
  let a := Bright.normalizedWeight U A
  let Jc := Cells.plan (U:=U) P (id : Cells.Arc U → Cells.Arc U) cls i
  let raw (B : Seq) b := rationalChunkKernel (Jc b) a (Flow.liftJet u 0) v B Jd L P ν R w
  let mask (B : Seq) (η : ℝ) b := rationalMaskedChunk (Jc b) a u v B Jd L P ν R w rationalCutoff (fun _ => η)
  let last b := rationalFinalKernel (Jc b) a u v Jd P ν L R w T ell i
  let η₁ := (P:ℝ)^(-(0.19:ℝ))
  let η₂ := (P:ℝ)^(-(0.27:ℝ))
  let q := (P:ℝ)^(-w-0.034)
  let B := (2+rationalJetCost C*(2+2*R))*rationalIBPCost 1 Kχ+4*K
  let c₁ := (6*R+1)*K*(B+16*‖mode 1‖)
  let c₂ := K*(Packet.unitSlope*(2+6*R))
  let c₃ := (6*R+1)*K*(B+2*(‖mode 1‖*(2*Flow.jetCost)))
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hL : (L:ℝ) ≤ lStar P := by
    rw [scale.size,lStar,kStar,← Real.rpow_add hp]
    exact pow_order hP.le scale.upper
  have ht₀ := actual.small.1.le
  have hDirect : ((L:ℝ)/U)*(2*D) ≤ (2*Flow.jetCost)*(P:ℝ)^(0.011:ℝ) := by
    have H := direct_fast_phase_deriv_budget hP.le hU hU₂ (Nat.cast_nonneg L) hL
      Flow.jetCost_pos.le ht₀ actual.small.2
    simpa only [D,mul_assoc] using H
  obtain ⟨ht,hd,htc,hdc,htB,hdB,hdG⟩ :=
    rational_actual_correction_data actual hP.le scale.mesh hU₂ hJet
  have hF : Continuous (Flow.liftJet u 0) :=
    continuous_iff_continuousAt.mpr fun x => (actual.data.slow x).continuousAt
  have htc₀ : Continuous (value Jt) := continuous_iff_continuousAt.mpr fun x => (ht x).continuousAt
  have hdc₀ : Continuous (value Jd) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hz₀ : value (0:Seq)=fun _ => 0 := by funext x; simp [value,eval]
  have hz : Continuous (value (0:Seq)) := hz₀.symm ▸ continuous_const
  have hzd (x : ℝ) : HasDerivAt (value (0:Seq)) 0 x := by rw [hz₀]; exact hasDerivAt_const x _
  have ha : Continuous a := bright.regular.cont.comp (continuous_id.div_const _)
  have haB : ∀ x, |a x| ≤ 1 := fun x => bright.regular.bound (x/U)
  have hraw {B : Seq} (hB : Continuous (value B)) b (_ : b∈V) :
      IntervalIntegrable (raw B b) volume 0 1 :=
    (rational_chunk_field (Jc b) L P ν R w scale.mesh ha haB hF hv hB hdc₀).integrate _ _
  have hmask {B : Seq} (hB : Continuous (value B)) η b (_ : b∈V) :
      IntervalIntegrable (mask B η b) volume 0 1 :=
    (rational_masked_chunk_field J (Jc b) scale.mesh (fun _ => η) ha haB hF hv hB hdc₀ hχB).integrate _ _
  have hlast b (_ : b∈V) : IntervalIntegrable (last b) volume 0 1 :=
    (rational_final_kernel_field (Jc b) i J scale.mesh ha haB hF hv hdc₀ hχB).integrate _ _
  have H₁ := rational_bright_initial_insert scale J bright i cls hK hR hKχ hP hν hU' hN
    actual.data.slow ht hd htc hdc htB hdB hχB hχD
  have H₂ := rational_bright_transport scale J bright i cls hK hR hP hν hT hDom hLarge
    hF hv htc₀ hdc₀ actual.transmitted hχB
  have H₃ := rational_bright_initial_insert (Jt:=0) (gt:=fun _ => 0) scale J bright i cls hK hR hKχ hP hν hU' hN
    actual.data.slow hzd hd continuous_const hdc (fun _ => by rw [abs_zero]; positivity) hdB hχB hχD
  have H₃' : (∑ b∈V, ‖∫ z in (0:ℝ)..1, (mask 0 η₁ b z-raw 0 b z)‖) ≤ c₁*q := by
    refine le_trans (le_of_eq (sum_congr rfl (fun b hb => ?_))) H₃
    rw [intervalIntegral.integral_sub (hmask hz η₁ b hb) (hraw hz b hb),
      intervalIntegral.integral_sub (hraw hz b hb) (hmask hz η₁ b hb),norm_sub_rev]
  have H₄ := rational_bright_direct_insert scale J bright i cls hK hR hKχ hP hν hU' hN
    actual.data.slow hd hdc hdG (mul_nonneg (by norm_num) Flow.jetCost_pos.le) hDirect hχB hχD
  have H₅ := rational_bright_fine_total scale J budget bright hU' hR hK hT hDom i cls hP hν hε
    hG hGroups hKχ hχB hχD actual.data.slow hv hd hdc hdG ht₀ actual.small.2
  have h12 := rational_integral_chunk_error_step V (raw Jt) (mask Jt η₁) (mask 0 η₁)
    (c₁*q) (c₂*q) (hraw htc₀) (hmask htc₀ η₁) (hmask hz η₁) H₁ H₂
  have h123 := rational_integral_chunk_error_step V (raw Jt) (mask 0 η₁) (raw 0)
    (c₁*q+c₂*q) (c₁*q) (hraw htc₀) (hmask hz η₁) (hraw hz) h12 H₃'
  have h1234 := rational_integral_chunk_error_step V (raw Jt) (raw 0) (mask 0 η₂)
    (c₁*q+c₂*q+c₁*q) (c₃*q) (hraw htc₀) (hraw hz) (hmask hz η₂) h123 H₄
  refine (rational_integral_chunk_error_step V (raw Jt) (mask 0 η₂) last
    (c₁*q+c₂*q+c₁*q+c₃*q) (G₀*(P:ℝ)^(-w-0.00012))
    (hraw htc₀) (hmask hz η₂) hlast h1234 H₅).trans ?_
  have hE : 0 ≤ E := by
    have hC : 0 ≤ C := zero_le_one.trans J.positive
    have hRc := rationalJetCost_nonneg hC
    have hJet₀ := Flow.jetCost_pos.le
    unfold E rationalEarlyCost rationalIBPCost Packet.unitSlope
    positivity
  have H := mul_le_mul_of_nonneg_left (pow_order hP.le (show -w-0.034 ≤ -w-0.00012 by linarith)) hE
  calc
    _ = E*q+G₀*(P:ℝ)^(-w-0.00012) := by dsimp [E,c₁,c₂,c₃,rationalEarlyCost,B]; ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add_left H _

end KAM.III
