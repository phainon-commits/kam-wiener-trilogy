import KAM.III.RationalBrightSecond
import KAM.III.RationalTransportPlan
import KAM.III.LedgerRationalGap

noncomputable section
namespace KAM.III
open KAM.I.Strip Set Finset MeasureTheory

theorem rational_bright_transport {P U L ν : ℕ} {ell w C K M T R : ℝ}
    {u v Jt Jd : Seq} {A : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (i : Fin 8) (cls : ℤ → Fin 8) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hP : 1 < (P:ℝ)) (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hT : T=(P:ℝ)^(0.5-rationalA+w)) (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    (hLarge : 32*C < (P:ℝ)^(0.0194:ℝ))
    (hF : Continuous (Flow.liftJet u 0)) (hv : Continuous (value v))
    (ht : Continuous (value Jt)) (hd : Continuous (value Jd))
    (tr : Flow.Transmission U P Jt)
    (hχ : ∀ t, |rationalCutoff t| ≤ 1) :
    let S := Cells.layout P U bright.arcs
    let Jc := Cells.plan P id cls i
    let a := Bright.normalizedWeight U A
    let G B b := rationalMaskedChunk (Jc b) a u v B Jd L P ν R w rationalCutoff
      (fun _ => (P:ℝ)^(-(0.19:ℝ)))
    (∑ b ∈ S, ‖∫ z in (0:ℝ)..1, (G Jt b z-G (0:Seq) b z)‖) ≤
      K*(KAM.II.Packet.unitSlope*(2+6*R))*(P:ℝ)^(-w-0.034) := by
  let p := (P:ℝ)
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hν₀ : 0 < ν := (mem_Ico.mp hν).1
  have hνEq := rationalLagExp_eq hP hν₀
  have hL : 0 < (L:ℝ) := by rw [scale.size]; positivity
  have hL₀ : p^(1.505-b₀) ≤ L := by rw [scale.size]; exact pow_order hP.le scale.lower
  have hL₁ : (L:ℝ) ≤ lStar p := by rw [scale.size,lStar,kStar,← Real.rpow_add hp]; exact pow_order hP.le scale.upper
  have hε := (carrierSlack_exponents hP hL₀ hL₁).2.1
  have hε' : max 0 (alpha-ell) ≤ 0.00958 := by
    simpa only [carrierSlack,scale.size,logPower_rpow hP] using hε
  have hμ := rationalLagExp_in_slowLag hP i hε' hν
  have hNear := rational_layout_near hP.le hU scale.mesh_lo scale.mesh_hi hν₀ hνEq hμ.1 hR scale.top
  have hC : 0 < C := zero_lt_one.trans_le J.positive
  have hGap := rational_first_gap hP.le hU scale.mesh_lo hC hνEq hT rationalA_range.2 scale.start hμ.2 hLarge
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hHalo (I : Cells.Arc U) {x : ℝ} (hx : x∈Icc I.left I.right) : x∈Bright.haloSet p I := by
    have h₀ : 0 ≤ Bright.arcHalo p U := by unfold Bright.arcHalo Cells.step; positivity
    exact ⟨(sub_le_self _ h₀).trans hx.1,hx.2.trans (le_add_of_nonneg_right h₀)⟩
  have hArc (I : Cells.Arc U) (hI : I ∈ bright.arcs) :
      (∀ x ∈ Icc I.left I.right, T/C ≤ Flow.liftJet v 2 x) ∨
        (∀ x ∈ Icc I.left I.right, Flow.liftJet v 2 x ≤ -(T/C)) := by
    have h₁ : T/C ≤ T := div_le_self hT₀.le J.positive
    obtain ⟨σ,hσ,hs⟩ := bright.collar I hI
    rcases hσ with rfl|rfl
    · exact .inl (fun x hx => h₁.trans (by simpa only [one_mul] using (hs x (hHalo I hx)).1))
    · exact .inr (fun x hx => by have H := (hs x (hHalo I hx)).1; rw [neg_one_mul] at H; linarith)
  have hη : 0 < p^(-(0.19:ℝ)) := Real.rpow_pos_of_pos hp _
  have hE : 0 ≤ (2+6*R)*p^(-(0.06:ℝ)) := mul_nonneg (by linarith) (Real.rpow_nonneg hp.le _)
  have H := rational_transport_integrated (ν:=ν) (η:=p^(-(0.19:ℝ))) (L:=(L:ℝ))
    (E:=(2+6*R)*p^(-(0.06:ℝ))) (W:=T) (C:=R) (w:=w)
    J bright.arcs id cls i hp scale.mesh hν₀ hT₀ hη hE
    hDom hGap (bright.regular.cont.comp (continuous_id.div_const _))
    (fun z => bright.regular.bound (z/U)) hF hv ht hd hχ hArc
    (fun z _ j hj n => by
      have H := rational_actual_transmission_phase (s:=Cells.shift P U ν j) (z:=z)
        tr n hP.le scale.mesh scale.mesh_lo hL.le hL₁ (show 0 ≤ 2*R by positivity)
        hνEq hμ.2 scale.start (hNear.2 j hj)
      simpa only [p,show 2+3*(2*R)=2+6*R by ring] using H)
  refine H.trans ?_
  have hc : 0 ≤ KAM.II.Packet.unitSlope*(2+6*R) := by
    unfold KAM.II.Packet.unitSlope
    positivity
  calc
    _ ≤ K*(p^(0.00193:ℝ))*(KAM.II.Packet.unitSlope*((2+6*R)*p^(-(0.06:ℝ)))) :=
      mul_le_mul_of_nonneg_right bright.count (by unfold KAM.II.Packet.unitSlope; positivity)
    _ = K*(KAM.II.Packet.unitSlope*(2+6*R))*p^(-(0.05807:ℝ)) := by
      rw [show K*p^(0.00193:ℝ)*(KAM.II.Packet.unitSlope*((2+6*R)*p^(-(0.06:ℝ)))) =
        K*(KAM.II.Packet.unitSlope*(2+6*R))*(p^(0.00193:ℝ)*p^(-(0.06:ℝ))) by ring,
        ← Real.rpow_add hp,show (0.00193:ℝ)+ -0.06= -0.05807 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP.le (by linarith [scale.top])) (mul_nonneg hK hc)

end KAM.III
