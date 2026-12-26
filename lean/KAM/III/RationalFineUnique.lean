import KAM.III.LedgerRationalGap

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rationalLabel_inj_of_pos (ν : ℕ) (hν : 0 < ν) :
    Function.Injective (rationalLabel ν) := by
  intro j k h
  unfold rationalLabel at h
  have hn : (ν:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hν.ne'
  apply Int.cast_injective (α:=ℚ)
  rw [← div_mul_cancel₀ (j:ℚ) hn,← div_mul_cancel₀ (k:ℚ) hn,h]

theorem rational_fine_patch_unique {u v : Seq} {P U C G W X x y z a b : ℝ} {ν : ℕ}
    (J : Flow.EndpointJets u v U P C) (hP : 1 ≤ P) (hU : 0 < U) (hν : 0 < ν)
    (hW : 0 < W) (hDom : 16*C^2*P^(0.0484:ℝ) ≤ W)
    (hG : 0 < G) (hScale : P^(-a+b)/G ≤ U*W/(4*C*P))
    (ha : a ≤ 0.01458) (hb : b ≤ 0.00958) (hLate : 2*G < P^(0.00059:ℝ))
    {j k : ℤ} (hj : rationalShift P U ν j∈Icc y z) (hk : rationalShift P U ν k∈Icc y z)
    (hDj : ((rationalLabel ν j).den:ℝ) ≤ P^(b+0.00012))
    (hDk : ((rationalLabel ν k).den:ℝ) ≤ P^(b+0.00012))
    (hArc : (∀ t ∈ Icc y z, W/C ≤ Flow.liftJet v 2 (x+t)) ∨
      (∀ t ∈ Icc y z, Flow.liftJet v 2 (x+t) ≤ -(W/C)))
    (hsj : |fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1)
      U ν ((ν:ℝ)/U) X x (rationalShift P U ν j)| ≤ P^(-(0.025:ℝ)))
    (hsk : |fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1)
      U ν ((ν:ℝ)/U) X x (rationalShift P U ν k)| ≤ P^(-(0.025:ℝ))) :
    j=k := by
  let D := fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1) U ν ((ν:ℝ)/U) X x
  have hp := zero_lt_one.trans_le hP
  have hc := zero_lt_one.trans_le J.positive
  have hn : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have lower {i l : ℤ} (hi : rationalShift P U ν i∈Icc y z)
      (hl : rationalShift P U ν l∈Icc y z) (hil : i ≤ l) :
      (U*W/(4*C*P))*|((rationalLabel ν l):ℝ)-((rationalLabel ν i):ℝ)| ≤
        |D (rationalShift P U ν l)-D (rationalShift P U ν i)| := by
    have hMon := (rationalShift_order (U:=U) hp ν).monotone hil
    have hSub := Icc_subset_Icc hi.1 hl.2
    have H := J.fast_slope_shift_lower hU hn hW hMon hDom (τ:=(ν:ℝ)/U) (X:=X)
      (hArc.imp (fun h t ht => h t (hSub ht)) (fun h t ht => h t (hSub ht)))
    rw [rationalShift_difference] at H
    simp only [rationalLabel,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,← sub_div,
      abs_div,abs_of_pos hn,abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hil))]
    refine le_trans (le_of_eq ?_) H
    field_simp [hp.ne',hc.ne',hn.ne']
  have H : (U*W/(4*C*P))*|((rationalLabel ν j):ℝ)-((rationalLabel ν k):ℝ)| ≤
      |D (rationalShift P U ν j)-D (rationalShift P U ν k)| := by
    rcases le_total j k with h|h
    · simpa only [abs_sub_comm] using lower hj hk h
    · exact lower hk hj h
  by_contra hne
  have hgap := rational_fine_gap hP hG ha hb hDj hDk
    (fun h => hne (rationalLabel_inj_of_pos ν hν h)) hScale hLate
  have hsum := (abs_sub (D (rationalShift P U ν j)) (D (rationalShift P U ν k))).trans (add_le_add hsj hsk)
  linarith only [hgap,H,hsum]

end KAM.III
