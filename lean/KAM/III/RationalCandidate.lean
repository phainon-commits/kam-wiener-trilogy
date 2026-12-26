import KAM.III.RationalShiftDominance
import KAM.III.LedgerRationalNear

noncomputable section
namespace KAM.III
open Set KAM.I KAM.I.Strip

def rationalShift (P U : ℝ) (ν : ℕ) (j : ℤ) : ℝ := (j:ℝ)/P-(ν:ℝ)/U

def rationalLabel (ν : ℕ) (j : ℤ) : ℚ := (j:ℚ)/ν

theorem rationalLabel_den (ν : ℕ) (j : ℤ) : (rationalLabel ν j).den ∣ ν :=
  label_den_dvd_lag rfl

theorem rationalShift_index {P U : ℝ} (hP : P ≠ 0) (ν : ℕ) (j : ℤ) :
    (j:ℝ)=P*(rationalShift P U ν j+(ν:ℝ)/U) := by
  unfold rationalShift
  rw [sub_add_cancel,mul_div_cancel₀ _ hP]

theorem rationalShift_difference (P U : ℝ) (ν : ℕ) (j k : ℤ) :
    rationalShift P U ν j-rationalShift P U ν k=((j:ℝ)-k)/P := by
  unfold rationalShift
  ring

theorem rationalShift_order {P U : ℝ} (hP : 0 < P) (ν : ℕ) : StrictMono (rationalShift P U ν) := by
  intro i j hij
  unfold rationalShift
  exact sub_lt_sub_right (div_lt_div_of_pos_right (by exact_mod_cast hij) hP) _

theorem rational_displacement_exact {P U T : ℝ} (hP : 0 < P) (hU : 0 < U)
    (ν : ℕ) (hν : 0 < ν) (j : ℤ) :
    (U*|rationalShift P U ν j| /(ν:ℝ))*T =
      (U*T/P)*|((rationalLabel ν j:ℚ):ℝ)-P/U| := by
  have hν' : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hR : ((rationalLabel ν j:ℚ):ℝ)=(j:ℝ)/(ν:ℝ) := by simp [rationalLabel]
  have he : rationalShift P U ν j=((ν:ℝ)/P)*((j:ℝ)/(ν:ℝ)-P/U) := by
    unfold rationalShift
    field_simp [hP.ne',hU.ne',hν'.ne']
  rw [hR,he,abs_mul,abs_of_pos (div_pos hν' hP)]
  field_simp [hν'.ne']
namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem preliminary_label_unique {ν : ℕ} {W X x s₀ s₁ η : ℝ}
    (hP : 0 < P) (hU : 0 < U) (hν : 0 < ν) (hW : 0 < W)
    (hDom : 16*C^2*P^(0.0484:ℝ) ≤ W)
    (hArc : (∀ y ∈ Icc s₀ s₁, W/C ≤ Flow.liftJet v 2 (x+y)) ∨
      (∀ y ∈ Icc s₀ s₁, Flow.liftJet v 2 (x+y) ≤ -(W/C)))
    (hGap : 2*η < ((U/(ν:ℝ))*(W/(4*C)))/P)
    {j k : ℤ} (hj : rationalShift P U ν j ∈ Icc s₀ s₁) (hk : rationalShift P U ν k ∈ Icc s₀ s₁)
    (hKeepj : |fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1)
      U ν ((ν:ℝ)/U) X x (rationalShift P U ν j)| ≤ η)
    (hKeepk : |fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1)
      U ν ((ν:ℝ)/U) X x (rationalShift P U ν k)| ≤ η) :
    j=k := by
  let D := fastSlope (Flow.slopeJet u 0) (Flow.liftJet v 0) (Flow.liftJet v 1) U ν ((ν:ℝ)/U) X x
  have hν₀ : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hC : 0 < C := zero_lt_one.trans_le J.positive
  have hOrdered (i k : ℤ) (hi : rationalShift P U ν i ∈ Icc s₀ s₁)
      (hk : rationalShift P U ν k ∈ Icc s₀ s₁) (h : i ≤ k) :
      ((U/(ν:ℝ))*(W/(4*C)))*(|(k:ℝ)-(i:ℝ)|/P) ≤
        |D (rationalShift P U ν k)-D (rationalShift P U ν i)| := by
    have hs := (rationalShift_order (U := U) hP ν).monotone h
    have hsub := Icc_subset_Icc hi.1 hk.2
    have H := J.fast_slope_shift_lower hU hν₀ hW hs hDom (τ := (ν:ℝ)/U) (X := X)
      (hArc.imp (fun H y hy => H y (hsub hy)) (fun H y hy => H y (hsub hy)))
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr h)),← rationalShift_difference P U ν k i]
    exact H
  have hsep : ((U/(ν:ℝ))*(W/(4*C)))*(|(j:ℝ)-(k:ℝ)|/P) ≤
      |D (rationalShift P U ν j)-D (rationalShift P U ν k)| := by
    rcases le_total k j with h|h
    · exact hOrdered k j hk hj h
    · rw [abs_sub_comm (j:ℝ),abs_sub_comm (D (rationalShift P U ν j))]
      exact hOrdered j k hj hk h
  by_contra hne
  have hInt : 1 ≤ |j-k| := by have H := abs_pos.mpr (sub_ne_zero.mpr hne); omega
  have hReal : 1 ≤ |(j:ℝ)-(k:ℝ)| := by exact_mod_cast hInt
  have hSep' := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hReal hP.le)
    (by positivity : 0 ≤ (U/(ν:ℝ))*(W/(4*C)))).trans hsep
  rw [mul_one_div] at hSep'
  have hBound := (abs_sub (D (rationalShift P U ν j)) (D (rationalShift P U ν k))).trans
    (add_le_add hKeepj hKeepk)
  linarith only [hSep'.trans hBound,hGap]

end Flow.EndpointJets
end KAM.III
