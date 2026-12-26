import KAM.III.ProfileRetainedScore
import KAM.III.ProfileHighRealization

/-! Converting retained coefficient control into the paid physical lower test. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Finset
open Wiener (X proj)

theorem retained_column_score {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j : ℕ) {N : ℕ} (reg : Shell.Regime ω 2 1 C r) (i : Hidden N)
    (hLQ : (i.L:ℝ) ≤ 2*(h.Q j:ℝ)) (G : X) (hg : ‖G‖ ≤ Shell.small 2 C r)
    (hGp : proj i.L G=G) (p : Phase) (b : ℤ) {H : ℕ} (hH : 0 < H)
    {η e₁ e₂ : ℝ} (hη : 0 ≤ η) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hband : ∀ n ∈ Icc (-(H:ℤ)) (H:ℤ), (h.Q j:ℤ)+n*(h.P j:ℤ) ∈ centralRows i.L)
    (hcoeff : ∀ n ∈ Icc (-(H:ℤ)) (H:ℤ), ‖unitCoeff (phaseExp p) (n-b)‖-η ≤
      ‖carrier (i.L:ℤ) (axis ω r 0 G) ((h.Q j:ℤ)+n*(h.P j:ℤ))‖)
    (hθ : 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden)) ≤ 1)
    (hRatio : (h.Q j:ℝ)^(2-r)*(1-e₁) ≤
      (h.Q j:ℝ)^2*(i.L:ℝ)^(-r)*(1-8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))))
    (hError : 4*Real.pi^2*(1962*Shell.conversion 0*(testInverseConstant*(h.Q j:ℝ))^2*
        Real.exp (4*Real.pi)*(i.L:ℝ)^(-r)*size ((1/32:ℝ)/i.L) (D (axis ω r 0 G))) ≤
      (h.Q j:ℝ)^(2-r)*e₂) :
    (h.Q j:ℝ)^(2-r)*(B b p-(4/(H:ℝ)+12*η+12*e₁+e₂)) ≤
      4*Real.pi^2*‖Hidden.v ω r 0 G i‖ := by
  let Q : ℝ := h.Q j
  let L : ℝ := i.L
  let R := Q^(2-r)
  let δ := 8*(|clusterTheta (CF.pair hw (h.index j+1))-golden|/(1-golden))
  let S := Icc (-(H:ℤ)) (H:ℤ)
  let c (n : ℤ) := unitCoeff (phaseExp p) (n-b)
  let E := 4/(H:ℝ)+12*η
  have hQ : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hR : 0 < R := Real.rpow_pos_of_pos hQ _
  have hA : 0 ≤ Q^2*L^(-r)*(1-δ) := by
    have hδ : 0 ≤ 1-δ := sub_nonneg.mpr hθ
    positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hS : B b p-E ≤ (∑ n ∈ S,w n*‖c n‖)-mass*η := by
    have H₁ := retained_profile_score p b hH
    have H₂ := mul_le_mul_of_nonneg_right mass_lt.le hη
    unfold E
    linarith only [H₁,H₂]
  by_cases hh : B b p-E ≤ 0
  · have H : B b p-(E+12*e₁+e₂) ≤ 0 := by linarith only [hh,he₁,he₂]
    exact (mul_nonpos_of_nonneg_of_nonpos hR.le H).trans (by positivity)
  have hcol := retained_real_column_lower h j reg i hLQ G hg hGp S hη c hband hcoeff hθ
  have hLow := (mul_le_mul_of_nonneg_right hRatio (le_of_not_ge hh)).trans
    ((mul_le_mul_of_nonneg_left hS hA).trans hcol)
  have hPay : B b p-(E+12*e₁) ≤ (1-e₁)*(B b p-E) := by
    have H := mul_le_mul_of_nonneg_right
      (show B b p-E ≤ 12 by linarith only [(B_le_mass b p).trans mass_lt.le,hE]) he₁
    nlinarith only [H]
  have hLow' := (mul_le_mul_of_nonneg_left hPay hR.le).trans (by
    simpa only [mul_assoc] using hLow)
  unfold R E at hLow'
  nlinarith only [hLow',hError]

end KAM.III.Profile
