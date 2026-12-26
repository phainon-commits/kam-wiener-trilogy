import KAM.II.TransferMoment
import KAM.III.SharpSlope
import KAM.III.SharpJets

/-! Two distinct moment scales for the transfer and the unshifted remainder. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def pay : ℝ := 2*Bands.D 1+2*Bands.D 3+1

theorem pay_ge : 1 ≤ pay := by
  unfold pay
  linarith [Bands.D_pos 1,Bands.D_pos 3]

theorem pay_pos : 0 < pay := zero_lt_one.trans_le pay_ge

def price (P : ℕ) (m : ℝ) := pay*debt P m

theorem decay_le_price (P : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    (P:ℝ)^(-0.01:ℝ) ≤ price P m := by
  unfold price debt
  have hr : 0 ≤ (P:ℝ)^(-0.01:ℝ) := by positivity
  exact (le_add_of_nonneg_left hm).trans (le_mul_of_one_le_left (by positivity) pay_ge)

theorem wide_small_total (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hL : L ≤ h.Q j)
    {R : ℝ} (hR : (h.P j:ℝ)^(0.9:ℝ) ≤ R) :
    Total (thin L) R (price (h.P j) ‖proj N f‖) (D (axis ω r 0 f)) := by
  let p : ℝ := h.P j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hr : 0 < R := (Real.rpow_pos_of_pos hp' _).trans_le hR
  have hm : 0 < h.P j := SparsePairs.den_pos hw _
  have hw : thin L ≤ wide L := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨ha,ha'⟩ := wide_slope h reg hf ht he hm hP hN
  obtain ⟨hb,hb'⟩ := wide_third h reg hf ht he hL
  obtain ⟨ha₀,ha₁⟩ := ha.restrict hw
  obtain ⟨hb₀,hb₁⟩ := hb.restrict hw
  have h₁ := Bands.D_pos 1
  have h₃ := Bands.D_pos 3
  have hscale : p^(1.43:ℝ) ≤ R^2*debt (h.P j) ‖proj N f‖ := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hR 2)
      (le_add_of_nonneg_left (norm_nonneg (proj N f))) (Real.rpow_nonneg hp'.le (-0.01)) (sq_nonneg R))
    change p^(1.43:ℝ) ≤ (p^(0.9:ℝ))^2*p^(-0.01:ℝ)
    rw [← Real.rpow_two,← Real.rpow_mul hp'.le,← Real.rpow_add hp']
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hb₂ : 2/R^2*size (thin L) (second (D (axis ω r 0 f))) ≤
      2*Bands.D 3*debt (h.P j) ‖proj N f‖ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hb₁.trans (hb'.trans (mul_le_mul_of_nonneg_left
      hscale h₃.le))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring
  apply (from_second ha₀ hb₀ R).mono
  refine (add_le_add (mul_le_mul_of_nonneg_left (ha₁.trans ha') (by norm_num : (0:ℝ) ≤ 2)) hb₂).trans ?_
  unfold price pay
  linarith only [debt_pos hm (norm_nonneg (proj N f))]

end KAM.III.Sharp
