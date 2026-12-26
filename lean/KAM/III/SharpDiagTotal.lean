import KAM.III.SharpCount
import KAM.III.SharpWidth

/-! Quantitative diagonal approximation with the actual mass left on its own scale. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem normalized_gain (P Q : ℕ) (hl : 0 < L) :
    (L:ℝ)^(-r)*(centralScale P Q L)^2 = gain r P Q L := by
  simpa only [sub_zero,Real.rpow_zero,mul_one] using
    (Transfer.gain_scale r 0 P Q hl).symm

def diagBill := 48*Bands.D 2

theorem diagBill_pos : 0 < diagBill := mul_pos (by norm_num) (Bands.D_pos 2)

theorem sharp_diagonal (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hQ : 8*L < h.Q j)
    (hbig : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024) :
    let u := axis ω r 0 f
    let S := projectedMass (h.P j) L (carrier (L:ℤ) u)
    let δ := widthCost (h.P j) ‖proj N f‖
    4*Real.pi^2*charge r 0 L (diagonal ω (h.P j) L (source L u) true) ≤
      gain r (h.P j) (h.Q j) L*(1+21*(h.P j:ℝ)^(-0.01:ℝ))*
        ((1+2*δ)*S+diagBill*(h.P j:ℝ)^(-0.504:ℝ)) := by
  have hl := Nat.zero_lt_of_lt hN
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hl' : (0:ℝ) < L := by positivity
  have hρ : 0 < (1/32:ℝ)/L := by positivity
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have ha := narrow_slope h reg hf ht he hp hP hN
  have hb := wide_second h reg hf ht he (by omega : L ≤ h.Q j)
  obtain ⟨hc,hc'⟩ := hb.1.restrict (by unfold wide; positivity : 0 ≤ wide L)
  have hδ := width_pos hp (norm_nonneg (proj N f))
  have hrow := outside_row hl hδ hρ hu.mem hu.deriv (Jet.unpack_real _ _).2 ha hc (hc'.trans hb.2)
  have hpos := Bands.D_pos 2
  have hd := diagonal_paid h j hbig hs hρ hu.mem hu.deriv hl hQ hδ
    (by positivity : 0 ≤ 8*(Bands.D 2*(h.P j:ℝ)^(0.495:ℝ))/(widthCost (h.P j) ‖proj N f‖^2*L)) hrow
  have hv := paid_sum hp (hP.trans hN) (by positivity) (by positivity) hd
  rw [← mul_assoc ((L:ℝ)^(-r)),normalized_gain _ _ hl] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (outside_bill hp (norm_nonneg (proj N f)) hl')) (mul_nonneg
      (gain_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr (SparsePairs.den_pos hw _)) hl' r).le
      (by positivity)))

end KAM.III.Sharp
