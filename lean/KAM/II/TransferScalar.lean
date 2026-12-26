import KAM.II.TransferSeries

/-! The scalar enforcing the inner mean condition. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

theorem Damping.entry {σ : ℝ} (h : Damping ω σ J) (hj : 0 < J)
    (B : Strip.Seq) (back : Bool) (ρ : ℝ) (i : ℤ) :
    mass (ρ-σ) (inverse back ω B) i ≤ J * mass ρ B i := by
  by_cases hi : i = 0
  · rw [hi,mass,inverse_zero,norm_zero,mul_zero]
    exact mul_nonneg hj.le (mass_nonneg _ _ _)
  rw [mass_inverse back ω ρ σ B hi]
  exact mul_le_mul_of_nonneg_right (h.row hj _) (mass_nonneg _ _ _)

theorem Damping.size_bound {σ : ℝ} (h : Damping ω σ J) (hj : 0 < J)
    (hb : Mem ρ b) (back : Bool) :
    Mem (ρ-σ) (inverse back ω b) ∧ size (ρ-σ) (inverse back ω b) ≤ J * size ρ b := by
  have he := h.entry hj b back ρ
  have hm := Summable.of_nonneg_of_le (mass_nonneg _ _) he (hb.summable.mul_left J)
  exact ⟨hm,(hm.tsum_le_tsum he (hb.summable.mul_left J)).trans_eq tsum_mul_left⟩

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h

theorem scalar (hb : Total (thin L) P 4 b) (hn : 1/2 ≤ ‖b 0‖) :
    ‖-conv b (inverse true ω B) 0 / b 0‖ ≤
      800 * sourceCost * (J * Q) * ((P:ℝ)/L)^2 := by
  let A := 100 * sourceCost * (J * Q) * ((P:ℝ)/L)^2
  have hj := mul_pos h.hj (Nat.cast_pos.mpr h.q)
  have hh := sourceCost_pos
  have hA : 0 ≤ A := by unfold A; positivity
  have hs := tiny_pos h.l
  have hρ : 0 ≤ thin L-tiny L := by rw [thin_eq]; linarith
  have he (j : ℤ) : ‖b j * inverse true ω B (0-j)‖ ≤ A * (W (thin L) P j * ‖b j‖) := by
    have h₀ : ¬ mainShift L (-j) j := by
      intro ht
      have hm := ht.2
      simp only [neg_add_cancel,Int.cast_zero,zero_sub,abs_neg,
        abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L)] at hm
      linarith [show (0:ℝ) < L from Nat.cast_pos.mpr h.l]
    have h₁ := h.damped.entry hj B true (thin L) (-j)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (h.omitted h₀) hj.le)
    have h₃ := (le_mul_of_one_le_left (norm_nonneg (inverse true ω B (-j)))
      (weight_ge_one hρ (-j))).trans h₂
    rw [zero_sub,norm_mul]
    apply (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)).trans
    have h₄ : 1 ≤ weight (thin L) j := weight_ge_one (by rw [thin_eq]; positivity) _
    have h₅ : 0 ≤ extra P j := by unfold extra; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₄ h₅) (norm_nonneg _)) hA)
    unfold A
    apply le_of_eq
    ring
  have hm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he (hb.1.mul_left A)
  have ht := (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum he (hb.1.mul_left A))
  rw [tsum_mul_left] at ht
  have hx : ‖conv b (inverse true ω B) 0‖ ≤ A * 4 :=
    ht.trans (mul_le_mul_of_nonneg_left hb.2 hA)
  rw [norm_div,norm_neg,div_le_iff₀ (by linarith : 0 < ‖b 0‖)]
  have hy := mul_le_mul_of_nonneg_left hn hA
  unfold A at *
  linarith only [hx,hy]

theorem scalar_cost (hb : Total (thin L) P 4 b) (hn : 1/2 ≤ ‖b 0‖) :
    let c := -conv b (inverse true ω B) 0 / b 0
    Mem (tiny L) (c • inverse false ω b) ∧
      size (tiny L) (c • inverse false ω b) ≤
        32 * back J * (centralScale P Q L)^2 := by
  have hj := mul_pos h.hj (Nat.cast_pos.mpr h.q)
  obtain ⟨hm,he⟩ := h.damped.size_bound hj hb.strip.1 false
  have hs : tiny L ≤ thin L - tiny L := by rw [thin_eq]; linarith [tiny_pos h.l]
  obtain ⟨hv,hv'⟩ := hm.restrict hs
  have ht := hv'.trans (he.trans (mul_le_mul_of_nonneg_left hb.strip.2 hj.le))
  dsimp only
  refine ⟨(hv.scale _).1,((hv.scale _).2.trans_le (mul_le_mul (h.scalar hb hn) ht
    (size_nonneg _ _) ((norm_nonneg _).trans (h.scalar hb hn)))).trans_eq ?_⟩
  unfold centralScale back
  ring

end Frame
end KAM.II.Transfer
