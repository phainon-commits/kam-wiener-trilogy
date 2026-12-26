import KAM.II.TransferScalar

/-! Use that the inverse kills constants in the scalar correction. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable (h : Frame ω P Q L J M C F B d)
include h

theorem scalar_sharp (he' : Total (thin L) P (16*T) (b-unit)) (hb : Total (thin L) P 4 b) (hn : 1/2 ≤ ‖b 0‖) :
    let c := -conv b (inverse true ω B) 0 / b 0
    Mem (tiny L) (c • inverse false ω b) ∧
      size (tiny L) (c • inverse false ω b) ≤
        128 * back J * T * (centralScale P Q L)^2 := by
  have hj := mul_pos h.hj (Nat.cast_pos.mpr h.q)
  obtain ⟨hm,he⟩ := h.damped.size_bound hj he'.strip.1 false
  have hid : inverse false ω (b-unit) = inverse false ω b := by
    funext i
    by_cases hi : i = 0
    · simp [hi]
    simp [inverse,solvePlus,Coeff.invertOffZero,Coeff.diagonal,unit,spike,hi]
  rw [hid] at hm he
  have hs : tiny L ≤ thin L - tiny L := by rw [thin_eq]; linarith [tiny_pos h.l]
  obtain ⟨hv,hv'⟩ := hm.restrict hs
  have ht := hv'.trans (he.trans (mul_le_mul_of_nonneg_left he'.strip.2 hj.le))
  dsimp only
  refine ⟨(hv.scale _).1,((hv.scale _).2.trans_le (mul_le_mul (h.scalar hb hn) ht
    (size_nonneg _ _) ((norm_nonneg _).trans (h.scalar hb hn)))).trans_eq ?_⟩
  unfold centralScale back
  ring

end KAM.III.Sharp
