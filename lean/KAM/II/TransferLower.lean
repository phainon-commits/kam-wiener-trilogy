import KAM.II.TransferSpec

noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

theorem diagonal_zero (ω : ℝ) (P L : ℕ) (B : Strip.Seq) (fine : Bool) :
    diagonal ω P L B fine 0 = 0 := by
  unfold diagonal
  split
  · exact inverse_zero _ _ _
  · rfl

open scoped ComplexConjugate

theorem diagonal_formula (ω : ℝ) (P L : ℕ) (B : Strip.Seq) (fine : Bool) (i : ℤ) :
    diagonal ω P L B fine i =
      if retain fine P L i then -((↑(chord ω i ^ 2):ℂ)⁻¹)*B i else 0 := by
  by_cases hi : i = 0
  · subst i
    simp [diagonal_zero,chord,symbol]
  have hc : symbol (-ω) i = conj (symbol ω i) := by
    simp only [symbol,wave,map_sub,map_one,← Complex.exp_conj,map_mul,mode,Complex.ofReal_neg,
      Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul]
  have hv : (↑(chord ω i ^ 2):ℂ) = symbol ω i * symbol (-ω) i := by
    rw [chord,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hc]
  unfold diagonal
  split
  · change solvePlus ω (fun k => solveMinus ω B (k-0)) i = _
    simp only [solveMinus,solvePlus,Coeff.invertOffZero,Coeff.diagonal_apply,
      Pi.neg_apply,sub_zero,if_neg hi,hv,mul_inv_rev]
    ring
  · rfl

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h

theorem diagonal_charge (r : ℝ) {s : ℝ} (hs : 0 ≤ s) (fine : Bool) :
    Wiener.Mem (Wiener.weight s) (diagonal ω P L B fine) ∧
    charge r s L (diagonal ω P L B fine) ≤
      outputFactor s * (front C * focus fine P L F M) * gain (r-s) P Q L := by
  obtain ⟨hm,he⟩ := h.diagonal_bound fine
  exact charge_bound r hs h.l hm (diagonal_zero _ _ _ _ _) (he.trans_eq (by ring))

theorem row_lower {s : ℝ} (hs : 0 ≤ s) (fine : Bool) (i : ℤ) :
    (L:ℝ)^s * (centralScale P Q L)^2 * pick P L F i ≤
      lowerCost s C * (Wiener.weight s i * ‖diagonal ω P L B fine i‖) := by
  have hc := h.hc
  have hw := Wiener.weight_pos s i
  unfold pick lowerCost
  split
  next hi =>
    have hj := h.costs.lower i (by linarith [hi.1, Nat.cast_nonneg (α := ℝ) L]) hi.2
    have he : retain fine P L i := ⟨hi.1,fun _ => hi.2⟩
    rw [diagonal,if_pos he,shiftTerm,inverse_all_norm,sub_zero,inverse_all_norm]
    have hl : (L:ℝ)^s ≤ 2^s * Wiener.weight s i := by
      rw [Wiener.weight, ← Real.mul_rpow (by norm_num) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ hs
      linarith [(abs_le.mp hi.1).1,le_abs_self (i:ℝ),le_max_right (1:ℝ) |(i:ℝ)|]
    apply (mul_le_mul (mul_le_mul hl (pow_le_pow_left₀ (by positivity) hj 2)
      (by positivity) (by positivity)) (h.center i hi.1).1 (by positivity)
      (by positivity)).trans_eq
    ring
  · rw [mul_zero]
    positivity

theorem diagonal_lower (r : ℝ) {s : ℝ} (hs : 0 ≤ s) (fine : Bool) :
    gain (r-s) P Q L * projectedMass P L F ≤
      lowerCost s C * charge r s L (diagonal ω P L B fine) := by
  have hm : Summable (fun i => Wiener.weight s i * ‖diagonal ω P L B fine i‖) :=
    (h.diagonal_charge r hs fine).1
  have ht := ((pick_mem P L h.realmem).mul_left ((L:ℝ)^s * (centralScale P Q L)^2)).tsum_le_tsum
    (h.row_lower hs fine) (hm.mul_left (lowerCost s C))
  rw [tsum_mul_left,tsum_mul_left] at ht
  rw [gain_scale _ _ _ _ h.l,charge,Wiener.size]
  change _ * (∑' i, pick P L F i) ≤ _
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (L:ℝ)^(-r))).trans_eq ?_) <;> ring

end Frame
end KAM.II.Transfer
