import KAM.I.FormalKernelUniform
import KAM.I.StripRotation

namespace KAM.I.Coeff.Laurent

noncomputable def rotationUnit (ω : ℝ) : ℂˣ :=
  Units.mk0 (Strip.wave 1 ω) (by
    intro h
    have hn := Strip.wave_real ω 1
    rw [h,norm_zero] at hn
    exact zero_ne_one hn)

theorem rotationUnit_norm (ω : ℝ) : ‖(rotationUnit ω : ℂ)‖=1 := Strip.wave_real ω 1

theorem rotationUnit_pow (ω : ℝ) (q : ℤ) :
    (↑((rotationUnit ω)^q) : ℂ) = Strip.wave q ω := by
  rw [Units.val_zpow_eq_zpow_val]
  change (Strip.wave 1 ω)^q = Strip.wave q ω
  unfold Strip.wave
  rw [← Complex.exp_int_mul]
  congr 1
  simp only [Strip.mode,Int.cast_one,mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring

theorem rotationUnit_nonresonant {ω τ γ : ℝ} (hd : Strip.dioph ω τ γ) (hγ : 0 < γ) :
    ∀ q : ℤ, q ≠ 0 → (↑((rotationUnit ω)^q) : ℂ) ≠ 1 := by
  intro q hq h
  rw [rotationUnit_pow] at h
  have hdi := hd q hq
  rw [Strip.symbol,h,sub_self,norm_zero,zero_mul] at hdi
  exact (not_le_of_gt hγ) hdi

theorem FirstDivisorBounds.of_dioph {ω τ γ : ℝ} (hd : Strip.dioph ω τ γ) (hγ : 0 < γ) :
    FirstDivisorBounds (rotationUnit ω) τ γ := by
  have aux (q : ℤ) (hq : q ≠ 0) : ‖Strip.symbol ω q‖⁻¹ ≤ |(q : ℝ)|^τ/γ := by
    have hpos := lt_of_lt_of_le hγ (hd q hq)
    have hch : 0 < ‖Strip.symbol ω q‖ := pos_of_mul_pos_left hpos (by positivity)
    rw [inv_eq_one_div,div_le_div_iff₀ hch hγ,one_mul,mul_comm]
    exact hd q hq
  intro q
  by_cases eq : q=0
  · subst q
    rw [forwardSymbol,backwardSymbol,if_pos rfl,if_pos rfl,norm_zero]
    exact ⟨by positivity,by positivity⟩
  · constructor
    · simpa only [forwardSymbol,if_neg eq,rotationUnit_pow,norm_inv,Strip.symbol] using aux q eq
    · rw [backwardSymbol,if_neg eq,rotationUnit_pow,norm_inv,norm_sub_rev,← Strip.symbol,
        show |(q : ℝ)| = |((-q : ℤ) : ℝ)| by rw [Int.cast_neg,abs_neg]]
      exact aux (-q) (neg_ne_zero.mpr eq)

/-- Uniform kernel estimate for the actual circle translation and physical
spatial derivative. This is the first inequality of the kernel lemma. -/
theorem physical_uniform_kernel {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ω γ : ℝ}, 0 < γ → Strip.dioph ω τ γ →
      ∀ (k : Fin n → ℤ) (u : FormalSolution (rotationUnit ω) (2*↑Real.pi*Complex.I) n k),
      (∀ i, k i ≠ 0) → ∀ j,
      ‖(Mask.all n).coefficient (u.u.coeff j)‖ ≤
        C*(γ⁻¹)^(2*n)*∏ i : Fin n, |(k i : ℝ)|^(labelExponent τ n) := by
  have hA : (2*↑Real.pi*Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  obtain ⟨C,hC,h⟩ := uniform_kernel hA hτ n
  refine ⟨C,hC,?_⟩
  intro ω γ hγ hd k u hk j
  have hu := h (rotationUnit ω) γ (rotationUnit_nonresonant hd hγ) (rotationUnit_norm ω) hγ
    (FirstDivisorBounds.of_dioph hd hγ) k u hk j
  rw [kernelLabelWeight_product] at hu
  simpa only [mul_assoc] using hu

end KAM.I.Coeff.Laurent
