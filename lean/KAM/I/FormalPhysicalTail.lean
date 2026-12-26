import KAM.I.CoeffTailSup
import KAM.I.FormalKernelTail
import KAM.I.Arithmetic

namespace KAM.I.Coeff.Laurent

theorem forwardSymbol_norm_rotation (ω : ℝ) {q : ℤ} (hq : q ≠ 0) :
    ‖forwardSymbol (rotationUnit ω) q‖ = (divisor (Strip.wave 1 ω) q.natAbs)⁻¹ := by
  rw [forwardSymbol,if_neg hq,rotationUnit_pow,norm_inv,← Strip.symbol,← Strip.chord,
    ← Strip.chord_abs,Strip.chord_nat]

theorem backwardSymbol_norm_rotation (ω : ℝ) {q : ℤ} (hq : q ≠ 0) :
    ‖backwardSymbol (rotationUnit ω) q‖ = (divisor (Strip.wave 1 ω) q.natAbs)⁻¹ := by
  rw [backwardSymbol,if_neg hq,rotationUnit_pow,norm_inv,norm_sub_rev,← Strip.symbol,← Strip.chord,
    ← Strip.chord_abs,Strip.chord_nat,Int.natAbs_neg]

theorem kernelWeight_as_quotient (z : ℂ) (τ : ℝ) {N : ℕ} (hN : 0 < N) :
    kernelWeight z (2*τ) N = (divisor z N)⁻¹^2 / ((N : ℝ)^τ)^2 := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold kernelWeight
  rw [show -(2*τ)=-(τ+τ) by ring,Real.rpow_neg hp.le,Real.rpow_add hp,div_eq_mul_inv,div_eq_mul_inv]
  simp only [mul_inv,pow_two]
  ring

theorem dioph_kernelWeight_bounded {ω τ γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ) :
    BddAbove (Set.range (kernelWeight (Strip.wave 1 ω) (2*τ))) := by
  refine ⟨γ⁻¹^2,?_⟩
  rintro _ ⟨q,rfl⟩
  by_cases hq : q=0
  · subst q
    simp only [kernelWeight,divisor,pow_zero,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero]
    exact sq_nonneg _
  · have hq0 := Nat.pos_of_ne_zero hq
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
    have h1 := (FirstDivisorBounds.of_dioph hd hγ (q : ℤ)).1
    rw [forwardSymbol_norm_rotation ω (by exact_mod_cast hq),Int.natAbs_natCast,Int.cast_natCast,
      abs_of_nonneg hqR.le] at h1
    have hnorm : 0 ≤ (divisor (Strip.wave 1 ω) q)⁻¹ := by unfold divisor; positivity
    have hh := pow_le_pow_left₀ hnorm h1 2
    rw [div_pow] at hh
    rw [kernelWeight_as_quotient _ _ hq0]
    apply (div_le_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hqR _))).mpr
    simpa only [div_eq_mul_inv,inv_pow,mul_comm] using hh
noncomputable def physicalTail (ω τ x : ℝ) : ℝ :=
  tailProfile (Strip.wave 1 ω) (2*τ) (max 1 ⌈x⌉₊)

theorem physicalTail_nonneg {ω τ γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ) (x : ℝ) :
    0 ≤ physicalTail ω τ x := by
  exact (show 0 ≤ kernelWeight (Strip.wave 1 ω) (2*τ) (max 1 ⌈x⌉₊) by
    unfold kernelWeight; positivity).trans
      (weight_le_tailProfile _ _ _ _ le_rfl (dioph_kernelWeight_bounded hγ hd))

theorem physicalTail_ratio {ω τ γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ)
    (R : ℝ) (hR : 1 ≤ R) : ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x ≤ R*y → physicalTail ω τ y ≤ L*physicalTail ω τ x := by
  let l : ℕ := ⌈R⌉₊
  have hl : 0 < l := Nat.ceil_pos.mpr (zero_lt_one.trans_le hR)
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  let c := (l : ℝ)^(-(2*τ))/(l : ℝ)^2
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hlr _) (sq_pos_of_pos hlr)
  refine ⟨c⁻¹,inv_nonneg.mpr hc.le,?_⟩
  intro x y hx hy hxy
  have hX : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hx)
  have hY : 1 ≤ ⌈y⌉₊ := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hy)
  have hL : ⌈x⌉₊ ≤ l*⌈y⌉₊ := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    exact hxy.trans (mul_le_mul (Nat.le_ceil R) (Nat.le_ceil y)
      (zero_le_one.trans hy) hlr.le)
  have hdiv (q : ℕ) (hq : 0 < q) : 0 < divisor (Strip.wave 1 ω) q := by
    rw [← Strip.chord_nat,Strip.chord]
    have hh := hγ.trans_le (hd q (by exact_mod_cast hq.ne'))
    exact pos_of_mul_pos_left hh (by positivity)
  have hh := tailProfile_scale (Strip.wave 1 ω) (Strip.wave_real ω 1) (2*τ) l ⌈y⌉₊ ⌈x⌉₊
    hl hY hL hdiv (dioph_kernelWeight_bounded hγ hd)
  unfold physicalTail
  rw [max_eq_right hY,max_eq_right hX]
  rw [← div_eq_inv_mul,le_div_iff₀ hc,mul_comm]
  exact hh

theorem physicalTail_sym_bound {ω τ γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ)
    (q : ℤ) (hq : q ≠ 0) :
    (divisor (Strip.wave 1 ω) q.natAbs)⁻¹ ≤
      |(q : ℝ)|^τ*Real.sqrt (physicalTail ω τ |(q : ℝ)|) := by
  rw [abs_natAbs_cast]
  have hq0 : 0 < q.natAbs := Int.natAbs_pos.mpr hq
  have hp : 0 < (q.natAbs : ℝ)^τ := Real.rpow_pos_of_pos (by exact_mod_cast hq0) _
  have hle := weight_le_tailProfile (Strip.wave 1 ω) (2*τ) q.natAbs q.natAbs le_rfl
    (dioph_kernelWeight_bounded hγ hd)
  rw [kernelWeight_as_quotient _ _ hq0] at hle
  unfold physicalTail
  rw [Nat.ceil_natCast,max_eq_right (Nat.succ_le_of_lt hq0)]
  have hh := (div_le_iff₀ (sq_pos_of_pos hp)).mp hle
  have hD : 0 ≤ (divisor (Strip.wave 1 ω) q.natAbs)⁻¹ := by unfold divisor; positivity
  calc
    _ = Real.sqrt (((divisor (Strip.wave 1 ω) q.natAbs)⁻¹)^2) := (Real.sqrt_sq hD).symm
    _ ≤ Real.sqrt (tailProfile (Strip.wave 1 ω) (2*τ) q.natAbs * ((q.natAbs : ℝ)^τ)^2) :=
      Real.sqrt_le_sqrt hh
    _ = _ := by
      have hH : 0 ≤ tailProfile (Strip.wave 1 ω) (2*τ) q.natAbs := by
        simpa only [physicalTail,Nat.ceil_natCast,max_eq_right (Nat.succ_le_of_lt hq0)] using
          (physicalTail_nonneg hγ hd (q.natAbs : ℝ))
      rw [Real.sqrt_mul hH,Real.sqrt_sq hp.le,mul_comm]
noncomputable def rotationDivisorProfile {ω τ γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ) :
    DivisorProfile (rotationUnit ω) τ where
  H := physicalTail ω τ
  nonneg := physicalTail_nonneg hγ hd
  ratio := physicalTail_ratio hγ hd
  symbols q hq := by
    rw [forwardSymbol_norm_rotation ω hq,backwardSymbol_norm_rotation ω hq]
    have h := physicalTail_sym_bound hγ hd q hq
    exact ⟨h,h⟩

/-- Both estimates of the physical kernel lemma now use exactly the
independent-labelled response. This is the fixed-rotation tail estimate. -/
theorem physical_tail_kernel {ω τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ) (hd : Strip.dioph ω τ γ)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin n → ℤ)
      (u : FormalSolution (rotationUnit ω) (2*↑Real.pi*Complex.I) n k),
      (∀ i, k i ≠ 0) → ∀ j,
      ‖(Mask.all n).coefficient (u.u.coeff j)‖ ≤
        C*physicalTail ω τ (largestMode k)*∏ i : Fin n, |(k i : ℝ)|^(labelExponent τ n) := by
  have hA : (2*↑Real.pi*Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  exact tail_kernel (rotationUnit_nonresonant hd hγ) (rotationUnit_norm ω) hA hτ hγ
    (FirstDivisorBounds.of_dioph hd hγ) (rotationDivisorProfile hγ hd) n

end KAM.I.Coeff.Laurent
