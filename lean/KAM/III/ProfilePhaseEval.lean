import KAM.III.ProfilePhaseForcePack

/-! Evaluating the rescaled finite phase as a physical displacement. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Finset
open Wiener (X proj)

theorem eval_phase_displacement {P D : ℕ} (hP : 0 < P) (L : ℝ) (p : Phase)
    (hdeg : ∀ j : ℤ, D < j.natAbs → p.seq j=0) (x : ℝ) :
    (eval (phaseDisplacement P L p) x).re = p.val ((P:ℝ)*x)/(2*Real.pi*L) := by
  let S := Wiener.indices D
  let e (j : ℤ) := j*(P:ℤ)
  have hP₀ : (P:ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have he : Function.Injective e := fun _ _ h => mul_right_cancel₀ hP₀ h
  have hsum : eval (phaseDisplacement P L p) x =
      ∑ i ∈ S.image e, phaseDisplacement P L p i*wave i x := by
    unfold eval
    apply tsum_eq_sum
    intro i hi
    by_cases h : (P:ℤ) ∣ i
    · obtain ⟨j,rfl⟩ := h
      have hj : j ∉ S := by
        intro hj
        apply hi
        exact mem_image.mpr ⟨j,hj,mul_comm _ _⟩
      have hD : D < j.natAbs := by
        apply lt_of_not_ge
        intro hh
        apply hj
        change j ∈ Wiener.indices D
        simpa only [Wiener.indices,mem_Icc,← abs_le,Int.abs_eq_natAbs,Int.ofNat_le] using hh
      rw [mul_comm (P:ℤ),phaseDisplacement_row hP,hdeg j hD,zero_div,zero_mul]
    · rw [phaseDisplacement,if_neg h,zero_mul]
  have hsum' : eval p.seq (((P:ℝ)*x:ℝ):ℂ) = ∑ i ∈ S, p.seq i*wave i (((P:ℝ)*x:ℝ):ℂ) := by
    unfold eval
    apply tsum_eq_sum
    intro i hi
    have hD : D < i.natAbs := by
      apply lt_of_not_ge
      intro hh
      apply hi
      change i ∈ Wiener.indices D
      simpa only [Wiener.indices,mem_Icc,← abs_le,Int.abs_eq_natAbs,Int.ofNat_le] using hh
    rw [hdeg i hD,zero_mul]
  rw [Phase.val,hsum,hsum',sum_image he.injOn]
  have hrow (j : ℤ) : phaseDisplacement P L p (e j)*wave (e j) (x:ℂ) =
      (p.seq j * wave j (((P:ℝ)*x:ℝ):ℂ))/ (↑(2*Real.pi*L) : ℂ) := by
    unfold e
    rw [phaseDisplacement_row hP,mul_comm j _,Pure.wave_scale]
    simp only [Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  simp_rw [hrow]
  rw [← sum_div,Complex.div_ofReal_re]

end KAM.III.Profile
