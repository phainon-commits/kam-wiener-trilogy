import KAM.Supplement.BandShiftedFourier

/-! Integration by parts on the horizontal lines, for rows outside the
observed bandwidth. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III MeasureTheory

theorem band_transport_integral {A A' F : ℝ → ℂ} {q i : ℤ} {D C B : ℝ}
    (hD : 0 < D) (hA : ∀ x, HasDerivAt A (A' x) x) (hA' : Continuous A')
    (hF : ∀ x, HasDerivAt F (mode 1*((q:ℂ)*A x-i)*F x) x)
    (hp : A 1=A 0) (hFp : F 1=F 0)
    (hgap : ∀ x, D ≤ ‖(q:ℂ)*A x-i‖) (hB : ∀ x, ‖A' x‖ ≤ B) (hC : ∀ x, ‖F x‖ ≤ C) :
    ‖∫ x in (0:ℝ)..1, A x*F x‖ ≤ |(i:ℝ)| * B*C/(2*Real.pi*D^2) := by
  let z x := (q:ℂ)*A x-i
  let u x := A x/z x
  let u' x := -(i:ℂ)*A' x/z x^2
  have hz (x : ℝ) : z x ≠ 0 := norm_pos_iff.mp (hD.trans_le (hgap x))
  have hAc : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  have hzc : Continuous z := (continuous_const.mul hAc).sub continuous_const
  have huc : Continuous u := hAc.div hzc hz
  have hu'c : Continuous u' := (continuous_const.mul hA').div (hzc.pow 2) (fun x => pow_ne_zero _ (hz x))
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    have hZ : HasDerivAt z ((q:ℂ)*A' x) x := ((hA x).const_mul (q:ℂ)).sub_const _
    have h := (hA x).div hZ (hz x)
    rw [show (A' x * z x - A x * ((q:ℂ)*A' x)) / z x^2 = u' x by dsimp [z,u']; ring] at h
    exact h
  have hDer (x : ℝ) : HasDerivAt (fun x => u x*F x)
      (u' x*F x+mode 1*(A x*F x)) x := by
    have h := (hu x).mul (hF x)
    have he : u' x*F x + u x*(mode 1*((q:ℂ)*A x-i)*F x) =
        u' x*F x+mode 1*(A x*F x) := by
      simp only [u,show (q:ℂ)*A x-i=z x from rfl]
      field_simp [hz x]
    rwa [he] at h
  have hV₁ : Continuous (fun x => u' x*F x) := hu'c.mul hFc
  have hV₂ : Continuous (fun x => mode 1*(A x*F x)) := continuous_const.mul (hAc.mul hFc)
  have hI : (∫ x in (0:ℝ)..1, u' x*F x + mode 1*(A x*F x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDer x)
      ((hV₁.add hV₂).intervalIntegrable _ _)]
    simp only [u,z,hp,hFp,sub_self]
  have hJ : (∫ x in (0:ℝ)..1, u' x*F x) + mode 1*(∫ x in (0:ℝ)..1, A x*F x) = 0 := by
    rwa [intervalIntegral.integral_add (hV₁.intervalIntegrable _ _) (hV₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hI
  have hM (x : ℝ) : ‖u' x*F x‖ ≤ |(i:ℝ)| * B*C/D^2 := by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x)
    simp only [u',norm_mul,norm_div,norm_neg,norm_pow,← Complex.ofReal_intCast,
      Complex.norm_real,Real.norm_eq_abs]
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _))
      (hC x) (norm_nonneg _) (mul_nonneg (abs_nonneg _) hB0)) (sq_pos_of_pos hD)
      (pow_le_pow_left₀ hD.le (hgap x) _)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (fun x _ => hM x)
  have hEq : mode 1*(∫ x in (0:ℝ)..1, A x*F x) = -(∫ x in (0:ℝ)..1, u' x*F x) :=
    eq_neg_of_add_eq_zero_right hJ
  have h := congrArg norm hEq
  rw [norm_mul,norm_neg,norm_mode,Int.cast_one,abs_one,mul_one] at h
  apply (le_div_iff₀ (show 0 < 2*Real.pi*D^2 by positivity)).mpr
  simp only [sub_zero,abs_one,mul_one] at hb
  have h' := (le_div_iff₀ (sq_pos_of_pos hD)).mp (h.trans_le hb)
  nlinarith only [h']

end KAM.Supplement
