import KAM.Supplement.BandOscFinite
import KAM.III.SignedSecant
import KAM.III.ProfileFinite

/-! Freeze the slow derivative on a cell and retain the entire
quadratic Taylor polynomial of the slow lift. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip KAM.II KAM.II.Packet KAM.III KAM.III.Profile MeasureTheory Set

theorem band_integral_cell_bound {P : ℕ} (hP : 0<P) {F : ℝ → ℂ}
    (hF : Continuous F) {E : ℝ}
    (hC : ∀ n<P, ‖∫ y in (0:ℝ)..1, F (((n:ℝ)+y)/P)‖≤E) :
    ‖∫ x in (0:ℝ)..1, F x‖ ≤ E := by
  let a (n : ℕ) := (n:ℝ)/P
  have hP₀ : (P:ℝ)≠0 := Nat.cast_ne_zero.mpr hP.ne'
  have hP₁ : 0<(P:ℝ) := Nat.cast_pos.mpr hP
  have hSum := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := a) (n := P) (fun _ _ => hF.intervalIntegrable _ _)
  rw [show a 0=0 by simp [a],show a P=1 from div_self hP₀] at hSum
  have hBound (n : ℕ) (hn : n ∈ Finset.range P) : ‖∫ x in a n..a (n+1), F x‖ ≤ E/P := by
    have hScale : (∫ x in a n..a (n+1), F x) = (P:ℝ)⁻¹ • ∫ y in (0:ℝ)..1, F (((n:ℝ)+y)/P) := by
      have h1 : (fun y : ℝ => F (((n:ℝ)+y)/P)) = fun y => F ((y+(n:ℝ))/P) := by
        funext y; rw [add_comm]
      rw [h1,intervalIntegral.integral_comp_add_right (fun y => F (y/P)),
        intervalIntegral.integral_comp_div F hP₀,smul_smul,inv_mul_cancel₀ hP₀,one_smul]
      simp [a,add_comm]
    rw [hScale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hP₁.le),← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hC n (Finset.mem_range.mp hn)) hP₁.le
  rw [← hSum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hBound).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem band_second_taylor {f f₁ f₂ f₃ : ℝ → ℝ} {a b M : ℝ}
    (hab : a≤b) (hM : 0≤M)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : ∀ x∈Icc a b, |f₃ x|≤M)
    (x : ℝ) (hx : x∈Icc a b) :
    |f x-(f a+f₁ a*(x-a)+f₂ a*(x-a)^2/2)| ≤ M*(b-a)^3 := by
  let g (y : ℝ) := f y-(f a+f₁ a*(y-a)+f₂ a*(y-a)^2/2)
  let g₁ (y : ℝ) := f₁ y-(f₁ a+f₂ a*(y-a))
  let g₂ (y : ℝ) := f₂ y-f₂ a
  have hg (y : ℝ) : HasDerivAt g (g₁ y) y := by
    have h := (hasDerivAt_id y).sub_const a
    convert (hf y).sub ((((h.const_mul (f₁ a)).const_add (f a)).add
      (((h.pow 2).const_mul (f₂ a)).div_const 2))) using 1
    all_goals try rfl
    all_goals try simp only [g₁,id_eq]
    all_goals ring
  have hg₁ (y : ℝ) : HasDerivAt g₁ (g₂ y) y := by
    change HasDerivAt (f₁ - fun t => f₁ a+f₂ a*(t-a)) (g₂ y) y
    simpa only [g₂,id_eq,mul_one] using (h₁ y).sub
      ((((hasDerivAt_id y).sub_const a).const_mul (f₂ a)).const_add (f₁ a))
  have hg₂ (y : ℝ) : HasDerivAt g₂ (f₃ y) y := (h₂ y).sub_const _
  have hb₂ (y : ℝ) (hy : y∈Icc a b) : |g₂ y|≤M*(b-a) := by
    have h := signed_secant hy.1 (fun t _ => hg₂ t)
      (fun t ht => abs_le.mp (h₃ t ⟨ht.1,ht.2.trans hy.2⟩))
    have hbound := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 a) hM
    dsimp [g₂] at h ⊢
    simp only [sub_self,sub_zero] at h
    exact abs_le.mpr ⟨by linarith only [h.1,hbound],h.2.trans hbound⟩
  have hb₁ (y : ℝ) (hy : y∈Icc a b) : |g₁ y|≤M*(b-a)^2 := by
    have h := signed_secant hy.1 (fun t _ => hg₁ t)
      (fun t ht => abs_le.mp (hb₂ t ⟨ht.1,ht.2.trans hy.2⟩))
    have hbound := (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 a)
      (mul_nonneg hM (sub_nonneg.mpr hab))).trans_eq (show M*(b-a)*(b-a)=M*(b-a)^2 by ring)
    have hg₀ : g₁ a=0 := by simp [g₁]
    rw [hg₀,sub_zero] at h
    exact abs_le.mpr ⟨by linarith only [h.1,hbound],h.2.trans hbound⟩
  have h := signed_secant hx.1 (fun t _ => hg t)
    (fun t ht => abs_le.mp (hb₁ t ⟨ht.1,ht.2.trans hx.2⟩))
  have hbound := (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a)
    (mul_nonneg hM (sq_nonneg _))).trans_eq (show M*(b-a)^2*(b-a)=M*(b-a)^3 by ring)
  have hg₀ : g a=0 := by simp [g]
  rw [hg₀,sub_zero] at h
  change |g x|≤_
  exact abs_le.mpr ⟨by linarith only [h.1,hbound],h.2.trans hbound⟩

theorem band_waveR_lipschitz (a b : ℝ) : ‖waveR a-waveR b‖≤2*Real.pi*|a-b| := by
  have h (x : ℝ) : waveR x=Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I) := by
    unfold waveR wave mode
    congr 1
    push_cast
    ring
  rw [h,h]
  exact (radians_lipschitz _ _).trans_eq (by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)])

end KAM.Supplement
