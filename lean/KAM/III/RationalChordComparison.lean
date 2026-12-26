import KAM.III.RationalLogJet

noncomputable section
namespace KAM.III
open Set

theorem rational_chord_to_point {f d : ℝ → ℝ} {x δ b E : ℝ}
    (hδ : 0 < δ) (hf : ∀ y ∈ Icc x (x+δ), HasDerivAt f (d y) y)
    (hd : ∀ y ∈ Icc x (x+δ), |d y-b| ≤ E) :
    |(f (x+δ)-f x)/δ-b| ≤ E := by
  have he : (f (x+δ)-f x)/δ-b=((f (x+δ)-b*(x+δ))-(f x-b*x))/δ := by field_simp [hδ.ne']; ring
  rw [he,abs_div,abs_of_pos hδ]
  apply (div_le_iff₀ hδ).2
  have hd' (t : ℝ) (ht : t ∈ Icc x (x+δ)) :
      HasDerivAt (fun y => f y-b*y) (d t-b) t := by
    have H := (hf t ht).sub ((hasDerivAt_id t).const_mul b)
    change HasDerivAt (fun y => f y-b*y) (d t-b*1) t at H
    rwa [mul_one] at H
  have H := signed_secant (show x ≤ x+δ by linarith) hd' (fun t ht => abs_le.mp (hd t ht))
  rw [add_sub_cancel_left] at H
  exact abs_le.mpr ⟨by linarith [H.1],H.2⟩

theorem rational_logRatio_deriv_bound {ψ' ψ'' ψ''' : ℝ → ℝ} {P C e₁ e₂ : ℝ}
    (hP : 1 ≤ P) (hC : 0 ≤ C) (he : 2*e₁ ≤ e₂)
    (h₀ : ∀ x, 1/2 ≤ ψ' x)
    (h₁ : ∀ x, |ψ'' x| ≤ C*P^e₁) (h₂ : ∀ x, |ψ''' x| ≤ C*P^e₂) (x : ℝ) :
    |(ψ''' x*ψ' x-(ψ'' x)^2)/(ψ' x)^2| ≤ (2*C+4*C^2)*P^e₂ := by
  have hp := zero_lt_one.trans_le hP
  have hψ : 0 < ψ' x := by linarith [h₀ x]
  have hSq : (ψ'' x)^2 ≤ C^2*P^e₂ := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (h₁ x) 2
    rw [sq_abs,mul_pow,← Real.rpow_two (P^e₁),← Real.rpow_mul hp.le] at H
    exact H.trans (mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (sq_nonneg _))
  have hx : 1/2 ≤ ψ' x := h₀ x
  have hxx : (1/2:ℝ)^2 ≤ (ψ' x)^2 := pow_le_pow_left₀ (by norm_num) hx 2
  have hQuarter : (1/4:ℝ) ≤ (ψ' x)^2 := by norm_num at hxx ⊢; exact hxx
  rw [show (ψ''' x*ψ' x-(ψ'' x)^2)/(ψ' x)^2 =
    ψ''' x/ψ' x-(ψ'' x)^2/(ψ' x)^2 by field_simp [hψ.ne']]
  calc
    _ ≤ |ψ''' x/ψ' x| + |(ψ'' x)^2/(ψ' x)^2| := abs_sub _ _
    _ ≤ (C*P^e₂)/(1/2)+(C^2*P^e₂)/(1/4) := by
      rw [abs_div,abs_of_pos hψ,abs_div,abs_of_pos (sq_pos_of_pos hψ),abs_of_nonneg (sq_nonneg (ψ'' x))]
      exact add_le_add (div_le_div₀ (by positivity) (h₂ x) (by norm_num) hx)
        (div_le_div₀ (by positivity) hSq (by norm_num) hQuarter)
    _ = _ := by ring

theorem rational_log_linear {ψ' ψ'' ψ''' : ℝ → ℝ} {P C u s : ℝ}
    (hP : 1 ≤ P) (hC : 0 ≤ C) (h₀ : ∀ x, 1/2 ≤ ψ' x)
    (h₁ : ∀ x, HasDerivAt ψ' (ψ'' x) x) (h₂ : ∀ x, HasDerivAt ψ'' (ψ''' x) x)
    (h₁' : ∀ x, |ψ'' x| ≤ C*P^(0.495:ℝ)) (h₂' : ∀ x, |ψ''' x| ≤ C*P^(0.995:ℝ)) :
    |Real.log (ψ' (u+s))-Real.log (ψ' u)-(ψ'' u/ψ' u)*s| ≤
      ((2*C+4*C^2)*P^(0.995:ℝ))*s^2 := by
  have hψ (x : ℝ) : 0 < ψ' x := by linarith [h₀ x]
  apply rational_quadratic_from_lipschitz_deriv (by positivity)
    (fun x => (rational_log_jet hψ h₁ h₂ x).1)
  intro x
  exact rational_lipschitz_of_deriv (fun t => (rational_log_jet hψ h₁ h₂ t).2)
    (rational_logRatio_deriv_bound hP hC (by norm_num) h₀ h₁' h₂') u x

end KAM.III
