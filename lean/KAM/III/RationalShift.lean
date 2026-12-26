import KAM.III.RationalCenter

noncomputable section
namespace KAM.III
open Set

def fastSlope (A ψ ψ' : ℝ → ℝ) (U ν τ X u s : ℝ) : ℝ :=
  (U/ν)*(A (X+τ+ψ (u+s))*ψ' (u+s)-A (X+ψ u)*ψ' u)

theorem fastSlope_hasDeriv_shift {A A' ψ ψ' ψ'' : ℝ → ℝ} {U ν τ X u s : ℝ}
    (hA : ∀ x, HasDerivAt A (A' x) x) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x) :
    HasDerivAt (fastSlope A ψ ψ' U ν τ X u)
      ((U/ν)*(A' (X+τ+ψ (u+s))*(ψ' (u+s))^2+A (X+τ+ψ (u+s))*ψ'' (u+s))) s := by
  have H₀ : HasDerivAt (fun t => u+t) 1 s := by
    exact (hasDerivAt_id s).const_add u
  have H₁ := ((hψ (u+s)).comp s H₀).const_add (X+τ)
  have H₂ := (hA (X+τ+ψ (u+s))).comp s H₁
  have H₃ := (hψ' (u+s)).comp s H₀
  have H := (((H₂.mul H₃).sub_const (A (X+ψ u)*ψ' u)).const_mul (U/ν))
  unfold fastSlope
  simpa only [Pi.mul_apply,Function.comp_apply,id_eq,mul_one,pow_two,mul_assoc] using H

theorem slope_lattice_cut_unique {ι : Type*} {D : ι → ℝ} {j : ι → ℤ} {P d η : ℝ}
    (hP : 0 < P) (hd : 0 < d) (hgap : 2*η < d/P)
    (hsep : ∀ i k, d*(|(j i:ℝ)-(j k:ℝ)| /P) ≤ |D i-D k|)
    {i k : ι} (hi : |D i| ≤ η) (hk : |D k| ≤ η) : j i=j k := by
  by_contra hne
  have hZ : 1 ≤ |j i-j k| := by
    have H := abs_pos.mpr (sub_ne_zero.mpr hne)
    omega
  have hR : 1 ≤ |(j i:ℝ)-(j k:ℝ)| := by exact_mod_cast hZ
  have hL := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hR hP.le) hd.le
  have hU := (abs_sub _ _).trans (add_le_add hi hk)
  rw [mul_one_div] at hL
  linarith only [hgap,hL.trans ((hsep i k).trans hU)]

theorem signal_shift_separation {F F' : ℝ → ℝ} {s t d B : ℝ}
    (hst : s ≤ t) (hF : ∀ x ∈ Icc s t, HasDerivAt F (F' x) x)
    (hsgn : (∀ x ∈ Icc s t, F' x ∈ Icc d B) ∨
      (∀ x ∈ Icc s t, F' x ∈ Icc (-B) (-d))) :
    d*(t-s) ≤ |F t-F s| := by
  rcases hsgn with h|h
  · exact (signed_secant hst hF h).1.trans (le_abs_self _)
  · have H := (signed_secant hst hF h).2
    linarith only [H,neg_le_abs (F t-F s)]

end KAM.III
