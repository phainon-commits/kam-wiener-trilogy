import KAM.II.PhaseEnergy

/-! A one-sided estimate for a near-maximal Fourier coefficient.
Extrapolate the two unit phases along their chord, then estimate a
single coefficient by the real-axis supremum. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

theorem unit_extrapolate {z y : ℂ} (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) (c : ℝ) :
    ‖((1+c:ℝ):ℂ)*z-(c:ℂ)*y‖^2 = 1+c*(1+c)*‖z-y‖^2 := by
  have h₁ : ‖z‖^2 = 1 := by rw [hz,one_pow]
  have h₂ : ‖y‖^2 = 1 := by rw [hy,one_pow]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at h₁ h₂ ⊢
  linear_combination (1+c)*h₁ - c*h₂

variable {f g : Strip.Seq} {D c : ℝ}

theorem NearPhase.project (h : NearPhase f g D) (hf : Phase f) (hg : Phase g)
    (hc : 0 ≤ c) (i : ℕ) :
    c*(‖f i‖-‖g i‖) ≤ 1-‖f i‖+c*(1+c)*D^2 := by
  let F := ((1+c:ℝ):ℂ) • f - (c:ℂ) • g
  have hm : Mem 0 F := ((hf.mem.scale _).1.sub (hg.mem.scale _).1).1
  have hu (x : ℝ) : ‖eval F x‖ ≤ 1+c*(1+c)*D^2 := by
    unfold F
    rw [((hf.mem.scale _).1).eval_sub (hg.mem.scale _).1 (by simp),eval_scale,eval_scale]
    apply le_of_sq_le_sq _ (by positivity)
    rw [unit_extrapolate (hf.unit x) (hg.unit x)]
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
      (show 0 ≤ c*(1+c) by positivity)
    nlinarith only [hb,sq_nonneg (c*(1+c)*D^2),show 0 ≤ c*(1+c)*D^2 by positivity]
  have he := (norm_sub_norm_le (((1+c:ℝ):ℂ)*f i) ((c:ℂ)*g i)).trans
    (axis_point hm (by positivity) hu i)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1+c)] at he
  linarith only [he]

theorem NearPhase.deficit {ξ t C B : ℝ} (h : NearPhase f g D)
    (hf : Phase f) (hg : Phase g) (i : ℕ) (ht : 0 < t) (hx : t ≤ ξ^2)
    (he : 1-‖f i‖ ≤ C*ξ^2) (hd : 0 ≤ ξ*D) (hs : ξ*D ≤ B*t) :
    ‖f i‖-‖g i‖ ≤ (C+2*B^2)*t := by
  let c := ξ^2/t
  have hc : 1 ≤ c := (one_le_div ht).mpr hx
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hct : c*t=ξ^2 := div_mul_cancel₀ _ ht.ne'
  have hb : c*D^2 ≤ B^2*t := by
    apply le_of_mul_le_mul_right _ ht
    have hu := pow_le_pow_left₀ hd hs 2
    rw [mul_pow,mul_pow] at hu
    rw [← hct] at hu
    nlinarith only [hu]
  have hsum : (1+c)*D^2 ≤ 2*(B^2*t) := by
    nlinarith only [hb,mul_le_mul_of_nonneg_right hc (sq_nonneg D)]
  apply le_of_mul_le_mul_left _ hc'
  apply (h.project hf hg hc'.le i).trans
  rw [← hct] at he
  linarith only [he,mul_le_mul_of_nonneg_left hsum hc'.le]

end KAM.II
