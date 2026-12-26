import KAM.II.UniformPhase

/-! Column comparison for carriers at and above twice the comparison scale. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip
open Wiener (X proj)

def farCost (τ γ C r s : ℝ) :=
  4*diagonalCost τ γ C r s +
    transportCost r s (Shell.K τ C r) (phaseCost τ γ r s)

variable {ω τ γ C r s t : ℝ} {N L : ℕ} {f : X} {z : ℂ} {w : Window ω N}

theorem Far.diagonal (hw : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (a : Shell.Regime ω τ γ C r) (hf : ‖f‖ ≤ t) (hs : t ≤ Shell.small τ C r)
    (hp : proj L f = f) (hz : ‖z‖ = 1) :
    |‖column ω r s f (cosine L z hz)‖ -
      rho ω (r-s) N * centralValue ω r s N L (transported ω r s L f)| ≤
      2*diagonalCost τ γ C r s*t*rho ω (r-s) N := by
  apply (w.diagonal h a hw.nat hf hs hp hz).trans
  rw [mul_assoc (_ * t)]
  refine (mul_le_mul_of_nonneg_left (hw.budget h) (mul_nonneg
    (diagonalCost_nonneg a h.out) ((norm_nonneg _).trans hf))).trans_eq ?_
  ring

theorem Far.compare (hw : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (a : Shell.Regime ω τ γ C r) (ht : 0 < t) (hs : t ≤ Shell.small τ C r)
    (hL : N ≤ L) (hf : ‖f‖ ≤ t) (hp : proj L f = f) (hz : ‖z‖ = 1) :
    ‖column ω r s f (cosine L z hz)‖ ≤
      max (rho ω (r-s) N) ‖column ω r s (proj N f) (cosine L z hz)‖ +
        farCost τ γ C r s*t*rho ω (r-s) N := by
  have hg := (Wiener.proj_norm N f).trans hf
  have hq := proj_embed hL f
  obtain ⟨pf,lf⟩ := transported_phase h a hw.nat hf hs hp
  obtain ⟨pg,lg⟩ := transported_phase h a hw.nat hg hs hq
  obtain ⟨_,hd,hm⟩ := hw.project_phase h a hL hf hs hp
  have hu := hw.compare_value h ht (Shell.K_pos τ a.positive r).le
    (phaseCost_pos h).le lf lg pf pg hd hm
  have hr := h.rho_pos N
  have hv := mul_le_mul_of_nonneg_left hu hr.le
  rw [mul_add,mul_max_of_nonneg _ _ hr.le,mul_one] at hv
  have ht₁ := (abs_le.mp (hw.diagonal h a hf hs hp hz)).2
  have ht₂ := (abs_le.mp (hw.diagonal h a hg hs hq hz)).1
  have he := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (diagonalCost_nonneg a h.out))
    ht.le) hr.le
  unfold farCost
  have h₁ := le_max_left (rho ω (r-s) N) ‖column ω r s (proj N f) (cosine L z hz)‖
  have h₂ := le_max_right (rho ω (r-s) N) ‖column ω r s (proj N f) (cosine L z hz)‖
  rcases max_choice (rho ω (r-s) N)
      (rho ω (r-s) N*centralValue ω r s N L (transported ω r s L (proj N f)))
    with hx|hx <;> rw [hx] at hv <;> linarith only [hv,ht₁,ht₂,he,h₁,h₂]

theorem Far.terminal (hw : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (a : Shell.Regime ω τ γ C r) (ht : 0 < t) (hs : t ≤ Shell.small τ C r)
    (hf : ‖f‖ ≤ t) (hp : proj L f = f) (hz : ‖z‖ = 1) (hx : (w.xi (r-s) L)^2 ≤ t) :
    ‖column ω r s f (cosine L z hz)‖ ≤ rho ω (r-s) N +
      farCost τ γ C r s*t*rho ω (r-s) N := by
  have hk := (Shell.K_pos τ a.positive r).le
  obtain ⟨pf,lf⟩ := transported_phase h a hw.nat hf hs hp
  have hu := (hw.cutoff_value h ht hk lf pf hx).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (transportCost_ge r s hk (phaseCost_pos h).le) ht.le))
  have hr := h.rho_pos N
  have hv := mul_le_mul_of_nonneg_left hu hr.le
  have ht₁ := (abs_le.mp (hw.diagonal h a hf hs hp hz)).2
  have he := mul_nonneg (mul_nonneg (diagonalCost_nonneg a h.out) ht.le) hr.le
  unfold farCost
  linarith only [hv,ht₁,he]

end KAM.II.Window
