import KAM.I.JacobiWave
import KAM.I.ShellRates

/-! Transported waves on the actual mixed real and complex shell domains. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton
open scoped ComplexConjugate

variable {ω τ γ C r : ℝ} {f : Strip.Seq} {z θ : ℂ} {n : ℕ}

theorem Regime.previous_height (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    {w : ℂ} (hw : |w.im| < radius (level n)) :
    |(eval (branch ω τ C r f z n) w).im| ≤ 1 / level n := by
  obtain ⟨hu,hr⟩ := h.at_level d hz
  have hs := hu.solution
  have hb := hu.slope
  have hl := level_pos n
  rw [show radius (level n / 2) = 2*radius (level n) by unfold radius; ring] at hs hb
  have hx : |w.im| < 2 * radius (level n) := by linarith [radius_pos hl]
  rcases hz with ⟨hz,_⟩ | hz
  · have ht := real_height hs (hr hz) hx
    rw [Newton.lift,Complex.add_im] at ht
    unfold radius at hw
    rw [show (1/16:ℝ)/level n = (1/level n)/16 by ring] at hw
    rw [abs_le] at ht ⊢
    constructor <;> linarith [le_abs_self w.im,neg_le_abs w.im,abs_nonneg w.im]
  have he := (norm_by_derivative hs.deriv hs.normalized).trans hb
  have hj := mul_le_of_le_one_right (mul_nonneg (K_pos τ h.positive r).le (norm_nonneg z))
    (d.cut_mem n).2
  refine (Complex.abs_im_le_norm _).trans ((hs.mem.eval_bound hx.le).trans
    (he.trans (hj.trans ?_)))
  rw [le_div_iff₀ hl,mul_assoc]
  rw [le_div_iff₀ hl] at hz
  exact (small_product h.tau h.positive hz).2.trans (by norm_num)

theorem Regime.shell_height (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    (hc : ‖θ‖ ≤ 2) {w : ℂ} (hw : |w.im| < radius (level n)) :
    |(eval (Shell.last ω τ C r n f z θ) w).im| ≤ 2 / level n := by
  have hh := h.last d hz hc
  have ht := h.previous_height d hz hw
  have hi := (h.change_mem d hz hc).1
  have hk := mul_nonneg (K_pos τ h.positive r).le (norm_nonneg z)
  have hm : charge r n f ≤ 1 := by
    linarith [d.split n,(d.cut_mem (n+1)).2,spent_nonneg r n f]
  have he := (outlay_le (level_ge n) h.positive h.smooth (norm_nonneg z)
    (charge_nonneg r n f)).trans ((mul_le_of_le_one_right hk hm).trans
      (small_product h.tau h.positive (hz.le h.positive)).2)
  have hl := level_pos n
  have hs := (hi.eval_bound hw.le).trans (hh.2.size_le.trans
    (mul_le_of_le_one_right (delta_pos hl).le (he.trans (by norm_num))))
  have hb := (Complex.abs_im_le_norm _).trans hs
  have hv := hh.1.solution.mem
  have hu := (h.at_level d hz).1.solution.mem
  have hr : radius (level n) ≤ radius (level n/2) :=
    div_le_div_of_nonneg_left (by norm_num) (half_pos hl) (by linarith)
  unfold incrementAt Shell.last at hb
  rw [hv.eval_sub (hu.restrict hr).1 hw.le, Complex.sub_im,
    delta, show (1/224:ℝ)/level n = (1/level n)/224 by ring] at hb
  unfold Shell.last
  rw [show (2:ℝ)/level n = 2*(1/level n) by ring]
  rw [abs_le] at ht hb ⊢
  constructor <;> linarith [one_div_pos.mpr hl]

theorem Regime.wave_bound (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    (hc : ‖θ‖ ≤ 2) {p : ℤ} (hp : |(p:ℝ)| ≤ level n) :
    ∀ w : ℂ, |w.im| < radius (level n) →
      ‖wave p (eval (Shell.last ω τ C r n f z θ) w)‖ ≤ Real.exp (4*Real.pi) := by
  intro w hw
  have hl := level_pos n
  refine (wave_norm (h.shell_height d hz hc hw) p).trans ?_
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 2*Real.pi*(2/level n))).trans_eq ?_
  field_simp
  ring

theorem Regime.wave_slope (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    (hc : ‖θ‖ ≤ 2) {ν : ℝ} (hν : 0 < ν) (hx : ‖z‖ * ν ≤ 1) :
    size (radius (level n)) (D (Shell.last ω τ C r n f z θ)) ≤ K τ C r / ν := by
  have hk := (K_pos τ h.positive r).le
  have hb := mul_le_of_le_one_right (mul_nonneg hk (norm_nonneg z)) (d.cut_mem (n+1)).2
  refine ((h.last d hz hc).1.slope.trans hb).trans ?_
  rw [le_div_iff₀ hν,mul_assoc]
  exact mul_le_of_le_one_right hk hx

end KAM.I.Shell
