import KAM.II.UniformBounds
import KAM.II.EffectiveBase

/-! Finite search cutoffs for both the sharp comparison and the
polynomial recovery procedure. -/
noncomputable section
namespace KAM.II.Window
open KAM.I
open Wiener (X proj)
variable {ω τ γ C r s t : ℝ} {N : ℕ} {g : X} (w : Window ω N)

def limit (A t : ℝ) := 2*w.cutoff A*t^(-1/(2*A))

theorem large (h : Assumptions ω τ γ r s) (a : Shell.Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ Shell.small τ C r) (ht1 : t ≤ 1)
    (hg : ‖g‖ ≤ t) (hp : proj N g = g) (i : Hidden N) (hi : w.limit (r-s) t ≤ i.L) :
    ‖Hidden.v ω r s g i‖ ≤ rho ω (r-s) N +
      uniformCost τ γ C r s*t*rho ω (r-s) N := by
  have ha : 0 < r-s := by linarith [h.weight]
  have hx := w.cutoff_pos (r-s)
  have ht₂ : 1 ≤ t^(-1/(2*(r-s))) := by
    rw [← Real.rpow_zero t]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hw : w.Far (r-s) i.L :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 2*w.cutoff (r-s)) ht₂).trans hi
  have hi' : w.cutoff (r-s)*t^(-1/(2*(r-s))) ≤ i.L :=
    (mul_le_mul_of_nonneg_right (by linarith : w.cutoff (r-s) ≤ 2*w.cutoff (r-s))
      (by positivity)).trans hi
  exact (hw.terminal h a ht hs hg (observed_embed hp i) i.unit (hw.beyond h ht hi')).trans
    (add_le_add le_rfl (pay h ht (far_le ..)))

def Wfactor := 2*(1+(2*Real.pi)^2)
def Wsmall := (Wfactor⁻¹)^2

theorem Wfactor_pos : 0 < Wfactor := by unfold Wfactor; positivity
theorem Wsmall_pos : 0 < Wsmall := by have := Wfactor_pos; unfold Wsmall; positivity

theorem Wfactor_bound (h : Assumptions ω τ γ r s) (ht : 0 < t)
    (ht1 : t ≤ 1) (ht2 : t ≤ Wsmall) :
    Wfactor*t^(-1/(2*(r-s)))*t ≤ 1 := by
  have hc := Wfactor_pos
  have ha : 0 < 2*(r-s) := by linarith [h.weight]
  have he : (-1:ℝ)/2 ≤ -1/(2*(r-s)) := by
    rw [le_div_iff₀ ha]
    linarith [h.weight]
  have hu := Real.rpow_le_rpow_of_exponent_ge ht ht1 he
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) ht.le).trans
  have hx : t^((-1:ℝ)/2)*t ≤ Wfactor⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← Real.rpow_two (t^_),← Real.rpow_mul ht.le,
      show (-1:ℝ)/2*2 = -1 by norm_num,Real.rpow_neg_one, sq t,← mul_assoc,
      inv_mul_cancel₀ ht.ne',one_mul]
    exact ht2
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx hc.le).trans_eq (mul_inv_cancel₀ hc.ne')

theorem limit_W (h : Assumptions ω τ γ r s) (ht : 0 < t)
    (ht1 : t ≤ 1) (ht2 : t ≤ Wsmall) :
    w.limit (r-s) t ≤ w.W t := by
  apply le_trans _ (w.W_div t)
  rw [le_div_iff₀ ht,limit]
  have hx := mul_le_mul_of_nonneg_right (Wfactor_bound h ht ht1 ht2) w.Qpos.le
  rw [Wfactor] at hx
  have hb := mul_le_mul_of_nonneg_right (w.cutoff_Q h)
    (show 0 ≤ 2*t^(-1/(2*(r-s)))*t by positivity)
  linarith only [hx,hb]

theorem large_W (h : Assumptions ω τ γ r s) (a : Shell.Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ Shell.small τ C r) (ht1 : t ≤ 1) (ht2 : t ≤ Wsmall)
    (hg : ‖g‖ ≤ t) (hp : proj N g = g) (i : Hidden N) (hi : w.W t < i.L) :
    ‖Hidden.v ω r s g i‖ ≤ rho ω (r-s) N +
      uniformCost τ γ C r s*t*rho ω (r-s) N :=
  w.large h a ht hs ht1 hg hp i ((w.limit_W h ht ht1 ht2).trans (Nat.cast_le.mpr hi.le))

end KAM.II.Window
