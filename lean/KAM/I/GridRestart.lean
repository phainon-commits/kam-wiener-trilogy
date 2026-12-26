import KAM.I.GridSeed

/-! Uniform scale for the last Newton restart on the bidisk. -/
noncomputable section
namespace KAM.I.Shell.Box
open Newton Strip
open Wiener (X)
variable {ω τ γ C r q ν A : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b)

theorem setup (z w : ℂ) :
    Setup ω τ γ C (radius q) (delta q) (err r q (amount A ν) 1) (h.load z w) :=
  h.reg.setup (by linarith [h.hq]) h.positive.le h.budget zero_le_one le_rfl (h.total_force z w)

structure Ready (h : Box ω τ γ C r q ν A a b) (z w : ℂ) (v : Strip.Seq) : Prop where
  sol : Solution ω (radius q) (h.load z w) v
  produced : Produced ω τ C (radius q) (delta q) (err r q (amount A ν) 1)
    (h.load z w) (h.initial z) v
  sup : size (radius q) v ≤ 2/q
  slope : size (radius q) (D v) ≤ K τ C r / ν

open Classical in
def liftSeq (h : Box ω τ γ C r q ν A a b) (z w : ℂ) : Strip.Seq :=
  if h' : ∃ v, Ready h z w v then h'.choose else 0

theorem ready {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 4) : Ready h z w (h.liftSeq z w) := by
  suffices hh : ∃ v, Ready h z w v by rw [liftSeq,dif_pos hh]; exact hh.choose_spec
  obtain ⟨hu,hsl,hm,_⟩ := h.base_estimate hz
  have hq := h.qpos
  have hp := radius_pos hq
  have hx := h.positive
  have hb := (small_product h.reg.tau h.reg.positive h.budget).2
  have he : outlay τ C r q (amount A ν) 1 ≤ K τ C r * amount A ν := by
    simpa using outlay_le (by linarith [h.hq] : 1 ≤ q) h.reg.positive
      h.reg.smooth hx.le zero_le_one
  have hs : State ω τ C (radius q) (delta q) (err r q (amount A ν) 1) (h.load z w) 0 (h.initial z) := by
    constructor
    · rw [width_init];exact h.approx hz hw
    · rw [width_init,Newton.budget,loss_zero,
        show errors τ C (delta q) (err r q (amount A ν) 1) 0 =
          err r q (amount A ν) 1 from rfl,bill τ C r _ _ hq]
      linarith
  obtain ⟨v,hv,ht,hsz,hd,_⟩ := (h.setup z w).solve hs
  rw [bill τ C r _ _ hq] at hsz hd
  have hi := hu.mem.restrict (show radius q ≤ 2*radius q by linarith)
  have hi' := hu.deriv.restrict (show radius q ≤ 2*radius q by linarith)
  have h1 := ((hv.mem.sub hi.1).1.add hi.1).2
  have h2 := ((hv.deriv.sub hi'.1).1.add hi'.1).2
  rw [sub_add_cancel] at h1 h2
  refine ⟨v,hv,ht,?_,?_⟩
  · have hstep := hsz.trans (mul_le_of_le_one_right (delta_pos hq).le
      (he.trans (hb.trans (by norm_num))))
    have hδ : delta q ≤ 1/q := div_le_div_of_nonneg_right (by norm_num) hq.le
    rw [show 2/q=1/q+1/q by ring]
    exact h1.trans (add_le_add (hstep.trans hδ) (hi.2.trans hm))
  · have h3 := mul_le_mul_of_nonneg_left h.slope_budget (K_pos τ h.reg.positive r).le
    rw [← mul_div_assoc,mul_one] at h3
    linarith [hi'.2]

end KAM.I.Shell.Box
