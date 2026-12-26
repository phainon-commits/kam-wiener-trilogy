import KAM.I.GridBoxHol

/-! Comparison to the single-valued real lift, including the origin. -/
noncomputable section
namespace KAM.I.Shell.Box
open Newton Strip
open Wiener (X L1)
open scoped ComplexConjugate
variable {ω τ γ C r q ν A s : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b)

def input (_ : Box ω τ γ C r q ν A a b) (x y : ℝ) :=
  ((A*q)⁻¹*x) • a + ((A*ν)⁻¹*y) • b

theorem load_eq (x y : ℝ) : h.load x y = Jet.unpack r (h.input x y) := by
  rw [input,map_add,real_scalar,real_scalar]
  simp only [load,baseForce,shift,Complex.ofReal_mul,Complex.ofReal_inv]

theorem agree (hω : Irrational ω) (hs : 0 ≤ s) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 4) :
    h.output s x y = (actual ω r s (h.input x y)).val := by
  have hz : ‖(x:ℂ)‖ ≤ 2 := by simpa
  have hw : ‖(y:ℂ)‖ ≤ 4 := by simpa
  have ha := h.ready hz hw
  have hi := (h.base_estimate hz).2.2.2 (by simp [shift])
  have hreal := ha.produced.real (h.setup x y)
    (by rw [h.load_eq]; exact (Jet.unpack_real _ _).2) hi
  have hh := ha.sol
  rw [h.load_eq] at hh
  have he := actual_identify hω (radius_pos h.qpos).le hh hreal (h.poly hs hz hw).1
  unfold output
  rw [← he]
  exact Fit.chart_coeff _ _

theorem output_zero (hω : Irrational ω) (hs : 0 ≤ s) : h.output s 0 0 = 0 := by
  have he := h.agree hω hs (x := 0) (y := 0) (by simp) (by simp)
  simpa [input,actual_zero hω] using he

theorem real_point (hω : Irrational ω) (hs : 0 ≤ s) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : A*q*x ≤ 1/2) (hy' : A*ν*y ≤ 1/2) :
    h.output s (↑(A*q*x)) (↑(A*ν*y)) = (actual ω r s (x • a + y • b)).val := by
  have hp := h.pos
  have hq := h.qpos
  have hn := h.npos
  rw [h.agree hω hs,input,inv_mul_cancel_left₀ (by positivity : A*q ≠ 0),
    inv_mul_cancel_left₀ (by positivity : A*ν ≠ 0)]
  · rw [abs_of_nonneg (by positivity)];linarith
  · rw [abs_of_nonneg (by positivity)];linarith

end KAM.I.Shell.Box
