import KAM.I.JacobiWaveData
import KAM.I.GridActual

/-! Independent low and high radii for real-cosine tests. -/
noncomputable section
namespace KAM.I.Shell
open Newton Strip
open Wiener (X L1)

structure Box (ω τ γ C r q ν A : ℝ) (a b : X) : Prop where
  reg : Regime ω τ γ C r
  hq : 2 ≤ q
  low : 1 ≤ ν
  high : ν ≤ q
  pos : 0 < A
  small₁ : 4/A ≤ small τ C r
  small₂ : 8/A ≤ 1
  unit : ‖a‖ ≤ 1
  base : cut 1 (Jet.unpack r a) = Jet.unpack r a
  band : Band r q 1 (Jet.unpack r b)

namespace Box

def amount (A ν : ℝ) := 4/(A*ν)
def shift (A q : ℝ) (z : ℂ) := ((A*q:ℝ):ℂ)⁻¹*z

variable {ω τ γ C r q ν A : ℝ} {a b : X} (h : Box ω τ γ C r q ν A a b)
include h

theorem qpos : 0 < q := by linarith [h.hq]
theorem npos : 0 < ν := by linarith [h.low]
theorem positive : 0 < amount A ν := by
  have := h.npos
  have := h.pos
  unfold amount
  positivity

theorem budget : amount A ν ≤ small τ C r := by
  rw [amount,← div_div]
  have hp := h.pos
  exact (div_le_self (by positivity) h.low).trans h.small₁

theorem slope_budget : 2*amount A ν ≤ 1/ν := by
  rw [amount,← div_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [h.small₂,show 2*(4/A)=8/A by ring]) h.npos.le

theorem low_budget {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖shift A q z‖ ≤ amount A ν ∧ ‖shift A q z‖ * q ≤ small τ C r := by
  have hp := h.pos
  have hq := h.qpos
  have hn := h.npos
  rw [shift,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul,← div_div]
  have hl := div_le_div_of_nonneg_right (hz.trans (by norm_num : (2:ℝ) ≤ 4)) hp.le
  constructor
  · rw [amount,← div_div]
    exact (div_le_div_of_nonneg_right hl hq.le).trans
      (div_le_div_of_nonneg_left (by positivity) hn h.high)
  · rw [div_mul_cancel₀ _ hq.ne']
    exact hl.trans h.small₁

theorem high_budget {z : ℂ} (hz : ‖z‖ ≤ 4) :
    ‖shift A ν z‖ ≤ amount A ν := by
  have hp := h.pos
  have hn := h.npos
  rw [shift,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hz (by positivity)

theorem low_allowed {z : ℂ} (hz : ‖z‖ ≤ 2) :
    Allowed τ C r 1 (shift A q z) := by
  apply Or.inr
  rw [level,pow_one,le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_left h.hq (norm_nonneg _)).trans (h.low_budget hz).2

end Box
end KAM.I.Shell
