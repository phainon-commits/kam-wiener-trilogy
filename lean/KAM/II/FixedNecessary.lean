import KAM.II.FixedGrowth
import KAM.II.FixedCross

/-! Necessity uses a common fixed radius in the permitted interval.
A scaled floor stays in the block even if the crossing is close to Q. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

variable {t B : ℝ}

theorem near_rho (a : Assumptions ω τ γ r s) (n N : ℕ)
    (hx : (N:ℝ)+1 ≤ cross hw (r-s) n) :
    rho ω (r-s) N ≤ 2^(r-s)*gain (r-s) (P hw n) (Q hw n) ((N:ℝ)+1) := by
  have ha : 0 ≤ r-s := by linarith [a.weight]
  have he := gain_mono (first_pos N) hx ha (P hw n) (Q hw n)
  rw [gain_cross hw a.bdd ha] at he
  simpa only [max_eq_left he] using block_upper hw a n N

theorem squeeze_root {p g x X C Z : ℝ}
    (hp : 0 < p) (hg : 0 < g) (hx : 0 < x) (ht : 0 < t) (hc : 0 < C)
    (hl : X ≤ 32*x) (hv : g*Real.sqrt (t*x*C)/p ≤ Z*g) :
    X*C ≤ (32*Z^2/t)*p^2 := by
  rw [div_le_iff₀ hp,mul_comm Z g,mul_assoc g Z p] at hv
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_mul_le_mul_left hv hg) 2
  rw [Real.sq_sqrt (by positivity),mul_pow] at hs
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith only [hs,mul_le_mul_of_nonneg_right hl (mul_pos ht hc).le]

theorem necessary (a : Assumptions ω τ γ r s) (ht : 0 < t) (hb : 0 < B)
    (h : ∀ {N : ℕ} (w : Window ω N),
      w.envelope (r-s) t (w.baseWeight r) ≤ B*rho ω (r-s) N) :
    test hw (r-s) r := by
  have ha : 0 ≤ r-s := by linarith [a.weight]
  let Z := B*2^(r-s)
  refine ⟨max (32*growth γ) (32*Z^2/t), (mul_pos (by norm_num) (growth_pos γ)).trans_le
    (le_max_left _ _), fun n => ?_⟩
  rcases le_total (cross hw (r-s) n) (32*P hw n) with hl|hl
  · have h₁ := T_growth hw a n
    have h₂ := zero_le_one.trans (Tge hw r n)
    have hp := Ppos hw n
    exact (mul_le_mul hl h₁ h₂ (by positivity)).trans
      ((le_of_eq (show 32*P hw n*(growth γ*P hw n) = 32*growth γ*(P hw n)^2 by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  obtain ⟨N,w,he,hx,hy⟩ := crossing_integer hw a.bdd ha hl
  have hu := (w.gain_envelope (r-s) t (w.baseWeight r)).trans
    ((h w).trans (mul_le_mul_of_nonneg_left (near_rho hw a n N hx) hb.le))
  unfold Window.baseWeight Window.jumpWeight Window.P Window.Q at hu
  rw [he,← mul_assoc B] at hu
  have hh := squeeze_root (Ppos hw n) (gain_pos (Ppos hw n) (Qpos hw n)
    (first_pos N) (r-s)) (first_pos N) ht (zero_lt_one.trans_le (Tge hw r n)) hy hu
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Fixed
end KAM.II
