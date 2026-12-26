import KAM.II.WindowProfile

/-! A first multiple above the cutoff pays for the resonant term.
The next denominator pays for the other length scale. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def gainCost (A : ℝ) := 8^(A+2)*(2*Real.pi)^2
theorem gainCost_pos (A : ℝ) : 0 < gainCost A := by unfold gainCost; positivity

variable {ω τ γ r s P Q L A : ℝ} {N : ℕ}

theorem gain_pos (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (A : ℝ) :
    0 < gain A P Q L := by unfold gain; positivity

theorem gain_div (A P Q : ℝ) (hL : 0 < L) :
    gain A P Q L = (P*Q)^2 / L^(A+2) := by
  rw [gain,show -A-2 = -(A+2) by ring,Real.rpow_neg hL.le,div_eq_mul_inv]

theorem gain_scale {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (A P Q : ℝ) :
    gain A P Q x = (y/x)^(A+2)*gain A P Q y := by
  rw [gain_div _ _ _ hx,gain_div _ _ _ hy,Real.div_rpow hy.le hx.le]
  field_simp

namespace Window
variable (w : Window ω N)

theorem multiple :
    ∃ l : ℕ, 0 < l ∧ N < l*w.P ∧ (l:ℝ)*w.P ≤ 8*(N+1:ℝ) := by
  rcases le_total (N+1:ℝ) (w.P:ℝ) with he|he
  · exact ⟨1,one_pos,by rw [one_mul]; exact_mod_cast he,by simpa using w.P_le⟩
  obtain ⟨l,hl,ha,hb⟩ := first_multiple w.Ppos he
  exact ⟨l,hl,by exact_mod_cast ha,by linarith [first_pos N]⟩

theorem gain_multiple (A : ℝ) {l : ℕ} (hl : 0 < l) :
    gain A w.P w.Q ((l:ℝ)*w.P) = (l:ℝ)^(-(A+2))*w.u.W A := by
  have hP := w.Ppos
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  rw [gain,show -A-2 = -(A+2) by ring,Real.mul_rpow hp.le hP.le,
    show -(A+2)=-A-2 by ring,Real.rpow_sub hP,Real.rpow_two,CF.Pair.W]
  change _ = _ * ((w.P:ℝ)^(-A)*(w.Q:ℝ)^2)
  field_simp

theorem gain_rho (h : Assumptions ω τ γ r s) :
    gain (r-s) w.P w.Q ((N:ℝ)+1) ≤ gainCost (r-s)*rho ω (r-s) N := by
  obtain ⟨l,hl,hm,hg⟩ := w.multiple
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  have ht := mul_pos hp w.Ppos
  have hpow := Real.rpow_le_rpow (div_pos ht (first_pos N)).le
    ((div_le_iff₀ (first_pos N)).mpr hg) (show 0 ≤ (r-s)+2 by linarith [h.weight])
  rw [gain_scale (first_pos N) ht]
  refine (mul_le_mul_of_nonneg_right hpow (gain_pos w.Ppos w.Qpos ht _).le).trans ?_
  rw [w.gain_multiple _ hl,gainCost,mul_assoc ((8:ℝ)^(r-s+2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (w.u.W_le_K w.strict (r-s)) (by positivity :
    0 ≤ (l:ℝ)^(-((r-s)+2)))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((CF.multiple_K h.irr _ hl w.u.hq).trans (h.le_rho hm)) (sq_nonneg _)

theorem Q_rho (h : Assumptions ω τ γ r s) :
    (w.Q:ℝ)^(2-(r-s)) ≤ (2*Real.pi)^2*rho ω (r-s) N := by
  let v := w.u.step h.irr
  have hv : v.q < v.Q := w.u.step_strict h.irr
  have hu : N < v.q := lt_of_le_of_lt (by omega : N ≤ 8*(N+1)) w.hi
  refine le_trans ?_ ((v.W_le_K hv (r-s)).trans
    (mul_le_mul_of_nonneg_left (h.le_rho hu) (sq_nonneg _)))
  rw [show 2-(r-s) = -(r-s)+2 by ring,Real.rpow_add w.Qpos,Real.rpow_two,CF.Pair.W]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ w.Qpos.le (Nat.cast_le.mpr hv.le) 2) (Real.rpow_nonneg w.Qpos.le _)

end Window
end KAM.II
