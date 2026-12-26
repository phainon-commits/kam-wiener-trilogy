import KAM.II.GcdReduceRows

/-! The residual frequency contribution is harmless only after applying
the envelope. For regularity at least four it is already bounded by row one. -/
noncomputable section
namespace KAM.II.GcdReduce
open KAM.I KAM.I.Strip
variable {ω τ γ r s : ℝ} {N k : ℕ}

def remainder (γ r : ℝ) := (2*Real.pi/γ)^(5-r)

theorem rem_pos (hg : 0 < γ) (r : ℝ) : 0 < remainder γ r := by
  unfold remainder
  positivity

theorem pay (h : Assumptions ω τ γ r s) (w : Window ω N) (hr : r ≤ 4)
    (hk : 0 < k) (hn : k ≤ N) :
    (k:ℝ)^(4-r) ≤ remainder γ r * (w.P:ℝ)^2 / ((N:ℝ)+1) := by
  have ha : 0 ≤ 4-r := by linarith
  have hb : 0 ≤ 5-r := by linarith
  have he : τ*(5-r) ≤ 2 := by
    nlinarith only [sq_nonneg (τ-1),mul_le_mul_of_nonneg_left h.regular
      (zero_le_one.trans h.tau)]
  have hi : (k:ℝ) ≤ w.Q := (Nat.cast_le.mpr hn).trans
    ((le_add_of_nonneg_right zero_le_one).trans w.Q_ge)
  have ht := Real.rpow_le_rpow (by positivity : 0 ≤ (k:ℝ)) hi ha
  rw [le_div_iff₀ (first_pos N)]
  apply (mul_le_mul ht w.Q_ge (first_pos N).le (Real.rpow_nonneg w.Qpos.le _)).trans
  rw [← Real.rpow_add_one w.Qpos.ne',show 4-r+1 = 5-r by ring]
  apply (Real.rpow_le_rpow w.Qpos.le (w.Q_upper h) hb).trans
  have hg := h.pos
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg w.Ppos.le _),
    ← Real.rpow_mul w.Ppos.le]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le w.Pge he).trans_eq (Real.rpow_two _))
    (rem_pos hg _).le

theorem raw (h : Assumptions ω τ γ r s) (w : Window ω N) :
    singleMaximum ω r w.P N ≤ max (denominatorMaximum h.irr r w.P N)
      (remainder γ r * (w.P:ℝ)^2 / ((N:ℝ)+1)) := by
  apply ciSup_le
  intro i
  have hi := Nat.le_of_lt_succ i.isLt
  rcases Nat.eq_zero_or_pos i.val with he|hp
  · apply le_max_of_le_left
    simpa only [singletonWeight,he,K_zero,mul_zero] using nonneg h.irr r w.P N
  rcases rows h w.P hp hi with hd|hr
  · exact le_max_of_le_left hd
  rcases le_total r 4 with hu|hu
  · exact le_max_of_le_right (hr.trans (pay h w hu hp hi))
  · apply le_max_of_le_left
    have hf : 1 ≤ (i.val:ℝ) := by exact_mod_cast hp
    have hh := Real.rpow_le_rpow_of_exponent_le hf (show 4-r ≤ 0 by linarith)
    rw [Real.rpow_zero] at hh
    exact hr.trans (hh.trans (ge_one h.irr r w.P (hp.trans_le hi)))

end KAM.II.GcdReduce
