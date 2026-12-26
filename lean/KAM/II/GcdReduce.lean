import KAM.II.GcdReduceOld

/-! Denominator reduction of the singleton envelope, uniformly in the rotation. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
namespace GcdReduce
variable {ω τ γ r s t B : ℝ} {N : ℕ}

theorem absorb (h : Assumptions ω τ γ r s) (w : Window ω N)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : 1 ≤ B)
    (hc : Real.sqrt (remainder γ r) * gainCost (r-s) ≤ B) :
    w.envelope (r-s) t (singleMaximum ω r w.P N) ≤
      B*w.envelope (r-s) t (denominatorMaximum h.irr r w.P N) := by
  have he := w.envelope_pos h t (denominatorMaximum h.irr r w.P N)
  have hu := le_mul_of_one_le_left he.le hb
  apply ((w.envelope_mono (r-s) ht.le) (raw h w)).trans
  rcases max_choice (denominatorMaximum h.irr r w.P N)
      (remainder γ r*(w.P:ℝ)^2/((N:ℝ)+1)) with hx|hx
  · rw [hx]
    exact hu
  rw [hx]
  refine max_le ((w.rho_envelope ..).trans hu) ?_
  have ha := first_pos N
  have hp := w.Ppos
  have hd := rem_pos h.pos r
  have hm : t*((N:ℝ)+1)*(remainder γ r * (w.P:ℝ)^2 / ((N:ℝ)+1)) ≤
      remainder γ r*(w.P:ℝ)^2 := by
    rw [mul_assoc t, mul_div_cancel₀ _ ha.ne']
    exact mul_le_of_le_one_left (by positivity) ht'
  have hh := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul hd.le,Real.sqrt_sq hp.le] at hh
  have hs := gain_pos w.Ppos w.Qpos (first_pos N) (r-s)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hs.le) hp.le).trans
  rw [← mul_assoc,mul_div_cancel_right₀ _ hp.ne',mul_comm]
  apply (mul_le_mul_of_nonneg_left (w.gain_rho h) (Real.sqrt_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul hc (w.rho_envelope ..) (h.rho_pos N).le (zero_le_one.trans hb)

theorem reverse (h : Assumptions ω τ γ r s) (w : Window ω N)
    (ht : 0 < t) (hb : 1 ≤ B) (hc : 2*Real.pi ≤ B) :
    w.envelope (r-s) t (denominatorMaximum h.irr r w.P N) ≤
      B*w.envelope (r-s) t (singleMaximum ω r w.P N) := by
  have he := w.envelope_pos h t (singleMaximum ω r w.P N)
  have hu := le_mul_of_one_le_left he.le hb
  refine max_le ((w.rho_envelope ..).trans hu) ?_
  have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (upper h.irr r w.P N)
    (mul_pos ht (first_pos N)).le)
  rw [mul_left_comm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at hh
  have hs := gain_pos w.Ppos w.Qpos (first_pos N) (r-s)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hs.le) w.Ppos.le).trans
  rw [mul_left_comm, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (w.gain_envelope ..)
    (by positivity : 0 ≤ 2*Real.pi)).trans (mul_le_mul_of_nonneg_right hc he.le)

end GcdReduce

theorem gcd_reduction (τ γ r s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ω : ℝ} {N : ℕ} {t : ℝ}
      (h : Assumptions ω τ γ r s) (w : Window ω N), 0 < t → t ≤ 1 →
      w.envelope (r-s) t (singleMaximum ω r w.P N) ≤
        B*w.envelope (r-s) t (denominatorMaximum h.irr r w.P N) ∧
      w.envelope (r-s) t (denominatorMaximum h.irr r w.P N) ≤
        B*w.envelope (r-s) t (singleMaximum ω r w.P N) := by
  let B := max 1 (max (2*Real.pi) (Real.sqrt (GcdReduce.remainder γ r)*gainCost (r-s)))
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨B,zero_lt_one.trans_le hb,?_⟩
  intro ω N t h w ht ht'
  exact ⟨GcdReduce.absorb h w ht ht' hb (le_max_of_le_right (le_max_right _ _)),
    GcdReduce.reverse h w ht hb (le_max_of_le_right (le_max_left _ _))⟩

end KAM.II
