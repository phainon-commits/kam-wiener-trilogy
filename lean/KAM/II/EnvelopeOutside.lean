import KAM.II.EnvelopeScale

/-! The full column and the projected mass away from the active block. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

def outsideCost (A : ℝ) := 2+2*gainCost A+8^A*(2*Real.pi)^2+gainCost A
theorem outsideCost_pos (A : ℝ) : 0 < outsideCost A := by
  have := gainCost_pos A
  unfold outsideCost
  positivity

variable {ω τ γ r s A x P Q : ℝ} {N L : ℕ}

theorem gain_count (hx : 0 < x) (hp : 0 < P) (Q A : ℝ) :
    gain A P Q x * (2*x/P+1) ≤ 2*gain A P Q x + Q^2*x^(-A) := by
  rw [gain_bill hx]
  have he : Q^2*x^(-A)*(P/x)^2*(2*x/P+1) =
      Q^2*x^(-A)*(2*(P/x)+(P/x)^2) := by field_simp
  rw [he]
  linarith only [mul_nonneg (show 0 ≤ Q^2*x^(-A) by positivity) (sq_nonneg (P/x-1))]

variable (w : Window ω N)

theorem bill_large (h : Assumptions ω τ γ r s) (hx : 0 < x) (hq : (w.Q:ℝ) ≤ 8*x) :
    (w.Q:ℝ)^2*x^(-(r-s)) ≤ 8^(r-s)*(2*Real.pi)^2*rho ω (r-s) N := by
  have ha : 0 ≤ r-s := by linarith [h.weight]
  have hp := w.Qpos
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (w.Q_rho h) (by positivity))
  rw [Real.rpow_sub hp,Real.rpow_two,Real.rpow_neg hx.le,← div_eq_mul_inv,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := Real.rpow_le_rpow hp.le hq ha
  rw [Real.mul_rpow (by norm_num) hx.le] at hu
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)

theorem bill_outside (h : Assumptions ω τ γ r s) (hN : N < L)
    (hn : ¬w.InRange (r-s) L) :
    (w.Q:ℝ)^2*(L:ℝ)^(-(r-s)) ≤
      (1+8^(r-s)*(2*Real.pi)^2+gainCost (r-s))*rho ω (r-s) N := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have hb := h.rho_pos N
  have hg := gainCost_pos (r-s)
  have hc : 0 < 8^(r-s)*(2*Real.pi)^2 := by positivity
  by_cases hp : w.P ≤ L
  · by_cases hq : 8*L < w.Q
    · have hu : (w.Q:ℝ)^2 ≤ rho ω (r-s) N*(L:ℝ)^(r-s) :=
        le_of_not_gt fun he => hn ⟨hN,hp,hq,he⟩
      rw [Real.rpow_neg hl.le,← div_eq_mul_inv]
      apply ((div_le_iff₀ (by positivity)).mpr hu).trans
      exact le_mul_of_one_le_left hb.le (by linarith)
    apply (w.bill_large h hl (by exact_mod_cast Nat.le_of_not_lt hq)).trans
    exact mul_le_mul_of_nonneg_right (by linarith) hb.le
  have ht : 1 ≤ (w.P:ℝ)/L := (one_le_div hl).mpr
    (Nat.cast_le.mpr (Nat.le_of_not_ge hp))
  have he := w.gain_any h (show (N:ℝ)+1 ≤ L by exact_mod_cast hN)
  rw [gain_bill hl] at he
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)).trans
    (he.trans (mul_le_mul_of_nonneg_right (by linarith) hb.le))

theorem outside (h : Assumptions ω τ γ r s) (hN : N < L) (hn : ¬w.InRange (r-s) L) :
    (L:ℝ)^(-(r-s))*w.budget τ (r-s) L ≤ outsideCost (r-s)*rho ω (r-s) N ∧
    gain (r-s) w.P w.Q L * (2*(L:ℝ)/w.P+1) ≤ outsideCost (r-s)*rho ω (r-s) N := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have hb := h.rho_pos N
  have hg := mul_pos (gainCost_pos (r-s)) hb
  have he := w.bill_outside h hN hn
  have hh := w.gain_any h (show (N:ℝ)+1 ≤ L by exact_mod_cast hN)
  unfold outsideCost
  constructor
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hl.le _)).trans
    have hm : (L:ℝ)^(-(r-s)) * (rho ω (r-s) N*(L:ℝ)^(r-s)) = rho ω (r-s) N := by
      rw [mul_left_comm,← Real.rpow_add hl,neg_add_cancel,Real.rpow_zero,mul_one]
    rw [mul_add,hm]
    linarith only [he,hg]
  exact (gain_count hl w.Ppos _ _).trans (by linarith only [he,hh,hb])

end KAM.II.Window
