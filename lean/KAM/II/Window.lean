import KAM.II.Base
import KAM.I.SaturationTail

/-! The pair bracketing eight times the first hidden frequency. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

structure Window (ω : ℝ) (N : ℕ) where
  u : CF.Pair ω
  lo : u.q ≤ 8*(N+1)
  hi : 8*(N+1) < u.Q
  genuine : ∃ hw : Irrational ω, ∃ n : ℕ, u = CF.pair hw n

variable {ω τ γ r s A : ℝ} {N : ℕ}

theorem window_exists (hw : Irrational ω) (N : ℕ) : Nonempty (Window ω N) := by
  obtain ⟨i,hi,hj⟩ := CF.bracket hw (k := 8*(N+1)) (by omega)
  exact ⟨CF.pair hw i,hi,hj,hw,i,rfl⟩

def window (hw : Irrational ω) (N : ℕ) : Window ω N :=
  Classical.choice (window_exists hw N)

theorem first_pos (N : ℕ) : 0 < (N:ℝ)+1 := by positivity
theorem first_ge (N : ℕ) : 1 ≤ (N:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) N]

namespace Window
variable (w : Window ω N)

abbrev P := w.u.q
abbrev Q := w.u.Q

theorem Ppos : 0 < (w.P:ℝ) := w.u.qpos
theorem Qpos : 0 < (w.Q:ℝ) := w.u.Qpos
theorem Pge : 1 ≤ (w.P:ℝ) := by exact_mod_cast w.u.hq
theorem P_le : (w.P:ℝ) ≤ 8*(N+1:ℝ) := by exact_mod_cast w.lo
theorem Q_gt : 8*(N+1:ℝ) < w.Q := by exact_mod_cast w.hi
theorem Q_ge : (N:ℝ)+1 ≤ w.Q := by linarith [w.Q_gt,first_pos N]
theorem strict : w.P < w.Q := lt_of_le_of_lt w.lo w.hi

theorem chord_min {i : ℕ} (hi : 0 < i) (hiQ : i < w.Q) :
    2 ≤ (w.Q:ℝ) * chord ω i :=
  (w.u.chord_pair w.strict).1.trans
    (mul_le_mul_of_nonneg_left (w.u.chord_best w.strict hi hiQ) w.Qpos.le)

theorem inv_below {i : ℕ} (hi : 0 < i) (hiQ : i < w.Q) :
    (chord ω i)⁻¹ ≤ w.Q := by
  have hl := w.chord_min hi hiQ
  have hp := pos_of_mul_pos_right (show 0 < (w.Q:ℝ) * chord ω i by linarith) w.Qpos.le
  exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)

theorem Q_upper (h : Assumptions ω τ γ r s) :
    (w.Q:ℝ) ≤ (2*Real.pi/γ)*(w.P:ℝ)^τ := by
  have hi := h.divisor w.P (by exact_mod_cast (Nat.ne_of_gt w.u.hq))
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ h.pos]
  calc
    _ ≤ (w.Q:ℝ) * (chord ω w.P * (w.P:ℝ)^τ) := mul_le_mul_of_nonneg_left hi w.Qpos.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (w.u.chord_pair w.strict).2 (Real.rpow_nonneg w.Ppos.le _)

end Window
end KAM.II
