import KAM.II.Window
import KAM.I.Wiener

/-! Integer budget and positive-frequency supports for finite evaluation. -/
noncomputable section
namespace KAM.II
open KAM.I
open Wiener (X)

def Sparse (m : ℕ) (g : X) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ m ∧ ∀ j : ℕ, 0 < j → g.val j ≠ 0 → j ∈ S

theorem sparse_zero (m : ℕ) : Sparse m 0 := ⟨∅,by simp,by simp⟩

namespace Window
variable {ω t : ℝ} {N : ℕ} (w : Window ω N)

def W (w : Window ω N) (t : ℝ) : ℕ := ⌈(w.Q:ℝ)/t⌉₊+2

theorem W_ge (t : ℝ) : 2 ≤ w.W t := by unfold W;omega

theorem W_pos (t : ℝ) : 0 < (w.W t : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (w.W_ge t))

theorem W_div (t : ℝ) : (w.Q:ℝ)/t ≤ w.W t := by
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem W_mul (ht : 0 < t) : (w.Q:ℝ) ≤ w.W t * t := (div_le_iff₀ ht).mp (w.W_div t)

theorem W_Q (ht : 0 < t) (ht' : t ≤ 1) : w.Q ≤ w.W t := by
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (w.W_mul ht).trans (mul_le_of_le_one_right (w.W_pos t).le ht')

theorem W_N (ht : 0 < t) (ht' : t ≤ 1) : N+1 ≤ w.W t :=
  (show N+1 ≤ w.Q by unfold Q;have := w.hi;omega).trans (w.W_Q ht ht')

end Window
end KAM.II
