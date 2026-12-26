import KAM.II.FixedCap

/-! The last eligible convergent has index at most N. The list retains
the possible repeated initial denominator, and uses zero for absent entries. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
variable {ω r : ℝ} {N P i : ℕ}

def denominatorRow (hw : Irrational ω) (r : ℝ) (P N j : ℕ) : ℝ :=
  if CF.den hw j ≤ N then
    (Nat.gcd (CF.den hw j) P : ℝ)^2 * (CF.pair hw j).W r else 0

def denominatorMaximum (hw : Irrational ω) (r : ℝ) (P N : ℕ) : ℝ :=
  ⨆ j : Fin (N+1), denominatorRow hw r P N j.val

namespace GcdReduce

theorem single_le (ω r : ℝ) (P : ℕ) (hi : i ≤ N) :
    singletonWeight ω r P i ≤ singleMaximum ω r P N :=
  le_ciSup (Set.finite_range (fun i : Fin (N+1) => singletonWeight ω r P i.val)).bddAbove
    ⟨i,Nat.lt_succ_of_le hi⟩

theorem single_nonneg (ω r : ℝ) (P N : ℕ) : 0 ≤ singleMaximum ω r P N :=
  (mul_nonneg (sq_nonneg _) (K_nonneg ω r 0)).trans (single_le ω r P (Nat.zero_le N))

theorem row_nonneg (hw : Irrational ω) (r : ℝ) (P N j : ℕ) :
    0 ≤ denominatorRow hw r P N j := by
  unfold denominatorRow
  split
  · exact mul_nonneg (sq_nonneg _) ((CF.pair hw j).W_pos r).le
  · exact le_rfl

theorem row_in (hw : Irrational ω) (r : ℝ) (P : ℕ) (hi : i ≤ N) :
    denominatorRow hw r P N i ≤ denominatorMaximum hw r P N :=
  le_ciSup (Set.finite_range (fun j : Fin (N+1) => denominatorRow hw r P N j.val)).bddAbove
    ⟨i,Nat.lt_succ_of_le hi⟩

theorem nonneg (hw : Irrational ω) (r : ℝ) (P N : ℕ) :
    0 ≤ denominatorMaximum hw r P N :=
  (row_nonneg hw r P N 0).trans (row_in hw r P (Nat.zero_le N))

theorem row_le (hw : Irrational ω) (r : ℝ) (P : ℕ) (hi : CF.den hw i ≤ N) :
    (Nat.gcd (CF.den hw i) P : ℝ)^2 * (CF.pair hw i).W r ≤ denominatorMaximum hw r P N := by
  have he : i ≤ N := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact (CF.den_gt hw i).trans_le hi
  simpa only [denominatorRow,if_pos hi] using row_in hw r P he

theorem ge_one (hw : Irrational ω) (r : ℝ) (P : ℕ) (hn : 0 < N) :
    1 ≤ denominatorMaximum hw r P N := by
  have h := row_le hw r P (i:=0) (by rw [CF.den_zero]; exact hn : CF.den hw 0 ≤ N)
  have he : (CF.pair hw 0).q = 1 := rfl
  simp only [CF.den_zero,Nat.gcd_one_left,CF.Pair.W,he,Nat.cast_one,one_pow,Real.one_rpow,
    one_mul] at h
  exact (one_le_pow₀ (show 1 ≤ ((CF.pair hw 0).Q:ℝ) by
    exact_mod_cast (CF.pair hw 0).hq.trans (CF.pair hw 0).hQ)).trans h

theorem at_zero (hw : Irrational ω) (r : ℝ) (P : ℕ) :
    denominatorMaximum hw r P 0 = 0 ∧ singleMaximum ω r P 0 = 0 := by
  constructor
  · refine le_antisymm (ciSup_le ?_) (nonneg hw r P 0)
    intro i
    simp [denominatorRow]
  · refine le_antisymm (ciSup_le ?_) (single_nonneg ω r P 0)
    intro i
    simp [singletonWeight,K_zero]

theorem upper (hw : Irrational ω) (r : ℝ) (P N : ℕ) :
    denominatorMaximum hw r P N ≤ (2*Real.pi)^2 * singleMaximum ω r P N := by
  apply ciSup_le
  intro j
  unfold denominatorRow
  split
  · rename_i hj
    apply (mul_le_mul_of_nonneg_left (Fixed.all_W hw r j.val) (sq_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (single_le ω r P hj) (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (single_nonneg ..)

end GcdReduce
end KAM.II
