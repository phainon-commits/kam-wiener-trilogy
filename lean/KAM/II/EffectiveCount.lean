import KAM.II.EffectiveSlots

/-! Cardinality of the full list of arithmetic candidates, including invalid codes. -/
noncomputable section
namespace KAM.II.Effective

abbrev Grid (N D m W : ℕ) := Code N D m × Fin (W+1) × Phase D

theorem grid_card (N D m W : ℕ) :
    Fintype.card (Grid N D m W) =
      ((N+1) * ((D+1) * ((2*D+1)*(2*D+1))))^m * ((W+1)*((2*D+1)*(2*D+1))) := by
  simp [Grid,Code,Slot,Phase]

theorem grid_bound {N W : ℕ} (hw : 2 ≤ W) (hn : N+1 ≤ W) (B m : ℕ) :
    Fintype.card (Grid N (W^B) m W) ≤ W^((4*(B+2))*(m+1)) := by
  let P := W^(B+2)
  have hp : 2*W^B+1 ≤ P := by
    unfold P
    rw [pow_add]
    have hu : 4 ≤ W^2 := by nlinarith
    have hv : 0 < W^B := pow_pos (by omega) _
    nlinarith
  have ht : W+1 ≤ P := by
    have hu : W+1 ≤ W^2 := by nlinarith
    exact hu.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ B+2))
  have hs : (N+1) * ((W^B+1)*((2*W^B+1)*(2*W^B+1))) ≤ P^4 := by
    exact (Nat.mul_le_mul (hn.trans ((Nat.le_succ _).trans ht))
      (Nat.mul_le_mul (by omega : W^B+1 ≤ P) (Nat.mul_le_mul hp hp))).trans_eq (by ring)
  have hc : (W+1)*((2*W^B+1)*(2*W^B+1)) ≤ P^4 := by
    refine (Nat.mul_le_mul ht (Nat.mul_le_mul hp hp)).trans ?_
    rw [show P*(P*P)=P^3 by ring]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [grid_card,show 4*(B+2) = (B+2)*4 by ring,pow_mul W _ (m+1),pow_mul,pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hs _) hc

end KAM.II.Effective
