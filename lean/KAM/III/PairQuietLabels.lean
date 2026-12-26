import KAM.III.PairQuietReverse
import KAM.III.PairHistoryBounds
import KAM.III.PairQuietPrefix

noncomputable section
namespace KAM.III.History

theorem Block.quiet_small_label_distance (b : Block) (hq' : b.loud = false)
    {q : ℕ} (hq : 1 ≤ q) (p : ℤ)
    (hlarge : 16 ≤ (b.P.curr:ℝ)^(0.3:ℝ))
    (hsmall : (q:ℝ) ≤ (b.P.curr:ℝ)^(0.00972:ℝ)) :
    1/(8*(q:ℝ)^2) ≤ |(p:ℝ)/(q:ℝ)-(b.P.curr:ℝ)/b.U.curr| := by
  apply b.quiet_small_label hq' hq p
  let P := (b.P.curr:ℝ)
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hp := zero_lt_one.trans_le hP
  have hq'': (q:ℝ)^2 ≤ P^(0.01944:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall 2).trans_eq ?_
    change (P^(0.00972:ℝ))^2 = _
    rw [← Real.rpow_two, ← Real.rpow_mul hp.le]
    norm_num
  have hsize : 16*(q:ℝ)^2*(b.before.curr:ℝ) ≤ P^(0.5:ℝ) := calc
    _ ≤ 16*P^(0.01944:ℝ)*P^(0.005:ℝ) := by
      gcongr
      exact b.previous_bound
    _ ≤ P^(0.3:ℝ)*P^(0.01944:ℝ)*P^(0.005:ℝ) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
  have hu : P^(0.5:ℝ) ≤ 2*(b.U.curr:ℝ) := by
    simpa only [show (0.5:ℝ)=1/2 by norm_num] using b.half_scale
  linarith only [hsize,hu]

end KAM.III.History
