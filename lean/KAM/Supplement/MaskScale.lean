import KAM.III.Params

/-! The readiness threshold in the bounded-delay example. -/
noncomputable section
namespace KAM.Supplement
open KAM.III

private theorem mask_power {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
    (q^(301/101:ℝ)/b)^(4-r) = b^(101/100:ℝ)*q^(2-r) := by
  rw [Real.div_rpow (Real.rpow_nonneg hq.le _) hb.le, ← Real.rpow_mul hq.le,
    show (301/101:ℝ)*(4-r) = 2-r by norm_num [r],
    show 4-r = -(101/100:ℝ) by norm_num [r], Real.rpow_neg hb.le,
    div_inv_eq_mul, mul_comm]

theorem mask_delay_upper {q u : ℝ} (hq : 0 < q) (hu : q^(301/101:ℝ)/32 ≤ u) :
    u^(4-r) ≤ (32:ℝ)^(101/100:ℝ)*q^(2-r) := by
  rw [← mask_power hq (by norm_num : (0:ℝ) < 32)]
  exact Real.rpow_le_rpow_of_nonpos
    (div_pos (Real.rpow_pos_of_pos hq _) (by norm_num)) hu (by norm_num [r])

theorem mask_delay_lower {q u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (ht : u < q^(301/101:ℝ)/16) :
    (16:ℝ)^(101/100:ℝ) < u^(4-r)/q^(2-r) := by
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hq _),
    ← mask_power hq (by norm_num : (0:ℝ) < 16)]
  exact Real.rpow_lt_rpow_of_neg hu ht (by norm_num [r])

end KAM.Supplement
