import KAM.III.RationalBands
import KAM.III.LedgerRationalCenter

noncomputable section
namespace KAM.III

theorem rational_collar_coarse {P B B₀ C σ x y : ℝ} {b bc : ℝ → ℝ}
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hσ : -(0.02447:ℝ) ≤ σ)
    (hLarge : 8*C^2 ≤ P^(0.00053:ℝ))
    (hB : P^σ/C ≤ |B|)
    (hBC : |B-B₀| ≤ C*P^(-(0.0255:ℝ)))
    (hband : |bc x-B₀| ≤ P^(-(0.025:ℝ)))
    (hb : |b x-bc x| ≤ C*P^(-(0.0255:ℝ)))
    (hL : |b y-b x| ≤ C*P^(-(0.20:ℝ))) :
    |b y-B| ≤ |B| /2 := by
  have hp := zero_lt_one.trans_le hP
  have h₀ := abs_sub_le (b y) (b x) B
  have h₁ := abs_sub_le (b x) (bc x) B
  have h₂ := abs_sub_le (bc x) B₀ B
  rw [abs_sub_comm B₀ B] at h₂
  have hA : |b y-B| ≤ 4*C*P^(-(0.025:ℝ)) := by
    have hC' : 0 ≤ C := zero_le_one.trans hC
    have h₁' : C*P^(-(0.0255:ℝ)) ≤ C*P^(-(0.025:ℝ)) :=
      mul_le_mul_of_nonneg_left (pow_order hP (by norm_num)) hC'
    have h₂' : C*P^(-(0.20:ℝ)) ≤ C*P^(-(0.025:ℝ)) :=
      mul_le_mul_of_nonneg_left (pow_order hP (by norm_num)) hC'
    have h₃' : P^(-(0.025:ℝ)) ≤ C*P^(-(0.025:ℝ)) := le_mul_of_one_le_left (by positivity) hC
    linarith only [h₀,h₁,h₂,hL,hb,hband,hBC,h₁',h₂',h₃']
  have hq : (8*C^2)*(P^(-(0.025:ℝ))) ≤ P^σ := by
    refine (mul_le_mul_of_nonneg_right hLarge (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    exact pow_order hP (by linarith)
  have HC : 0 < C := zero_lt_one.trans_le hC
  have h' := (le_div_iff₀ HC).2 (show 2*(4*C*P^(-(0.025:ℝ)))*C ≤ P^σ by
    convert hq using 1
    ring)
  linarith only [hA,h',hB]

end KAM.III
