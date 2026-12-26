import KAM.III.PositiveTransition

/-! Quantitative short-row estimate at the scales used for the transition. -/
noncomputable section
namespace KAM.III.Positive
open KAM.II.Packet

theorem transition_short_bound {H d dd ddd : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdd : ∀ x, HasDerivAt dd (ddd x) x) (hHp : ∀ x, H (x+1) = H x+1)
    {C₁ C₂ C₃ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃)
    {L P : ℕ} (hP : 0 < P) (hL : (L:ℝ) ≤ C₁*(P:ℝ)^(1.72:ℝ))
    (hjet : ∀ x, |ddd x| ≤ C₂*(P:ℝ)^(0.8451:ℝ))
    (b : ℤ) (S : Finset ℤ) (hS : (S.card:ℝ) ≤ C₃*(P:ℝ)^(0.001:ℝ)) :
    ∑ j ∈ S, ‖coefficient H (fun _ => 1) L (row P b j)‖ ≤
      1+(50*C₃+2*unitSlope*C₃*C₁*C₂)*(P:ℝ)^(-0.009:ℝ) := by
  let p : ℝ := P
  let T := p^(0.04:ℝ)
  let K := C₂*p^(0.8451:ℝ)
  let ell := T/p
  have hp : 1 ≤ p := by change (1:ℝ) ≤ (P:ℝ); exact_mod_cast hP
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hT : 1 ≤ T := Real.one_le_rpow hp (by norm_num)
  have hK : 0 ≤ K := mul_nonneg h₂ (Real.rpow_nonneg hp'.le _)
  have hU : 0 ≤ unitSlope := norm_nonneg _
  have hell : 0 < ell := div_pos (zero_lt_one.trans_le hT) hp'
  have heT : 50/Real.sqrt (Real.sqrt T) = 50*p^(-0.01:ℝ) := by
    have e : Real.sqrt (Real.sqrt T) = p^(0.01:ℝ) := by
      dsimp [T]
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp'.le (0.04:ℝ) (1/2),
        ← Real.rpow_mul hp'.le ((0.04:ℝ)*(1/2)) (1/2)]
      norm_num
    rw [e,Real.rpow_neg hp'.le]
    ring
  have heell : ell^3 = p^(-2.88:ℝ) := by
    have hr : ell = p^(-0.96:ℝ) := by
      dsimp [ell,T]
      rw [show (-0.96:ℝ) = 0.04-1 by norm_num,Real.rpow_sub hp',Real.rpow_one]
    rw [hr,← Real.rpow_natCast (p^(-0.96:ℝ)) 3,
      ← Real.rpow_mul hp'.le (-0.96:ℝ) ((3:ℕ):ℝ)]
    norm_num
  have hj : (L:ℝ)*ell^3*K ≤ (C₁*C₂)*p^(-0.3149:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity)) hK).trans_eq ?_
    dsimp [K]
    rw [heell]
    calc
      _ = C₁*C₂*((p^(1.72:ℝ)*p^(-2.88:ℝ))*p^(0.8451:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hp' (1.72:ℝ) (-2.88:ℝ),
          ← Real.rpow_add hp' ((1.72:ℝ)+(-2.88)) (0.8451:ℝ)]
        norm_num
  refine (transition_finite_rows hH hd hdd hHp hK hjet L P hP b hT S).trans ?_
  change 1+(S.card:ℝ)*(50/Real.sqrt (Real.sqrt T)+2*unitSlope*(L:ℝ)*ell^3*K) ≤ _
  rw [heT]
  have hJ := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*unitSlope by positivity)
  have hb₁ : (S.card:ℝ)*(50*p^(-0.01:ℝ)) ≤ (50*C₃)*p^(-0.009:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    calc
      _ = 50*C₃*(p^(0.001:ℝ)*p^(-0.01:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hp' (0.001:ℝ) (-0.01:ℝ)]; norm_num
  have hb₂ : (S.card:ℝ)*(2*unitSlope*(L:ℝ)*ell^3*K) ≤
      (2*unitSlope*C₃*C₁*C₂)*p^(-0.009:ℝ) := by
    calc
      _ = (S.card:ℝ)*(2*unitSlope*((L:ℝ)*ell^3*K)) := by ring
      _ ≤ (C₃*p^(0.001:ℝ))*(2*unitSlope*((C₁*C₂)*p^(-0.3149:ℝ))) :=
        mul_le_mul hS hJ (by positivity) (by positivity)
      _ = (2*unitSlope*C₃*C₁*C₂)*p^(-0.3139:ℝ) := by
        rw [show C₃*p^(0.001:ℝ)*(2*unitSlope*(C₁*C₂*p^(-0.3149:ℝ))) =
          (2*unitSlope*C₃*C₁*C₂)*(p^(0.001:ℝ)*p^(-0.3149:ℝ)) by ring,
          ← Real.rpow_add hp' (0.001:ℝ) (-0.3149:ℝ)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (by positivity)
  rw [mul_add]
  exact add_le_add le_rfl ((add_le_add hb₁ hb₂).trans_eq (by ring))

end KAM.III.Positive
