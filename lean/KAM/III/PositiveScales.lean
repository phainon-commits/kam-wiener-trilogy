import KAM.III.PositiveWindow
import KAM.III.Params

/-! Exponents in the two applications of the positive window. -/
noncomputable section
namespace KAM.III.Positive
open KAM.II.Packet

def spread (p : ℝ) : ℝ := p^(b₀/4)
def radius (p : ℝ) : ℝ := spread p / p
def kappa (p : ℝ) : ℝ := p^(2-b₀) / kStar p
def residualScale (p : ℝ) : ℝ := p^(-c₀)

theorem spread_ge {p : ℝ} (hp : 1 ≤ p) : 1 ≤ spread p :=
  Real.one_le_rpow hp (by norm_num [b₀])

theorem radius_pos {p : ℝ} (hp : 1 ≤ p) : 0 < radius p :=
  div_pos (zero_lt_one.trans_le (spread_ge hp)) (zero_lt_one.trans_le hp)

theorem kappa_pow {p : ℝ} (hp : 0 < p) : kappa p = p^(2-b₀-alpha) := by
  unfold kappa kStar
  exact (Real.rpow_sub hp (2-b₀) alpha).symm

theorem kappa_ge {p : ℝ} (hp : 1 ≤ p) : 1 ≤ kappa p := by
  rw [kappa_pow (zero_lt_one.trans_le hp)]
  exact Real.one_le_rpow hp (by norm_num [b₀,alpha])

theorem radius_pow {p : ℝ} (hp : 0 < p) : radius p = p^(b₀/4-1) := by
  unfold radius spread
  rw [Real.rpow_sub hp,Real.rpow_one]

theorem spread_inverse {p : ℝ} (hp : 0 < p) : (spread p)⁻¹^2 = residualScale p := by
  have he : (-(b₀/4)) * ((2:ℕ):ℝ) = -c₀ := by norm_num [b₀,c₀]
  unfold spread residualScale
  rw [← Real.rpow_neg hp.le (b₀/4), ← Real.rpow_natCast (p^(-(b₀/4))) 2,
    ← Real.rpow_mul hp.le (-(b₀/4)) ((2:ℕ):ℝ), he]

theorem radius_sq_pow {p : ℝ} (hp : 0 < p) : radius p ^ 2 = p^(b₀/2-2) := by
  have he : (b₀/4-1)*((2:ℕ):ℝ) = b₀/2-2 := by push_cast; ring
  rw [radius_pow hp, ← Real.rpow_natCast (p^(b₀/4-1)) 2,
    ← Real.rpow_mul hp.le (b₀/4-1) ((2:ℕ):ℝ), he]

theorem low_product {p : ℝ} (hp : 0 < p) :
    p^((1.505:ℝ)-b₀)*radius p^2*p^(0.495:ℝ) = residualScale p := by
  have he : ((1.505:ℝ)-b₀+(b₀/2-2))+0.495 = -c₀ := by norm_num [b₀,c₀]
  rw [radius_sq_pow hp,← Real.rpow_add hp ((1.505:ℝ)-b₀) (b₀/2-2),
    ← Real.rpow_add hp (((1.505:ℝ)-b₀)+(b₀/2-2)) 0.495,he,residualScale]

theorem upper_product {p : ℝ} (hp : 0 < p) :
    radius p^2*kappa p = residualScale p/kStar p := by
  have he : (b₀/2-2)+(2-b₀) = -c₀ := by norm_num [b₀,c₀]
  rw [radius_sq_pow hp,kappa,← mul_div_assoc,← Real.rpow_add hp (b₀/2-2) (2-b₀),he,residualScale]
theorem old_jet_le {p : ℝ} (hp : 1 ≤ p) : p^(0.0484:ℝ) ≤ kappa p := by
  rw [kappa_pow (zero_lt_one.trans_le hp)]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [b₀,alpha])

theorem jet_loss_le {p : ℝ} (hp : 1 ≤ p) : radius p*p^(0.995:ℝ) ≤ kappa p := by
  have hp' := zero_lt_one.trans_le hp
  rw [radius_pow hp',kappa_pow hp',← Real.rpow_add hp' (b₀/4-1) 0.995]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [b₀,alpha])

theorem derivative_product {p : ℝ} (hp : 1 ≤ p) :
    radius p * (p^(0.5:ℝ)*p^(0.49886:ℝ)/kappa p) ≤ residualScale p := by
  have hp' := zero_lt_one.trans_le hp
  rw [radius_pow hp',kappa_pow hp',← mul_div_assoc,← mul_assoc,
    ← Real.rpow_add hp' (b₀/4-1) 0.5,
    ← Real.rpow_add hp' ((b₀/4-1)+0.5) 0.49886,
    ← Real.rpow_sub hp' (((b₀/4-1)+0.5)+0.49886) (2-b₀-alpha),residualScale]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [b₀,c₀,alpha])

theorem constant_amplitude_low {H d dd : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hHp : ∀ x, H (x+1) = H x+1)
    {L P : ℕ} (hP : 0 < P) (hL : (L:ℝ) ≤ (P:ℝ)^((1.505:ℝ)-b₀))
    {C : ℝ} (hC : 0 ≤ C) (hdd : ∀ x, |dd x| ≤ C*(P:ℝ)^(0.495:ℝ)) :
    (∑' j, ‖coefficient H (fun _ => 1) L (row P 0 j)‖) ≤
      1+(1536+90*unitSlope*C)*residualScale P := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hp' : (0:ℝ) < P := Nat.cast_pos.mpr hP
  have hK : 0 ≤ C*(P:ℝ)^(0.495:ℝ) := mul_nonneg hC (by positivity)
  have h := (low_window hH hd (fun x => hasDerivAt_const x (1:ℝ))
    continuous_const hHp (fun _ => rfl) (L:=L) hP (spread_ge hp) (A:=0) (K:=C*(P:ℝ)^(0.495:ℝ))
    le_rfl hK (fun _ => by norm_num) (fun _ => by norm_num) (fun x _ => hdd x) 0).2
  simp only [abs_one,intervalIntegral.integral_const,sub_zero,one_smul] at h
  rw [spread_inverse hp'] at h
  refine h.trans ?_
  have hsize : (L:ℝ)*radius P^2*(P:ℝ)^(0.495:ℝ) ≤ residualScale P := by
    rw [← low_product hp']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
      (Real.rpow_nonneg hp'.le _)
  unfold errorScale
  change 1+1536*residualScale P +
      90*(radius P*0+unitSlope*(L:ℝ)*radius P^2*(C*(P:ℝ)^(0.495:ℝ))) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hsize
    (show 0 ≤ 90*unitSlope*C by unfold unitSlope; positivity)]

end KAM.III.Positive
