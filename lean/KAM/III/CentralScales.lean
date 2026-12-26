import KAM.III.CentralProduct

/-! Uniform power losses in the removal of frequencies above p^.71. -/
noncomputable section
namespace KAM.III.Central
open KAM.II.Packet

def phaseConstant := 2*Real.pi*Bands.D 0
def packetConstant := residueConst * (1+Real.sqrt (Bands.D 2))
def truncConstant := Real.exp phaseConstant * phaseConstant * packetConstant

theorem phase_pos : 0 < phaseConstant := by
  unfold phaseConstant; have := Bands.D_pos 0; positivity
theorem packet_pos : 0 < packetConstant := by
  unfold packetConstant; have := residueConst_pos; positivity
theorem trunc_pos : 0 < truncConstant := by
  unfold truncConstant; have := phase_pos; have := packet_pos; positivity

variable {p L : ℝ}

theorem phase_scale (hp : 1 ≤ p) (hL : L ≤ lStar p) :
    2*Real.pi*L*(Bands.D 0*p^(-(1.5571:ℝ))) ≤ phaseConstant * p^(-(0.0417:ℝ)) := by
  have hp' := zero_lt_one.trans_le hp
  have hc := phase_pos
  calc
    _ = phaseConstant * (L*p^(-(1.5571:ℝ))) := by unfold phaseConstant; ring
    _ ≤ phaseConstant * (lStar p*p^(-(1.5571:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) hc.le
    _ ≤ _ := by
      unfold lStar kStar
      rw [← Real.rpow_add hp',← Real.rpow_add hp']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp
        (by norm_num [alpha])) hc.le

theorem packet_scale (hp : 1 ≤ p) (hL : L ≤ lStar p) :
    residueConst*(1+Real.sqrt (L*(Bands.D 2*p^(0.495:ℝ)))/p) ≤
      packetConstant * p^(0.0052:ℝ) := by
  have hp' := zero_lt_one.trans_le hp
  have hD := Bands.D_pos 2
  have ha : L * (Bands.D 2*p^(0.495:ℝ)) ≤ (Real.sqrt (Bands.D 2) * p^(0.0052:ℝ) * p)^2 := by
    refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt hD.le,← Real.rpow_two (p^(0.0052:ℝ)),
      ← Real.rpow_mul hp'.le,← Real.rpow_two p]
    unfold lStar kStar
    rw [← Real.rpow_add hp',mul_left_comm _ (Bands.D 2),← Real.rpow_add hp',
      mul_assoc,← Real.rpow_add hp']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp
      (by norm_num [alpha])) hD.le
  unfold packetConstant
  rw [mul_assoc,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ residueConst_pos.le
  refine add_le_add (Real.one_le_rpow hp (by norm_num)) ?_
  rw [div_le_iff₀ hp']
  exact Real.sqrt_le_iff.mpr ⟨by positivity,ha⟩

theorem trunc_scale (hp : 1 ≤ p) (hL : L ≤ lStar p) :
    let e := phaseConstant * p^(-(0.0417:ℝ))
    Real.exp e * e * (residueConst*(1+Real.sqrt (L*(Bands.D 2*p^(0.495:ℝ)))/p)) ≤
      truncConstant * p^(-(0.0365:ℝ)) := by
  have hp' := zero_lt_one.trans_le hp
  have hc := phase_pos
  have hrc := residueConst_pos
  have he : phaseConstant * p^(-(0.0417:ℝ)) ≤ phaseConstant :=
    mul_le_of_le_one_right hc.le (Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num))
  have h₁ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
    (show 0 ≤ phaseConstant * p^(-(0.0417:ℝ)) by positivity)
  refine (mul_le_mul h₁ (packet_scale hp hL) (by positivity) (by positivity)).trans_eq ?_
  unfold truncConstant
  rw [show -(0.0365:ℝ) = -0.0417+0.0052 by norm_num,Real.rpow_add hp']
  ring

end KAM.III.Central
