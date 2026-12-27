import KAM.Supplement.WideShiftMatch
import KAM.Supplement.WideShiftDirect
import KAM.Supplement.ShiftLimits

/-! All physical costs outside the fixed collar tend to zero at a fixed rotation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile Filter Set
open scoped Topology

theorem wide_shift_rad_zero {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => rad (h.P j)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp h.p_top

theorem wide_shift_q_rad_inverse {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => (h.Q j:ℝ)⁻¹/rad (h.P j)) atTop (𝓝 0) := by
  have hi := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.996)).comp h.p_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi (fun j => by unfold rad crossoverT; positivity) (fun j => ?_)
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hPQ : (h.P j:ℝ) ≤ (h.Q j:ℝ) := Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))
  have hInv := inv_anti₀ hp hPQ
  refine (div_le_div_of_nonneg_right hInv (by unfold rad crossoverT; positivity)).trans_eq ?_
  change (h.P j:ℝ)⁻¹/(h.P j:ℝ)^(-0.004:ℝ) = _
  rw [← Real.rpow_neg_one,← Real.rpow_sub hp]
  norm_num

theorem wide_shift_q_inverse {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => (h.Q j:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (wide_shift_q_top h)

theorem wide_shift_log_over_p {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => Real.log (h.P j)/(h.P j:ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp
      h.p_top).const_mul 2) (fun j => ?_) (fun j => ?_)
  · have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
    exact div_nonneg (Real.log_nonneg hp) (Nat.cast_nonneg _)
  · let P : ℝ := h.P j
    have hp : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1/2:ℝ))
    rw [Real.log_rpow hp] at hh
    change Real.log P/P ≤ 2*P^(-(1/2):ℝ)
    calc
      _ ≤ 2*P^(1/2:ℝ)/P := div_le_div_of_nonneg_right (by linarith only [hh]) hp.le
      _ = 2*(P^(1/2:ℝ)/P^(1:ℝ)) := by rw [Real.rpow_one,mul_div_assoc]
      _ = _ := by rw [← Real.rpow_sub hp]; norm_num

theorem wide_shift_t_mul_p_top {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    Tendsto (fun j => rad (h.P j)*(h.P j:ℝ)) atTop atTop := by
  refine ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.996)).comp h.p_top).congr (fun j => ?_)
  have hp : 0 < (h.P j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  change (h.P j:ℝ)^(0.996:ℝ) = (h.P j:ℝ)^(-0.004:ℝ)*(h.P j:ℝ)
  conv_rhs => rhs; rw [← Real.rpow_one (h.P j:ℝ)]
  rw [← Real.rpow_add hp]
  norm_num

def wide_shiftCollarFee (H ε : ℝ) (p : Phase) : ℝ :=
  4*Real.pi*((wideDampConstant H)*shiftSourceConstant p)*Real.sqrt (16*ε)+4*ε

theorem wide_shift_collar_fee_zero (H : ℝ) (p : Phase) : Tendsto (fun ε : ℝ => wide_shiftCollarFee H ε p) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun ε : ℝ => wide_shiftCollarFee H ε p) := by unfold wide_shiftCollarFee; fun_prop
  have hh : Tendsto (fun ε : ℝ => wide_shiftCollarFee H ε p) (𝓝 0) (𝓝 (wide_shiftCollarFee H 0 p)) := h.continuousAt
  rwa [show wide_shiftCollarFee H 0 p=0 by simp [wide_shiftCollarFee]] at hh

theorem wide_shift_small_collar (H : ℝ) (p : Phase) {e : ℝ} (he : 0 < e) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/8 ∧ 12*wide_shiftCollarFee H (2*ε) p < e := by
  have hlim : Tendsto (fun ε : ℝ => 12*wide_shiftCollarFee H (2*ε) p) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => 2*ε) (𝓝 0) (𝓝 0) := by
      have hh : Tendsto (fun ε : ℝ => 2*ε) (𝓝 0) (𝓝 (2*0)) :=
        (continuous_id.continuousAt (x:=(0:ℝ))).const_mul 2
      rwa [mul_zero] at hh
    simpa only [Function.comp_def,mul_zero] using ((wide_shift_collar_fee_zero H p).comp h).const_mul 12
  have hh := (Metric.tendsto_nhds.mp hlim) e he
  obtain ⟨a,b,hab,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  have hb := hab.2
  let δ := b
  have hδ : 0 < δ := hb
  let ε := min (1/16:ℝ) (δ/2)
  have hε : 0 < ε := lt_min (by norm_num) (half_pos hδ)
  have hε₁ : ε < 1/8 := (min_le_left _ _).trans_lt (by norm_num)
  have hε₂ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨ε,hε,hε₁,?_⟩
  have hgood := hh (show ε∈Ioo a b from ⟨hab.1.trans hε,hε₂⟩)
  change dist (12*wide_shiftCollarFee H (2*ε) p) 0 < e at hgood
  exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq,sub_zero] using hgood)

theorem wide_shift_fee_limit {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {B : ℝ} (hB : 0 ≤ B) (ε : ℝ) (d : ℕ) (p : Phase) :
    let E (j : ℕ) := B*((h.P j:ℝ)^(-10:ℝ)+rad (h.P j)*(h.P j:ℝ)^(-4:ℝ))
    Tendsto (fun j => wide_shiftPhaseFee h.H C (h.P j) (h.Q j) (rad (h.P j)) (E j) ε d p)
      atTop (𝓝 (wide_shiftCollarFee h.H ε p)) := by
  obtain ⟨hQE,hPE⟩ := wide_shift_background_rates h hB
  let U := (wideTestInverseConstant h.H)^2*shiftSourceConstant p
  let V := (wideDampConstant h.H)*shiftSourceConstant p
  have hη := hPE.add ((wide_shift_p_over_q h).const_mul (120*U+1/2))
  simp only [mul_zero,add_zero] at hη
  have harg := (((hη.const_mul (2*Real.pi*(d:ℝ))).add_const (4*ε)).const_mul 4)
  simp only [mul_zero,zero_add] at harg
  have hs := (Real.continuous_sqrt.continuousAt (x:=4*(4*ε))).tendsto.comp harg
  have hlin := ((wide_shift_rad_zero h).const_mul (Shell.K 2 C r)).const_mul (1960*U)
  simp only [mul_zero] at hlin
  have hf := ((((hQE.add hlin).add (hs.const_mul V)).const_mul (4*Real.pi))).add_const (4*ε)
  simpa only [Function.comp_def,add_zero,zero_add,wide_shiftPhaseFee,wide_shiftCollarFee,U,V,
    show (4:ℝ)*(4*ε)=16*ε by ring,mul_assoc] using hf

end KAM.Supplement
