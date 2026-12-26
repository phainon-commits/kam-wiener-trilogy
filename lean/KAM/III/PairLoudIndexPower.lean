import KAM.III.PairLoudBlockLift
import KAM.III.PairLoudPowerShift

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter KAM.I

structure ProfileIndex {ω : ℝ} (hw : Irrational ω) (A : ℝ) where
  j : ℕ
  loud : (blocks j).loud=true
  lift : BlockLift hw j A loud

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

abbrev p (i : ProfileIndex hw A) := i.lift.parameters
abbrev u (i : ProfileIndex hw A) : ℝ := (blocks i.j).U.curr

def scales (hw : Irrational ω) (A : ℝ) : Filter (ProfileIndex hw A) := comap ProfileIndex.j atTop

theorem grow : Tendsto (u : ProfileIndex hw A → ℝ) (scales hw A) atTop :=
  blocks_U_tendsto.comp (show Tendsto ProfileIndex.j (scales hw A) atTop from map_comap_le)

theorem large : ∀ᶠ i : ProfileIndex hw A in scales hw A, 1 ≤ i.u :=
  Eventually.of_forall fun i => Nat.one_le_cast.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)

theorem pos : ∀ᶠ i : ProfileIndex hw A in scales hw A, 0 < i.u :=
  large.mono fun _ h => zero_lt_one.trans_le h

abbrev Scalar (f : ProfileIndex hw A → ℝ) (w : ℝ) := ScalarPower (scales hw A) u f w

abbrev Jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ProfileIndex hw A → E → F) (w : ℝ) :=
  ProfilePower (scales hw A) u f w

theorem U_pow : Scalar (u : ProfileIndex hw A → ℝ) 1 := by
  refine ⟨1,zero_le_one,Eventually.of_forall fun i => ?_⟩
  have h : 0 ≤ i.u := Nat.cast_nonneg _
  rw [abs_of_nonneg h,Real.rpow_one,one_mul]

theorem b_power : Scalar (fun i : ProfileIndex hw A => i.p.tune.b) (-a) := by
  refine ⟨loudSlopeUpper,loud_slope_constants.2.le,Eventually.of_forall fun i => ?_⟩
  have h : 0 < i.p.tune.b := (mul_pos loud_slope_constants.1
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)) _)).trans_le i.lift.slopeLower
  rw [abs_of_pos h]
  exact i.lift.slopeUpper

theorem eta_power (hA : 1 ≤ A) : Scalar (fun i : ProfileIndex hw A => i.p.eta) (-0.018) := by
  have hA' : 0 < A := zero_lt_one.trans_le hA
  refine ⟨2*loudSlopeUpper/A,by positivity [loud_slope_constants.2],Eventually.of_forall fun i => ?_⟩
  have h : 0 < i.p.eta := (mul_pos
    (div_pos loud_slope_constants.1 (by positivity))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)) _)).trans_le i.lift.etaLower
  rw [abs_of_pos h]
  exact i.lift.etaUpper

theorem D_power : Scalar (fun i : ProfileIndex hw A => (i.p.cells.D:ℝ)) dExponent := by
  refine ⟨(2:ℝ)^dExponent,by positivity,Eventually.of_forall fun i => ?_⟩
  dsimp only
  rw [i.lift.center]
  change |((blocks i.j).D.curr:ℝ)| ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact ((blocks i.j).loud_D_scale i.loud).2

theorem B_power : Scalar (fun i : ProfileIndex hw A => (i.p.cells.B:ℝ)) Loud.p := by
  refine ⟨(2:ℝ)^Loud.p,by positivity,Eventually.of_forall fun i => ?_⟩
  dsimp only
  rw [i.lift.center]
  change |((blocks i.j).B.curr:ℝ)| ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (blocks i.j).center_B_upper i.loud

theorem E_power : Scalar (fun i : ProfileIndex hw A => (i.p.cells.E:ℝ)) e := by
  refine ⟨2*(2:ℝ)^e,by positivity,Eventually.of_forall fun i => ?_⟩
  dsimp only
  rw [i.lift.center]
  change |((blocks i.j).E.curr:ℝ)| ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Loud.Block.loud_E_scale (blocks i.j) i.loud).2

theorem m_power : Scalar (fun i : ProfileIndex hw A => (i.p.cells.m:ℝ)) mu := by
  refine ⟨2*(2:ℝ)^mu,by positivity,Eventually.of_forall fun i => ?_⟩
  dsimp only
  rw [i.lift.center]
  change |((coeff (blocks i.j).slow).curr:ℝ)| ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Loud.Block.loud_m_bounds (blocks i.j) i.loud).2

theorem inverse_D_power : Scalar (fun i : ProfileIndex hw A => (i.p.cells.D:ℝ)⁻¹) (-dExponent) := by
  apply ScalarPower.inv pos (A:=(6:ℝ)^(-dExponent)) (by positivity)
  exact Eventually.of_forall fun i => by
    rw [i.lift.center]
    change (6:ℝ)^(-dExponent)*i.u^dExponent ≤ |((blocks i.j).D.curr:ℝ)|
    rw [abs_of_nonneg (Nat.cast_nonneg _),Real.rpow_neg (by norm_num : (0:ℝ)≤6),mul_comm,← div_eq_mul_inv]
    exact ((blocks i.j).loud_D_scale i.loud).1

theorem inverse_B_power : Scalar (fun i : ProfileIndex hw A => (i.p.cells.B:ℝ)⁻¹) (-Loud.p) := by
  apply ScalarPower.inv pos (A:=(6:ℝ)^(-Loud.p)/2) (by positivity)
  exact Eventually.of_forall fun i => by
    rw [i.lift.center]
    change (6:ℝ)^(-Loud.p)/2*i.u^Loud.p ≤ |((blocks i.j).B.curr:ℝ)|
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    let U := i.u
    have hU : 0 < U := Nat.cast_pos.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)
    have hd := ((blocks i.j).loud_D_scale i.loud).1.trans (blocks i.j).D_square.2
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ U^dExponent/(6:ℝ)^dExponent) hd
      (by norm_num : (0:ℝ)≤1/2)
    rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hU.le,
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤6),show dExponent*(1/2)=Loud.p by unfold Loud.p; ring,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) (sq_nonneg _),← Real.rpow_two,
      ← Real.rpow_mul (Nat.cast_nonneg _),show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] at h
    have h₂ : (2:ℝ)^(1/2:ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤6),div_mul_eq_mul_div]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [← div_eq_inv_mul,mul_comm ((blocks i.j).B.curr:ℝ) 2]
    exact h.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))

theorem inverse_L_power : Scalar (fun i : ProfileIndex hw A => i.p.tune.L⁻¹) (-lengthPower) := by
  apply ScalarPower.inv pos (A:=1/2) (by norm_num)
  exact Eventually.of_forall fun i => by
    rw [abs_of_pos i.p.tune.Lpos,i.lift.lnum,one_div,mul_comm,← div_eq_mul_inv]
    exact ((blocks i.j).carrier_power_bounds.1.trans (Nat.cast_le.mpr i.lift.lowu.le))

theorem L_power : Scalar (fun i : ProfileIndex hw A => i.p.tune.L) lengthPower := by
  refine ⟨6*(2:ℝ)^alpha,by positivity,Eventually.of_forall fun i => ?_⟩
  rw [abs_of_pos i.p.tune.Lpos,i.lift.lnum]
  exact i.lift.highu.le.trans ((mul_le_mul_of_nonneg_left (blocks i.j).carrier_power_bounds.2
    (by norm_num)).trans_eq (by ring))

end ProfileIndex
end KAM.III.History.LoudPhase
