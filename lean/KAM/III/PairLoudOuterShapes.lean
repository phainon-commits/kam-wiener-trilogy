import KAM.III.PairLoudShapesBudget

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Set Filter

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def βB (i : ProfileIndex hw A) := (i.p.cells.B:ℝ)/i.p.cells.D
def βX (i : ProfileIndex hw A) := (i.p.cells.D:ℝ)*i.p.cells.m/i.u

theorem βB_range (i : ProfileIndex hw A) : βB i ∈ Icc (0:ℝ) 1 := by
  rw [βB,i.lift.center]
  have hD : (0:ℝ)<(blocks i.j).D.curr := Nat.cast_pos.mpr ((blocks i.j).D_valid.1.trans_le (blocks i.j).D_valid.2)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hD.le,(div_le_one₀ hD).mpr
    (Nat.cast_le.mpr (blocks i.j).D_valid.2)⟩

theorem βX_range : ∀ᶠ i : ProfileIndex hw A in scales hw A, βX i ∈ Icc (0:ℝ) 1 := by
  have h := ((D_power (hw:=hw) (A:=A)).mul pos m_power).mul pos inv_U_pow
  have hp : Scalar (βX : ProfileIndex hw A → ℝ) (dExponent+mu-1) := by
    change ScalarPower _ _ (fun i : ProfileIndex hw A => (i.p.cells.D:ℝ)*i.p.cells.m/i.u) _
    simpa only [div_eq_mul_inv,sub_eq_add_neg] using h
  filter_upwards [hp.eventually_small grow (by norm_num [dExponent,mu]) zero_lt_one] with i hi
  exact ⟨by unfold βX; positivity [i.p.cells.Dpos,i.p.cells.mpos],(le_abs_self _).trans hi⟩

theorem βB_power : Scalar (βB : ProfileIndex hw A → ℝ) (Loud.p-dExponent) := by
  change ScalarPower _ _ (fun i : ProfileIndex hw A => (i.p.cells.B:ℝ)/i.p.cells.D) _
  simpa only [div_eq_mul_inv,sub_eq_add_neg] using
    (B_power (hw:=hw) (A:=A)).mul pos inverse_D_power

theorem slowX_power : Jets (fun i : ProfileIndex hw A => i.p.profileSlowX smoothShapes) (-dExponent) := by
  have h : Jets (fun i : ProfileIndex hw A => shapedX (βB i,βX i)) 0 := by
    intro n
    obtain ⟨C,hC,h⟩ := shapedX_budget n
    refine ⟨C,zero_le_one.trans hC,βX_range.mono ?_⟩
    intro i hi
    simpa only [Real.rpow_zero,mul_one] using h (βB i,βX i) ⟨i.βB_range,hi⟩
  have he (i : ProfileIndex hw A) (x : Angles) : i.p.profileSlowX smoothShapes x =
      (i.p.cells.D:ℝ)⁻¹ • shapedX (βB i,βX i) x := by
    unfold LiftParameters.profileSlowX LiftParameters.profileTheta LiftParameters.profileY shapedX shiftedB βB βX
    have hU : (i.p.cells.U:ℝ)=i.u := by rw [i.lift.center]; rfl
    have hD : (i.p.cells.D:ℝ)≠0 := by exact_mod_cast i.p.cells.Dpos.ne'
    rw [hU,smul_eq_mul]
    dsimp [smoothShapes]
    field_simp
  have H := h.const_smul pos inverse_D_power
  rw [show (fun (i : ProfileIndex hw A) x => (i.p.cells.D:ℝ)⁻¹ • shapedX (i.βB,i.βX) x)=
    (fun i => i.p.profileSlowX smoothShapes) from funext (fun i => funext (fun x => (he i x).symm))] at H
  simpa only [Jets,add_zero] using H

theorem shape_power (m : ℕ) (d : Fin 4) :
    Jets (fun (_i : ProfileIndex hw A) (x : Angles) => chartPower m (x d)) 0 := by
  intro n
  obtain ⟨C,hC,h⟩ := shape_power_budget m n
  exact ⟨C,zero_le_one.trans hC,Eventually.of_forall fun _ => by
    simpa only [Real.rpow_zero,mul_one] using h.coord d⟩

theorem bendB_power (hA : 1 ≤ A) :
    Jets (fun i : ProfileIndex hw A => i.p.profileBendB smoothShapes) fB.height := by
  change Jets (fun (i : ProfileIndex hw A) (x : Angles) =>
    (i.p.tune.b*i.p.cells.c/(2*i.p.cells.B))*chartPower 2 (x 0)) fB.height
  simpa only [smul_eq_mul,add_zero] using
    (shape_power (hw:=hw) (A:=A) 2 0).const_smul pos (scalar_outer_B hA)

theorem bendD_power (hA : 1 ≤ A) :
    Jets (fun i : ProfileIndex hw A => i.p.profileBendD smoothShapes) fD.height := by
  change Jets (fun (i : ProfileIndex hw A) (x : Angles) =>
    (i.p.tune.b*(1-i.p.cells.c*i.p.cells.B)/(2*(i.p.cells.D:ℝ)^2))*chartPower 2 (x 1)) fD.height
  simpa only [smul_eq_mul,add_zero] using
    (shape_power (hw:=hw) (A:=A) 2 1).const_smul pos (scalar_outer_D hA)

def pureHeightProfile (i : ProfileIndex hw A) (x : Angles) :=
  (i.p.height/i.p.tune.L)*chartPower 2 (x 0)

def mixedHeightProfile (i : ProfileIndex hw A) (x : Angles) :=
  (i.p.height/i.p.tune.L)*(chartPower 2 (shiftedB (βB i) x)-chartPower 2 (x 0))

theorem pure_height_power : Jets (pureHeightProfile : ProfileIndex hw A → Angles → ℝ) pureHeight.height := by
  change Jets (fun (i : ProfileIndex hw A) (x : Angles) =>
    (i.p.height/i.p.tune.L)*chartPower 2 (x 0)) pureHeight.height
  simpa only [smul_eq_mul,add_zero] using
    (shape_power (hw:=hw) (A:=A) 2 0).const_smul pos scalar_height_div

theorem mixed_height_power : Jets (mixedHeightProfile : ProfileIndex hw A → Angles → ℝ) mixedHeight.height := by
  let L : ℝ →L[ℝ] Angles := ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0
  have h := (shape_power (hw:=hw) (A:=A) 1 1).const_smul pos βB_power
  have hV : Jets (fun (i : ProfileIndex hw A) (x : Angles) => L (-(βB i*chartPower 1 (x 1)))) (Loud.p-dExponent) :=
    (show Jets (fun (i : ProfileIndex hw A) (x : Angles) => -(βB i*chartPower 1 (x 1))) (Loud.p-dExponent) from by
      intro n
      obtain ⟨B,hB,h⟩ := h n
      exact ⟨B,hB,h.mono fun _ hi => by simpa only [smul_eq_mul,add_zero] using hi.neg⟩).linear L
  have H := (shape_power (hw:=hw) (A:=A) 2 0).variable_shift grow hV
    (by norm_num [Loud.p,dExponent]) (fun _ => 0)
  have he (i : ProfileIndex hw A) (x : Angles) :
      x 0+(L (-(βB i*chartPower 1 (x 1)))) 0=shiftedB (βB i) x := by
    simp [L,shiftedB,sub_eq_add_neg]
  have H' := H.const_smul pos (scalar_height_div (hw:=hw) (A:=A))
  unfold Jets
  convert H' using 1
  · funext i x
    simp only [smul_eq_mul,mixedHeightProfile,Pi.add_apply,Pi.zero_apply,add_zero,he]
  · unfold mixedHeight pureHeight
    ring

end ProfileIndex
end KAM.III.History.LoudPhase
