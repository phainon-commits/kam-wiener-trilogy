import KAM.III.PairLoudMaskProfiles
import KAM.III.PairLoudPhaseFactors

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set
namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

theorem inverse_M_power (hA : 1 ≤ A) :
    Powers (fun c : CellIndex hw A => ((c.p.cells.M:ℝ)⁻¹)) (-(1+χ)) := by
  have hA₀ := zero_lt_one.trans_le hA
  apply ScalarPower.inv pos (A:=A/2) (by positivity)
  refine Eventually.of_forall fun c => ?_
  have hP : c.u^2 ≤ (c.p.cells.P:ℝ) := by
    rw [c.index.lift.center,(blocks c.index.j).loudCenters_P]
    exact (blocks c.index.j).P_ge_square
  have hp : 0 < (c.p.cells.P:ℝ) := by exact_mod_cast c.p.cells.Ppos
  have hu : 0 < c.u := Nat.cast_pos.mpr ((blocks c.index.j).U_valid.1.trans_le (blocks c.index.j).U_valid.2)
  have hr := ((blocks c.index.j).center_basic_bounds c.index.loud A hA).1
  change A/2*c.u^(χ-1) ≤ _ at hr
  rw [← c.index.lift.center,CenterData.ratio] at hr
  have hh := (le_div_iff₀ hp).mp hr
  rw [abs_of_pos (by exact_mod_cast c.p.cells.Mpos)]
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hP (by positivity)).trans hh)
  rw [show (1+χ) = (χ-1)+2 by ring,Real.rpow_add hu,Real.rpow_two]
  ring

theorem X_gap_power (hA : 1 ≤ A) :
    Powers (fun c : CellIndex hw A => c.X₀-c.X) (dExponent-2-χ) := by
  have hσ : Powers (fun c : CellIndex hw A => (c.p.cells.sigma:ℝ)) 0 :=
    scalar_compact _ zero_le_one fun c => by
      have H := congrArg (fun i : ℤ => (i:ℝ)) c.p.cells.unit
      push_cast at H
      rw [← sq_abs] at H
      nlinarith only [H,sq_nonneg (|((c.p.cells.sigma:ℤ):ℝ)|-1),abs_nonneg (((c.p.cells.sigma:ℤ):ℝ))]
  have H := (((hσ.mul pos (pull_scalar ProfileIndex.D_power)).mul pos θ_power).mul pos
    (pull_scalar ProfileIndex.inv_U_pow)).mul pos (inverse_M_power hA)
  convert H using 1
  · funext c
    rw [c.X_gap,div_eq_mul_inv,mul_inv]
    ring
  · ring

theorem inverse_m_power :
    Powers (fun c : CellIndex hw A => ((c.p.cells.m:ℝ)⁻¹)) (-mu) := by
  apply ScalarPower.inv pos (A:=(6:ℝ)^(-mu)) (by positivity)
  refine Eventually.of_forall fun c => ?_
  rw [abs_of_pos (by exact_mod_cast c.p.cells.mpos),c.index.lift.center]
  change (6:ℝ)^(-mu)*c.u^mu ≤ (((coeff (blocks c.index.j).slow).curr:ℤ):ℝ)
  rw [Int.cast_natCast]
  exact (Loud.Block.loud_m_bounds (blocks c.index.j) c.index.loud).1

theorem P_power : Powers (fun c : CellIndex hw A => (c.p.cells.P:ℝ)) 2 := by
  refine ⟨2,by norm_num,Eventually.of_forall fun c => ?_⟩
  change |(c.p.cells.P:ℝ)| ≤ 2*c.u^(2:ℝ)
  have hp : 0 < (c.p.cells.P:ℝ) := by exact_mod_cast c.p.cells.Ppos
  rw [abs_of_pos hp,c.index.lift.center,(blocks c.index.j).loudCenters_P,Real.rpow_two]
  exact (blocks c.index.j).P_le_twice_square

theorem round_power (_hA : 1 ≤ A) :
    Powers (fun c : CellIndex hw A => (c.p.tune.K₃*(1+c.p.tune.κ)-1/c.p.tune.m)*
      ((c.n-c.p.cells.center c.ell:ℤ):ℝ)^3) (2-3*dExponent-l₀-mu) := by
  have hR : Powers (fun c : CellIndex hw A => c.p.tune.Lstar-c.p.tune.L) 2 := by
    obtain ⟨C,hC,h⟩ := P_power (hw:=hw) (A:=A)
    refine ⟨C/2,by positivity,h.mono fun c hc => ?_⟩
    exact c.index.lift.shot.trans ((div_le_div_of_nonneg_right ((le_abs_self _).trans hc) (by norm_num)).trans_eq (by ring))
  have hN := (pull_scalar (ProfileIndex.U_pow (hw:=hw) (A:=A))).mul pos X₀_power
  have hL := pull_scalar (ProfileIndex.inverse_L_power (hw:=hw) (A:=A))
  have H := (((hR.mul pos inverse_m_power).mul pos hL).mul pos hN).mul pos (hN.mul pos hN)
  convert H using 1
  · funext c
    have hU : (c.p.cells.U:ℝ)=c.u := by rw [c.index.lift.center]; rfl
    have hU' : c.u ≠ 0 := by rw [← hU]; exact_mod_cast c.p.cells.Upos.ne'
    have hn : c.u*c.X₀=((c.n-c.p.cells.center c.ell:ℤ):ℝ) := by
      unfold X₀ CenterData.X₀
      rw [hU,mul_div_cancel₀ _ hU']
    simp only [c.p.tune.cubic_mass,c.p.alignm,hn]
    field_simp [c.p.tune.Lpos.ne',show (c.p.cells.m:ℝ)≠0 by exact_mod_cast c.p.cells.mpos.ne']
  · unfold lengthPower
    ring

end CellIndex
end KAM.III.History.LoudPhase
