import KAM.III.PairLoudChartGeometry
import KAM.III.PairLoudPhaseTerms

noncomputable section
namespace KAM.III.History.LoudPhase
open Set

theorem cube_fract_congr {m n : ℤ} (hm : 0 < m) :
    ∃ J : ℤ, -(m:ℝ)^2*(Int.fract ((n:ℝ)/m))^3+(n:ℝ)^3/m=J := by
  let i := ⌊(n:ℝ)/m⌋
  let j := n-m*i
  have he : m ∣ n-j := ⟨i,by dsimp [j]; ring⟩
  obtain ⟨J,hJ⟩ := cube_residue m n j he
  refine ⟨J,?_⟩
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hF : Int.fract ((n:ℝ)/m)=(j:ℝ)/m := by
    change (n:ℝ)/m-(i:ℝ)=(j:ℝ)/m
    dsimp [j]
    push_cast
    field_simp
  rw [hF,show -(m:ℝ)^2*((j:ℝ)/m)^3=-(j:ℝ)^3/m by field_simp]
  rw [show -(j:ℝ)^3/m+(n:ℝ)^3/m=(((n^3-j^3:ℤ):ℝ))/m by push_cast; ring,
    hJ,Int.cast_mul,mul_div_cancel_left₀ _ hm']

namespace LiftParameters
variable (a : LiftParameters)

theorem adjustCube_cell (ell n : ℤ) (v : ℝ)
    (hy : a.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71)
    (hv : (a.cells.U:ℝ)*v ∈ Icc (0.19:ℝ) 0.71)
    (hc : Int.fract (((n-a.cells.mp*ell:ℤ):ℝ)/a.cells.m) ∈ Icc (0.19:ℝ) 0.71) :
    ∃ J : ℤ, a.tune.L*a.adjustCube smoothShapes (a.cells.cellLift n v)+
      (((n-a.cells.mp*ell:ℤ):ℝ)^3/a.cells.m)=J := by
  have hU : (a.cells.U:ℝ) ≠ 0 := by exact_mod_cast a.cells.Upos.ne'
  have he : (a.cells.U:ℝ)*a.cells.cellLift n v=(a.cells.U:ℝ)*v+n := by
    unfold CenterData.cellLift
    field_simp
    ring
  have hF : Int.fract ((a.cells.U:ℝ)*a.cells.cellLift n v)=(a.cells.U:ℝ)*v := by
    rw [he,Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨(by norm_num : (0:ℝ)≤0.19).trans hv.1,hv.2.trans_lt (by norm_num)⟩
  unfold adjustCube
  change ∃ J : ℤ, a.tune.L*(-a.tune.m^2/a.tune.L*chartPower 3
    (a.innerY smoothShapes (a.cells.cellLift n v)-chartPower 1 ((a.cells.U:ℝ)*a.cells.cellLift n v)/a.tune.m))
      +(((n-a.cells.mp*ell:ℤ):ℝ)^3/a.cells.m) = J
  have h₁ : chartPower 1 ((a.cells.U:ℝ)*a.cells.cellLift n v)=(a.cells.U:ℝ)*v := by
    rw [chartPower_exact 1 (by rwa [hF]),hF,pow_one]
  rw [h₁,a.alignm,a.innerY_cell ell n v hy,chartPower_exact 3 hc]
  rw [show a.tune.L*(-(a.cells.m:ℝ)^2/a.tune.L*
      Int.fract (((n-a.cells.mp*ell:ℤ):ℝ)/a.cells.m)^3)=
      -(a.cells.m:ℝ)^2*Int.fract (((n-a.cells.mp*ell:ℤ):ℝ)/a.cells.m)^3 by
        field_simp [a.tune.Lpos.ne']]
  exact cube_fract_congr a.cells.mpos

end LiftParameters
end KAM.III.History.LoudPhase
