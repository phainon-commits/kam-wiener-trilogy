import KAM.III.PairLoudCompactCube
import KAM.III.PairLoudFastSlope

noncomputable section
namespace KAM.III.History.LoudPhase
open Set

namespace LiftParameters
variable (a : LiftParameters)

theorem slowTheta_cell (ell n : ℤ) (v : ℝ)
    (hy : a.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71)
    (hθ : a.cells.θ ell ∈ Icc (0.19:ℝ) 0.71) :
    Int.fract (a.slowTheta smoothShapes (a.cells.cellLift n v))=a.cells.θ ell := by
  let z := a.cells.cellLift n v
  have hD : (a.cells.D:ℝ) ≠ 0 := by exact_mod_cast a.cells.Dpos.ne'
  have he := congrArg (fun k : ℤ => (k:ℝ)) (Int.emod_add_mul_ediv (a.cells.B*ell) a.cells.D)
  push_cast at he
  change (a.cells.residue ell:ℝ)+(a.cells.D:ℝ)*((a.cells.B*ell)/a.cells.D:ℤ) = (a.cells.B:ℝ)*ell at he
  have hu : a.slowTheta smoothShapes z = a.cells.θ ell+((((a.cells.B*ell)/a.cells.D : ℤ)):ℝ) := by
    unfold slowTheta z
    rw [a.slowY_cell ell n v hy]
    unfold CenterData.θ CenterData.cellD
    field_simp
    linear_combination -he
  rw [hu,Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨(by norm_num : (0:ℝ)≤0.19).trans hθ.1,
    hθ.2.trans_lt (by norm_num)⟩

theorem bendD_cell (ell n : ℤ) (v : ℝ)
    (hy : a.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71) :
    a.bendD smoothShapes (a.cells.cellLift n v) =
      a.tune.b*(1-a.cells.c*a.cells.B)/2*(a.cells.cellD ell n v/a.cells.D)^2 := by
  have hF : Int.fract ((a.cells.D:ℝ)*a.cells.cellLift n v)=a.cells.cellD ell n v := by
    unfold CenterData.cellD at hy ⊢
    have hh : ⌊(a.cells.D:ℝ)*a.cells.cellLift n v⌋=ell := by
      exact Int.floor_eq_iff.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    rw [Int.fract,hh]
  change a.tune.b*(1-a.cells.c*a.cells.B)/(2*(a.cells.D:ℝ)^2)*chartPower 2 _=_
  rw [chartPower_exact _ (by rwa [hF]),hF]
  ring

theorem outer_paid_cell (ell n J : ℤ) (v : ℝ)
    (hy : a.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71)
    (hθ : a.cells.θ ell ∈ Icc (0.19:ℝ) 0.71)
    (hw : a.cells.θ ell+(a.cells.B:ℝ)/a.cells.D*a.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71)
    (hB : 0 < (a.cells.B:ℝ))
    (hheight : a.height = a.tune.L*a.tune.b/2*(a.cells.c^2-a.cells.c/a.cells.B)
        -a.tune.K₂*(a.cells.D:ℝ)^2/(a.cells.M:ℝ)^2+(J:ℝ)*(a.cells.D:ℝ)^2) :
    a.tune.L*a.outer smoothShapes 0 (a.cells.cellLift n v) =
      a.tune.L*(a.cells.A ell+(a.cells.X ell n+v)+a.tune.b/2*(a.cells.X ell n+v)^2+
        (a.tune.b^2/6+a.tune.C₃)*(a.cells.X₀ ell n+v)^3)
      -a.tune.K₂*(a.cells.D:ℝ)^2*(a.cells.θ ell)^2/(a.cells.M:ℝ)^2
      +((J*(a.cells.residue ell)^2:ℤ):ℝ) := by
  let y := a.cells.cellD ell n v
  let θ := a.cells.θ ell
  let w := θ+(a.cells.B:ℝ)/a.cells.D*y
  have hF : Int.fract ((a.cells.B:ℝ)*a.cells.cellLift n v)=w :=
    a.cells.cell_w_unwrapped ell n v
      ⟨(by norm_num : (0:ℝ)≤0.19).trans hw.1,hw.2.trans_lt (by norm_num)⟩
  have hb : a.bendB smoothShapes (a.cells.cellLift n v) =
      a.tune.b*a.cells.c/(2*a.cells.B)*w^2 := by
    change a.tune.b*a.cells.c/(2*a.cells.B)*chartPower 2 _=_
    rw [chartPower_exact _ (by rwa [hF]),hF]
  have hh : smoothShapes.square (a.slowTheta smoothShapes (a.cells.cellLift n v))=θ^2 := by
    change chartPower 2 _=_
    rw [chartPower_exact _ (by rwa [a.slowTheta_cell ell n v hy hθ]),a.slowTheta_cell ell n v hy hθ]
  have hz : a.cells.cellLift n v=a.cells.A ell+(a.cells.X ell n+v) := by
    unfold CenterData.cellLift CenterData.X
    ring
  have hx : a.cells.X ell n+v=y/a.cells.D+a.cells.c*θ := (a.cells.cellX ell n v).symm
  have hD : (a.cells.D:ℝ) ≠ 0 := by exact_mod_cast a.cells.Dpos.ne'
  have hM : (a.cells.M:ℝ) ≠ 0 := by exact_mod_cast a.cells.Mpos.ne'
  unfold outer
  rw [a.bendD_cell ell n v hy,hb,hh,a.slowX_cell ell n v hy hθ,zero_mul,zero_div,zero_mul,add_zero,hheight]
  rw [hz,hx]
  dsimp [w,θ,CenterData.θ,y]
  push_cast
  field_simp [a.tune.Lpos.ne',hB.ne',hD,hM]
  ring

theorem adjustD_cell_exact (vInv : ℝ → ℝ) (hv : ∀ z, a.fastLift smoothShapes (vInv z)=z)
    (hsmall : ∀ x, |deriv (fastChart a.tune.ratio a.tune.b a.tune.U) x| ≤ 1/2)
    (hb : 0 < a.tune.b) (hσ : a.shiftD ≠ 0)
    (hκ : a.tune.κ=kappa a.cells a.shiftU a.shiftD) (ell n : ℤ) (u : ℝ)
    (hu : a.tune.U*u ∈ Ioo (0.2:ℝ) 0.75)
    (hy : a.cells.cellD ell n (ψ a.tune.ratio a.tune.b a.tune.U u) ∈ Icc (0.19:ℝ) 0.71) :
    let v := ψ a.tune.ratio a.tune.b a.tune.U u
    a.adjustD smoothShapes (a.fastSlopeProfile smoothShapes vInv) (a.cells.cellLift n v) =
      -3*a.tune.C₃*(a.cells.cellD ell n v/a.cells.D)^2*
        ((1-Real.exp (-a.tune.b*v))/a.tune.b) := by
  intro v
  have hq := a.fastSlope_cell vInv hv hsmall hb n u hu
  rw [show (n:ℝ)/a.tune.U+ψ a.tune.ratio a.tune.b a.tune.U u=a.cells.cellLift n v by
    change (n:ℝ)/a.tune.U+v=(n:ℝ)/a.cells.U+v
    rw [a.alignU]] at hq
  unfold adjustD
  rw [hq,a.bendD_cell ell n v hy,Tuning.C₃,hκ,kappa,a.alignRatio]
  have hU : (a.cells.U:ℝ) ≠ 0 := by exact_mod_cast a.cells.Upos.ne'
  have hD : (a.cells.D:ℝ) ≠ 0 := by exact_mod_cast a.cells.Dpos.ne'
  have hratio : a.cells.ratio ≠ 0 := a.alignRatio ▸ a.tune.Ratiopos.ne'
  have he : ψ a.cells.ratio a.tune.b a.tune.U u=v := by rw [← a.alignRatio]
  rw [he]
  field_simp [hb.ne']
  ring

end LiftParameters
end KAM.III.History.LoudPhase
