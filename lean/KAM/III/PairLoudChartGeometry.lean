import KAM.III.PairLoudFastGenuine
import KAM.III.PairLoudPhaseTerms
import KAM.III.PairLoudTuned

noncomputable section
namespace KAM.III.History.LoudPhase
open Set

namespace LiftParameters
variable (a : LiftParameters)

theorem fastLift_cell (n : ℤ) (u : ℝ)
    (hu : a.tune.U*u ∈ Icc (0.2:ℝ) 0.75) :
    a.fastLift smoothShapes ((n:ℝ)/a.tune.U+u) =
      (n:ℝ)/a.tune.U+ψ a.tune.ratio a.tune.b a.tune.U u := by
  have hU := a.tune.Upos.ne'
  rw [a.fastLift_chart,← a.alignU]
  have hX : a.tune.U*((n:ℝ)/a.tune.U+u) = a.tune.U*u+n := by field_simp; ring
  rw [hX]
  have hF : Int.fract (a.tune.U*u+(n:ℝ))=a.tune.U*u := by
    rw [Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨(by norm_num : (0:ℝ)≤0.2).trans hu.1,
      hu.2.trans_lt (by norm_num)⟩
  rw [fastChart_exact (by rwa [hF]),hF,fastDisplacement,
    show a.tune.U*u/a.tune.U=u by field_simp]
  field_simp
  ring

theorem slowY_cell (ell n : ℤ) (v : ℝ)
    (hy : a.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71) :
    a.slowY smoothShapes (a.cells.cellLift n v)=a.cells.cellD ell n v := by
  have hfr : Int.fract ((a.cells.D:ℝ)*a.cells.cellLift n v)=a.cells.cellD ell n v := by
    have hfloor : ⌊(a.cells.D:ℝ)*a.cells.cellLift n v⌋=ell := by
      apply Int.floor_eq_iff.mpr
      change 0.19 ≤ (a.cells.D:ℝ)*a.cells.cellLift n v-ell ∧
        (a.cells.D:ℝ)*a.cells.cellLift n v-ell ≤ 0.71 at hy
      constructor <;> linarith only [hy.1,hy.2]
    rw [Int.fract,hfloor]
    rfl
  unfold slowY
  change chartPower 1 _=_
  rw [chartPower_exact _ (by rwa [hfr]),hfr,pow_one]

theorem slowX_cell (ell n : ℤ) (v : ℝ)
    (hy : a.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71)
    (hθ : a.cells.θ ell ∈ Icc (0.19:ℝ) 0.71) :
    a.slowX smoothShapes (a.cells.cellLift n v)=a.cells.X₀ ell n+v := by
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
  unfold slowX
  change _+(a.cells.m:ℝ)/a.cells.U*chartPower 1 (a.slowTheta smoothShapes z) = _
  have hF : Int.fract (a.slowTheta smoothShapes z)=a.cells.θ ell := by
    rw [hu,Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨(by norm_num : (0:ℝ)≤0.19).trans hθ.1,
      hθ.2.trans_lt (by norm_num)⟩
  rw [chartPower_exact _ (by rwa [hF]),hF,pow_one,a.slowY_cell ell n v hy]
  exact a.cells.cellX₀ ell n v

theorem innerY_cell (ell n : ℤ) (v : ℝ)
    (hy : a.cells.cellD ell n v ∈ Icc (0.19:ℝ) 0.71) :
    a.innerY smoothShapes (a.cells.cellLift n v)-(a.cells.U:ℝ)*v/a.cells.m =
      ((n-a.cells.mp*ell:ℤ):ℝ)/a.cells.m := by
  unfold innerY
  rw [a.slowY_cell ell n v hy]
  exact a.cells.cellY ell n v

end LiftParameters
end KAM.III.History.LoudPhase
