import KAM.III.PairLoudPlateau

noncomputable section
namespace KAM.III.History.LoudPhase

namespace CenterData

variable (d : CenterData)

def cellLift (n : ℤ) (v : ℝ) : ℝ := (n:ℝ)/d.U+v

def cellD (ell n : ℤ) (v : ℝ) : ℝ := d.D*d.cellLift n v-ell

theorem cellX (ell n : ℤ) (v : ℝ) :
    d.cellD ell n v/d.D+d.c*d.θ ell=d.X ell n+v := by
  have hD : (d.D:ℝ) ≠ 0 := by exact_mod_cast d.Dpos.ne'
  unfold cellD cellLift CenterData.X CenterData.A
  field_simp
  ring

theorem cellX₀ (ell n : ℤ) (v : ℝ) :
    d.cellD ell n v/d.D+(d.m:ℝ)/d.U*d.θ ell=d.X₀ ell n+v := by
  have hD : (d.D:ℝ) ≠ 0 := by exact_mod_cast d.Dpos.ne'
  have hU : (d.U:ℝ) ≠ 0 := by exact_mod_cast d.Upos.ne'
  have he := congrArg (fun k : ℤ => (k:ℝ)) (d.center_relation ell)
  push_cast at he
  unfold cellD cellLift CenterData.X₀ CenterData.θ
  push_cast
  field_simp
  linear_combination -he

theorem cellY (ell n : ℤ) (v : ℝ) :
    (d.E:ℝ)*d.cellLift n v+(d.mp:ℝ)/d.m*d.cellD ell n v -
      (d.U:ℝ)*v/d.m=((n-d.mp*ell:ℤ):ℝ)/d.m := by
  have hm : (d.m:ℝ) ≠ 0 := by exact_mod_cast d.mpos.ne'
  have hU : (d.U:ℝ) ≠ 0 := by exact_mod_cast d.Upos.ne'
  have he := congrArg (fun k : ℤ => (k:ℝ)) d.current
  push_cast at he
  unfold cellD cellLift
  push_cast
  field_simp
  linear_combination -(n+(d.U:ℝ)*v)*he

theorem cell_w_unwrapped (ell n : ℤ) (v : ℝ)
    (hw : d.θ ell+(d.B:ℝ)/d.D*d.cellD ell n v ∈ Set.Ico (0:ℝ) 1) :
    Int.fract ((d.B:ℝ)*d.cellLift n v)=d.θ ell+(d.B:ℝ)/d.D*d.cellD ell n v := by
  have hD : (d.D:ℝ) ≠ 0 := by exact_mod_cast d.Dpos.ne'
  have he := congrArg (fun k : ℤ => (k:ℝ)) (Int.emod_add_mul_ediv (d.B*ell) d.D)
  push_cast at he
  change (d.residue ell:ℝ)+(d.D:ℝ)*((d.B*ell)/d.D:ℤ)= (d.B:ℝ)*ell at he
  have hu : (d.B:ℝ)*d.cellLift n v =
      (((d.B*ell)/d.D : ℤ):ℝ)+d.θ ell+(d.B:ℝ)/d.D*d.cellD ell n v := by
    unfold CenterData.θ cellD
    field_simp
    linear_combination -he
  have ha : ⌊(d.B:ℝ)*d.cellLift n v⌋=(d.B*ell)/d.D := by
    apply Int.floor_eq_iff.mpr
    rw [hu]
    exact ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  rw [Int.fract,ha,hu]
  ring

end CenterData

end KAM.III.History.LoudPhase
