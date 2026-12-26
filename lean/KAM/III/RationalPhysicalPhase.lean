import KAM.III.RationalPhase
import KAM.III.FlowJetData

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip

def fastPureLift (F : ℝ → ℝ) (v : Strip.Seq) (x : ℝ) : ℝ := F (x+value v x)

theorem periodic_value_cells {v : Strip.Seq} {U : ℝ}
    (hv : Function.Periodic (value v) (1/U)) (i : ℤ) (x : ℝ) :
    value v ((i:ℝ)/U+x)=value v x := by
  have h := (hv.int_mul i) x
  rw [mul_one_div,add_comm] at h
  exact h

theorem pure_cell_coordinate {F : ℝ → ℝ} {v : Strip.Seq} {U : ℝ}
    (hv : Function.Periodic (value v) (1/U)) (i : ℤ) (x : ℝ) :
    fastPureLift F v ((i:ℝ)/U+x)=F ((i:ℝ)/U+Flow.liftJet v 0 x) := by
  unfold fastPureLift Flow.liftJet
  rw [periodic_value_cells hv i x,add_assoc]

theorem pure_cell_lag_exact {F : ℝ → ℝ} {v : Strip.Seq} {U : ℝ}
    (hv : Function.Periodic (value v) (1/U)) (n : ℤ) (ν : ℕ) (L s z : ℝ) :
    let x := (n:ℝ)/U+z/U
    let τ := (ν:ℝ)/U
    L*(fastPureLift F v (x+τ+s)-fastPureLift F v x)=
      fastPurePhase F (Flow.liftJet v 0) L U τ ((n:ℝ)/U) s z := by
  dsimp only
  rw [show (n:ℝ)/U+z/U+(ν:ℝ)/U+s=
    (((n+(ν:ℤ):ℤ):ℝ)/U)+(z/U+s) by push_cast; ring]
  rw [pure_cell_coordinate hv,pure_cell_coordinate hv]
  unfold fastPurePhase
  push_cast
  rw [add_div]

end KAM.III
