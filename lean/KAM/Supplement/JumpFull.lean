import KAM.Supplement.JumpReady
import KAM.Supplement.JumpBound

/-! All arithmetic and physical estimates on the given rotation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


theorem wide_inputs {hw : Irrational ω} (h : WidePairs hw) :
    JumpInputs ω h.P h.Q h.delayRatio :=
  h.of_ready (fun k => input_ready_of_band k (ready_band_law k))

theorem original_inputs {hw : Irrational ω} (s : SparsePairs hw) :
    JumpInputs ω s.P s.Q s.wide.delayRatio :=
  wide_inputs s.wide

end KAM.Supplement
