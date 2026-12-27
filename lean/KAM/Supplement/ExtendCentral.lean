import KAM.Supplement.AngleNear
import KAM.Supplement.ExtendCells

/-! The rational and low-frequency central estimates with an arbitrary finite initial segment. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


theorem central_ready {hw : Irrational ω} (h : ReadyPairs hw) : CentralLawR h :=
  Cells.central_of_nearR h (fun reg hR => rational_near_lawR h reg Flow.endpointCost_ge hR)

end KAM.Supplement
