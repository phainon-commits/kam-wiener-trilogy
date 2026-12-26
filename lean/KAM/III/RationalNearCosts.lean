import KAM.III.RationalBudgetSchema
import KAM.III.RationalCutoffGrid
import KAM.III.RationalPairLaw
import KAM.III.FlowFastSeven

noncomputable section
namespace KAM.III
open KAM.I.Strip KAM.II

def rationalGroupCost (M : ℝ) : ℝ :=
  max (rationalIntervalConstant M) (820000*(820000+3)+1)

def rationalEarlyCost (C R K Kχ : ℝ) :=
  let B := (2+rationalJetCost C*(2+2*R))*rationalIBPCost 1 Kχ+4*K
  2*((6*R+1)*K*(B+16*‖mode 1‖)) +
    K*(Packet.unitSlope*(2+6*R)) +
    (6*R+1)*K*(B+2*(‖mode 1‖*(2*Flow.jetCost)))

def rationalFineCost (C K Kχ G N M : ℝ) :=
  let V := 2*K+2*Flow.jetCost*‖mode 1‖
  G*(K*((2+rationalJetCost C*(2*M+N^2))*(8*(rationalIBPCost 1 Kχ+V))))*(1+4/(0.00027:ℝ))^2

end KAM.III
