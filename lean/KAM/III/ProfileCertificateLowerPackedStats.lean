import KAM.III.ProfileCertificateLowerPackedData

/-! Integer norms, bounds and dimensions of the packed lower witness. -/
namespace KAM.III.Profile.Certificate

def lowerRootRow : List Int := lowerRootBlocks.flatten
def lowerResidualRow : List Int := lowerResidualBlocks.flatten

def lowerPayoff : Int := 105627314402997529909786544888663446079
def lowerResidualError : Int := 78422843099012789562387

def sumBlocks (f : Int → Int) (u : List (List Int)) : Int :=
  (u.map (fun v => (v.map f).sum)).sum

set_option maxRecDepth 16384 in
theorem root_magnitude_check :
    lowerRootBlocks.all (fun v => v.all (fun x => decide (x.natAbs ≤ 2*grid))) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem input_magnitude_check :
    lowerInputBlocks.all (fun v => v.all (fun x => decide (x.natAbs ≤ grid))) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem residual_magnitude_check :
    lowerResidualBlocks.all (fun v => v.all (fun x => decide (x.natAbs ≤ grid^2))) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem root_length : lowerRootRow.length = 3561 := by decide +kernel

set_option maxRecDepth 16384 in
theorem residual_length : lowerResidualRow.length = 7121 := by decide +kernel

set_option maxRecDepth 16384 in
theorem lower_payoff_check :
    sumBlocks (fun x => (Int.ofNat x.natAbs)^2) lowerRootBlocks = lowerPayoff := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem lower_residual_check :
    sumBlocks (fun x => Int.ofNat x.natAbs) lowerResidualBlocks = lowerResidualError := by
  decide +kernel

end KAM.III.Profile.Certificate
