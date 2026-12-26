import KAM.III.ProfileCertificateLowerPackedCheck
import KAM.III.ProfileCertificateGridSquare

/-! The checked packed equality as an equality of Wiener sequences. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

def lowerRootSeq : Seq := gridSeq lowerRootStart lowerRootRow grid
def lowerInputSeq : Seq := gridSeq lowerInputStart lowerInputRow grid
def lowerResidualSeq : Seq := gridSeq (lowerRootStart+lowerRootStart) lowerResidualRow (grid^2)

theorem lowerRoot_convolution :
    conv lowerRootSeq lowerRootSeq = lowerInputSeq+lowerResidualSeq := by
  have hstart : lowerRootStart+lowerRootStart+(lowerOffset:ℤ) = lowerInputStart := by
    norm_num [lowerRootStart,lowerOffset,lowerInputStart]
  have h := gridSquare_reconstruct (a:=lowerRootStart) (D:=grid) (offset:=lowerOffset)
    (by norm_num [grid]) lowerRootRow lowerInputRow lowerResidualRow lower_coefficients_check
  rw [hstart] at h
  exact h

end KAM.III.Profile.Certificate
