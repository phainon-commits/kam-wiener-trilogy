import KAM.III.ProfileCertificateLowerInput
import KAM.III.ProfileCertificateLowerPackedInputData

/-! The serialized, normalized lower input and its support length. -/
namespace KAM.III.Profile.Certificate

def lowerInputRow : List ℤ := lowerInputBlocks.flatten

theorem input_length : lowerInputRow.length = 1026 := by decide +kernel

end KAM.III.Profile.Certificate
