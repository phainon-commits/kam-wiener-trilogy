import KAM.III.ProfileCertificatePure
import KAM.III.ProfileCertificateLowerPackedData

/-! Integer arithmetic for the independently checked packed lower witness. -/
namespace KAM.III.Profile.Certificate

set_option maxRecDepth 8192 in
theorem lower_packed_check :
    (packBlocks lowerPackBase lowerRootBlocks)^2 =
      lowerPackBase^lowerOffset*((grid:Int)*packBlocks lowerPackBase lowerInputBlocks)+
        packBlocks lowerPackBase lowerResidualBlocks := by decide +kernel

end KAM.III.Profile.Certificate

