import KAM.III.ProfileCertificateLowerInputChecks00
import KAM.III.ProfileCertificateLowerInputChecks04
import KAM.III.ProfileCertificateLowerInputChecks08
import KAM.III.ProfileCertificateLowerInputChecks12
import KAM.III.ProfileCertificateLowerInputChecks16

/-! The lower witness input, checked on every supported integer. -/
namespace KAM.III.Profile.Certificate

theorem lower_input_all (j : ℕ) (hj : j < 1026) :
    coefficient lowerInputRow j = lowerIntegerInput j := by
  let k := j/64
  let r := j%64
  have hk : k ≤ 16 := by unfold k; omega
  have hr : r < 64 := by unfold r; omega
  have he : j = 64*k+r := by unfold k r; omega
  have hp : lowerInputBlockValid lowerInputRow k = true := by
    interval_cases k
    · exact lower_input_checked_0
    · exact lower_input_checked_1
    · exact lower_input_checked_2
    · exact lower_input_checked_3
    · exact lower_input_checked_4
    · exact lower_input_checked_5
    · exact lower_input_checked_6
    · exact lower_input_checked_7
    · exact lower_input_checked_8
    · exact lower_input_checked_9
    · exact lower_input_checked_10
    · exact lower_input_checked_11
    · exact lower_input_checked_12
    · exact lower_input_checked_13
    · exact lower_input_checked_14
    · exact lower_input_checked_15
    · exact lower_input_checked_16
  rw [he]
  exact lowerInput_check_sound hp hr

end KAM.III.Profile.Certificate

