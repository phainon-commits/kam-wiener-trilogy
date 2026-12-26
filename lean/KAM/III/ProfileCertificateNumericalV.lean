import KAM.III.ProfileCertificateVEstimate
import KAM.III.ProfileCertificateVData

/-! The upper bound for the reciprocal integral. -/
noncomputable section
namespace KAM.III.Profile.Certificate

theorem reciprocal_rows_verified (n : ℕ) (hn : n < 44) :
    reciprocalPairValid n (certificateReciprocalRow n) (certificateReciprocalRow (n+1)) = true := by
  interval_cases n
  · exact reciprocal_row_checked_0
  · exact reciprocal_row_checked_1
  · exact reciprocal_row_checked_2
  · exact reciprocal_row_checked_3
  · exact reciprocal_row_checked_4
  · exact reciprocal_row_checked_5
  · exact reciprocal_row_checked_6
  · exact reciprocal_row_checked_7
  · exact reciprocal_row_checked_8
  · exact reciprocal_row_checked_9
  · exact reciprocal_row_checked_10
  · exact reciprocal_row_checked_11
  · exact reciprocal_row_checked_12
  · exact reciprocal_row_checked_13
  · exact reciprocal_row_checked_14
  · exact reciprocal_row_checked_15
  · exact reciprocal_row_checked_16
  · exact reciprocal_row_checked_17
  · exact reciprocal_row_checked_18
  · exact reciprocal_row_checked_19
  · exact reciprocal_row_checked_20
  · exact reciprocal_row_checked_21
  · exact reciprocal_row_checked_22
  · exact reciprocal_row_checked_23
  · exact reciprocal_row_checked_24
  · exact reciprocal_row_checked_25
  · exact reciprocal_row_checked_26
  · exact reciprocal_row_checked_27
  · exact reciprocal_row_checked_28
  · exact reciprocal_row_checked_29
  · exact reciprocal_row_checked_30
  · exact reciprocal_row_checked_31
  · exact reciprocal_row_checked_32
  · exact reciprocal_row_checked_33
  · exact reciprocal_row_checked_34
  · exact reciprocal_row_checked_35
  · exact reciprocal_row_checked_36
  · exact reciprocal_row_checked_37
  · exact reciprocal_row_checked_38
  · exact reciprocal_row_checked_39
  · exact reciprocal_row_checked_40
  · exact reciprocal_row_checked_41
  · exact reciprocal_row_checked_42
  · exact reciprocal_row_checked_43

set_option maxRecDepth 4096 in
theorem reciprocal_numerical_inequality : rationalVEstimate certificateReciprocalRow ≤ rationalV := by
  decide +kernel

theorem reciprocal_integral_upperV : multiplierReciprocalIntegral ≤ upperV :=
  reciprocal_upperV_of_rows certificateReciprocalRow rfl
    reciprocal_rows_verified reciprocal_numerical_inequality

end KAM.III.Profile.Certificate
