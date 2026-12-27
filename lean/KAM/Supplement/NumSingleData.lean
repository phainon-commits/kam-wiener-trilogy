import KAM.Supplement.NumSingleTerms

/-! Kernel-checked rational data for the first-harmonic value and slope. -/
namespace KAM.Supplement

open KAM.III.Profile.Certificate

def modePilot : ℚ := 453793545/10^9
def modePilotValue (n : ℕ) : ℚ := modeBesselLow modePilot n
def modePilotSlope : ℕ → ℚ
  | 0 => -modePilotValue 1
  | n+1 => (modePilotValue n-modePilotValue (n+2))/2

def modePilotIndex (i : ℕ) : ℤ := (i:ℤ)-13

def modePilotSum (F : ℕ → ℚ) : ℚ :=
  modeTally 29 (fun i => weightLower (modePilotIndex i)*F (modePilotIndex i-1).natAbs)

theorem modePilotValue_checks :
    (List.range 16).all (fun n => decide
      (0 ≤ modePilotValue n ∧ modeBesselHigh modePilot n-modePilotValue n ≤ 1/10^18)) = true := by
  decide +kernel

theorem modePilotWeight_checks :
    (List.range 29).all (fun i => decide
      (weightUpper (modePilotIndex i)-weightLower (modePilotIndex i) ≤ 1/10^18)) = true := by
  decide +kernel

theorem modePilotSumValue_checks :
    (7214976676365344/10^15:ℚ) ≤ modePilotSum modePilotValue ∧
      modePilotSum modePilotValue ≤ 7214976676365345/10^15 := by
  decide +kernel

theorem modePilotSumSlope_checks : |modePilotSum modePilotSlope| ≤ (1/10^9:ℚ) := by
  decide +kernel

theorem modePilotTail_check : ((modePilot/2)^14/(Nat.factorial 14:ℕ)) ≤ (1/10^18:ℚ) := by
  decide +kernel

end KAM.Supplement
