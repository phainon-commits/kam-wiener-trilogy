import KAM.Supplement.NumScalar

/-! Integer coefficient rows for the two-phase witness and verified rational payoffs. -/
namespace KAM.Supplement

open KAM.III.Profile.Certificate

def modeDualAmplitudeA : ℚ := 9/20
def modeDualAmplitudeB : ℚ := 3/20

def modeDualTableA : Array ℤ :=
  #[9500121299717357014,2193525394828577892,248880455076322507,18745316960955508,
    1057104403084270,47650204987079,1789041073044,57556960785,1619929176,40521032,
    912143,18664,350]

def modeDualTableB : Array ℤ :=
  #[9943829052141400241,747892601612351726,28072302689956108,702136786477839,
    13168769157455,197568586434,2469938158,26466281,248140,2067,15,0,0]

def modeDualRatRow (T : Array ℤ) (n : ℕ) : ℚ :=
  (T[n]?.getD 0:ℚ)/grid

def modeDualIntSigned (T : Array ℤ) (j : ℤ) : ℤ :=
  (if j<0 then (-1:ℤ)^j.natAbs else 1)*T[j.natAbs]?.getD 0

def modeDualInner (i : ℕ) : ℤ := (i:ℤ)-12
def modeDualOuter (i : ℕ) : ℤ := (i:ℤ)-36

def modeDualSumInt : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => modeDualSumInt n f+f n

theorem modeDualSumInt_eq (n : ℕ) (f : ℕ → ℤ) :
    modeDualSumInt n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [modeDualSumInt]
  | succ n ih => rw [modeDualSumInt,Finset.sum_range_succ,ih]

def modeDualConvolution (j : ℤ) : ℤ :=
  modeDualSumInt 25 (fun i => let k := modeDualInner i
    let a := j-2*k
    if a.natAbs ≤ 12 then modeDualIntSigned modeDualTableA a*modeDualIntSigned modeDualTableB k else 0)

def modeDualAbsRat (j : ℤ) : ℚ := ((modeDualConvolution j).natAbs:ℚ)/((grid:ℚ)^2)

def modeDualRatScore (W : ℤ → ℚ) : ℚ :=
  modeTally 73 (fun i => let j := modeDualOuter i; W (j+1)*modeDualAbsRat j)

def modeDualRatSeven : ℚ :=
  modeTally 7 (fun i => let j := (i:ℤ)-3; weightLower (j+1)*modeDualAbsRat j)

def modeDualValidTable (T : Array ℤ) (z : ℚ) : Prop :=
  (List.range 13).all (fun n => decide (modeBesselLow z n = modeDualRatRow T n ∧
    modeBesselHigh z n-modeDualRatRow T n ≤ 1/10^18)) = true

theorem modeDualTableA_check : modeDualValidTable modeDualTableA modeDualAmplitudeA := by
  unfold modeDualValidTable
  decide +kernel

theorem modeDualTableB_check : modeDualValidTable modeDualTableB modeDualAmplitudeB := by
  unfold modeDualValidTable
  decide +kernel

theorem modeDualTailA_check :
    (modeDualAmplitudeA/2)^13/(Nat.factorial 13:ℕ) ≤ (1/10^18:ℚ) := by decide +kernel

theorem modeDualTailB_check :
    (modeDualAmplitudeB/2)^13/(Nat.factorial 13:ℕ) ≤ (1/10^18:ℚ) := by decide +kernel

theorem modeDualScoreLower_check :
    (72334717615726/10^13:ℚ) < modeDualRatScore weightLower := by decide +kernel

theorem modeDualScoreUpper_check :
    modeDualRatScore weightUpper < (72334717615727/10^13:ℚ) := by decide +kernel

theorem modeDualSeven_check : (7233101/10^6:ℚ) < modeDualRatSeven := by decide +kernel

end KAM.Supplement
