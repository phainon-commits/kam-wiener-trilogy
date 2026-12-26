import KAM.III.ProfilePivots
import KAM.III.ProfileCertificatePure

/-! Exact inputs to the first weighted quadratic certificate. -/
namespace KAM.III.Profile.Certificate

def rootGrid : ℕ := 10^32
def rootLower : ℕ := Nat.sqrt (5*rootGrid^2)
def tauLower : ℚ := ((rootLower:ℚ)-rootGrid)/(2*rootGrid)
def tauUpper : ℚ := tauLower+1/(2*rootGrid)

def p (n : ℕ) : ℚ := (coefficients[n]?.getD 0:ℚ)/10^12

def roundDown (q : ℚ) : ℚ := ((⌊q*grid⌋:ℤ):ℚ)/grid
def roundUp (q : ℚ) : ℚ := ((⌈q*grid⌉:ℤ):ℚ)/grid

def outerDistance (j : ℤ) : ℚ := max |(j:ℚ)-tauLower| |(j:ℚ)-tauUpper|
def innerDistance (j : ℤ) : ℚ := min |(j:ℚ)-tauLower| |(j:ℚ)-tauUpper|
def weightLower (j : ℤ) : ℚ := roundDown (((outerDistance j)^2)⁻¹)
def weightUpper (j : ℤ) : ℚ := roundUp (((innerDistance j)^2)⁻¹)

def edge (j k : ℤ) : ℚ :=
  if j ≤ 0 ∧ 0 < k then -(roundUp (p (k-j).natAbs * weightUpper j * weightUpper k))
  else roundDown (p (k-j).natAbs * weightLower j * weightLower k)

def pairs : Finset (ℤ × ℤ) :=
  (((Finset.range 32).product (Finset.range 32)).filter fun v =>
    v.1 < v.2 ∧ v.2-v.1 ≤ 12 ∧ v ≠ (15,16)).image
      fun v => ((v.1:ℤ)-15,(v.2:ℤ)-15)

def vertex (i : ℕ) : ℤ := if i % 2 = 0 then -((i/2+1:ℕ):ℤ) else ((i/2+2:ℕ):ℤ)

def incidence (v : ℤ × ℤ) (i : ℕ) : ℚ :=
  (if v.1 = vertex i then 1 else 0)-(if v.2 = vertex i then 1 else 0)

def form (i j : ℕ) : ℚ :=
  ∑ v ∈ pairs, edge v.1 v.2*incidence v i*incidence v j

theorem form_symmetric (i j : ℕ) : form i j = form j i := by
  unfold form
  exact Finset.sum_congr rfl fun v _ => by ring

def stepRat (a : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  a (i+1) (j+1)-a (i+1) 0*a 0 (j+1)/a 0 0

/-- The operation on rational entries is exactly the real Schur complement.
This applies independently of the subsequent pivot lower-bound checks. -/
theorem stepRat_cast (a : ℕ → ℕ → ℚ) (i j : ℕ) :
    (stepRat a i j : ℝ) = schur (fun s t => (a s t:ℝ)) i j := by
  unfold stepRat schur
  push_cast
  rfl

end KAM.III.Profile.Certificate

