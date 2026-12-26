/-! Pure integer data and operations shared by the numerical certificates. -/
namespace KAM.III.Profile.Certificate

def grid : Nat := 10^19

def coefficients : Array Nat :=
  #[10^12,143448028467,51256161620,20837995044,8773806673,3775588761,
    1754410423,560748476,219431892,165777088,182797579,126531769,66449652]

def coefficient (u : List Int) (n : Nat) : Int := u[n]?.getD 0

def polynomialAdd : List Int → List Int → List Int
  | [], v => v
  | u, [] => u
  | x::u, y::v => (x+y)::polynomialAdd u v

def polynomialMul (v : List Int) : List Int → List Int
  | [] => []
  | x::u => polynomialAdd (v.map (fun y => x*y)) (0::polynomialMul v u)

def inputDen : Nat := 10^12

def reciprocalBase : List Int := (List.range 25).map fun (n : Nat) =>
  if n=12 then 0 else -Int.ofNat (coefficients[((Int.ofNat n)-12).natAbs]?.getD 0)

def roundStep (x : Int) : Int := (x+500000000000)/1000000000000

def exactNextRow (u : List Int) : List Int :=
  (polynomialMul u reciprocalBase).map roundStep

def reciprocalPairValid (n : Nat) (u v : List Int) : Bool :=
  decide (u.length = 24*n+1 ∧ v.length = 24*(n+1)+1 ∧ v = exactNextRow u)

def packInt (B : Int) : List Int → Int
  | [] => 0
  | x::u => x+B*packInt B u

def packBlocks (B : Int) : List (List Int) → Int
  | [] => 0
  | u::v => packInt B u+B^u.length*packBlocks B v

def lowerOffset : Nat := 3065
def lowerPackBase : Int := 10^46

end KAM.III.Profile.Certificate
