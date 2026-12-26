import KAM.III.PairLoudFastSlope
import KAM.III.PairLoudProfileDifferences

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.III.History.Loud

abbrev Angles := Fin 4 → ℝ

namespace LiftParameters
variable (a : LiftParameters) (s : Shapes)

def axes (a : LiftParameters) : Fin 4 → ℤ := fun i => if i=0 then a.cells.B else if i=1 then a.cells.D else if i=2 then a.cells.E else a.cells.U

def anglePath (a : LiftParameters) (x : ℝ) : Angles := fun i => (a.axes i:ℝ)*x

def profileY (x : Angles) := s.coord (x 1)
def profileTheta (x : Angles) := x 0-(a.cells.B:ℝ)/a.cells.D*profileY s x
def profileInnerY (x : Angles) := x 2+(a.cells.mp:ℝ)/a.cells.m*profileY s x
def profileSlowX (x : Angles) :=
  profileY s x/a.cells.D+(a.cells.m:ℝ)/a.cells.U*s.coord (a.profileTheta s x)

def profileBendD (x : Angles) := a.tune.b*(1-a.cells.c*a.cells.B)/(2*(a.cells.D:ℝ)^2)*s.square (x 1)
def profileBendB (x : Angles) := a.tune.b*a.cells.c/(2*a.cells.B)*s.square (x 0)

def outerProfile (i : ℝ) (x : Angles) : ℝ :=
  a.profileBendD s x + a.profileBendB s x +
    a.height/a.tune.L*s.square (a.profileTheta s x) +
    (a.tune.b^2/6+a.tune.C₃)*(a.profileSlowX s x)^3 +
    i*a.switch/a.tune.L*(s.maskD (x 1)*s.maskB (x 0))

def innerProfile (q : ℝ → ℝ) (l : ℝ) (x : Angles) : ℝ :=
  -2*a.shiftU*a.cells.D/(a.shiftD*a.cells.U)*a.profileBendD s x*(q (x 3)-1)
    + -2*a.shiftU*a.cells.B/(a.shiftB*a.cells.U)*a.profileBendB s x*(q (x 3)-1)
    - (a.tune.m)^2/a.tune.L*s.cube (a.profileInnerY s x-s.fastCoordinate (x 3)/a.tune.m)
    + l*a.switch/a.tune.L*(s.maskY (a.profileInnerY s x)*s.maskFast (x 3))

theorem outerProfile_trace (i x : ℝ) :
    a.outer s i x=x+a.outerProfile s i (a.anglePath x) := by
  unfold outer outerProfile profileBendD profileBendB profileSlowX profileTheta
    profileY anglePath axes bendD bendB slowX slowTheta slowY outerMask
  norm_num [show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide]
  ring

theorem innerProfile_trace (q : ℝ → ℝ) (l x : ℝ) :
    a.inner s (fun z => q ((a.cells.U:ℝ)*z)) l x=x+a.innerProfile s q l (a.anglePath x) := by
  unfold inner innerProfile profileBendD profileBendB profileInnerY profileY anglePath axes
    adjustD adjustB adjustCube bendD bendB innerMask innerY slowY
  norm_num [show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide]
  ring

theorem anglePath_add (x y : ℝ) : a.anglePath (x+y)=a.anglePath x+y • a.anglePath 1 := by
  funext i
  change (a.axes i:ℝ)*(x+y) = (a.axes i:ℝ)*x+y*((a.axes i:ℝ)*1)
  ring

def combinedProfile (q : ℝ → ℝ) (i l : ℝ) (x : Angles) :=
  a.innerProfile s q l x +
    a.outerProfile s i (inverseShift (a.anglePath 1) (a.innerProfile s q l) x)

theorem combinedProfile_trace (q : ℝ → ℝ) (i l x : ℝ) :
    a.outer s i (a.inner s (fun z => q ((a.cells.U:ℝ)*z)) l x) =
      x+a.combinedProfile s q i l (a.anglePath x) := by
  rw [a.innerProfile_trace,a.outerProfile_trace,a.anglePath_add]
  unfold combinedProfile inverseShift
  ring

theorem profile_inverse_trace (f g : Angles → ℝ)
    (hg : ∀ X, g X = -f (inverseShift (a.anglePath 1) g X)) (x : ℝ) :
    let y := x+g (a.anglePath x)
    y+f (a.anglePath y)=x := by
  intro y
  rw [show a.anglePath y=a.anglePath x+g (a.anglePath x) • a.anglePath 1 from a.anglePath_add ..]
  have h := hg (a.anglePath x)
  unfold inverseShift at h
  unfold y
  linarith only [h]

end LiftParameters
end KAM.III.History.LoudPhase
