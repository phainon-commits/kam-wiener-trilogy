import KAM.III.PairLoudTools

/-! Physical coordinate functions and the four independent choices of switch. -/
noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.I KAM.I.Strip KAM.II.Packet

structure Shapes where
  coord : ℝ → ℝ
  square : ℝ → ℝ
  cube : ℝ → ℝ
  fastCoordinate : ℝ → ℝ
  maskD : ℝ → ℝ
  maskB : ℝ → ℝ
  maskY : ℝ → ℝ
  maskFast : ℝ → ℝ
  fastCut : ℝ → ℝ
  perCoord : Function.Periodic coord 1
  perSquare : Function.Periodic square 1
  perCube : Function.Periodic cube 1
  perFastCoordinate : Function.Periodic fastCoordinate 1
  perD : Function.Periodic maskD 1
  perB : Function.Periodic maskB 1
  perY : Function.Periodic maskY 1
  perFast : Function.Periodic maskFast 1
  perCut : Function.Periodic fastCut 1

structure LiftParameters where
  cells : CenterData
  tune : Tuning
  shiftU : ℝ
  shiftB : ℝ
  shiftD : ℝ
  height : ℝ
  switch : ℝ
  alignU : tune.U=cells.U
  alignm : tune.m=cells.m
  alignRatio : tune.ratio=cells.ratio

namespace LiftParameters

variable (a : LiftParameters) (s : Shapes)

def eta := a.tune.b/(a.tune.U*a.tune.ratio)
def slowY (z : ℝ) := s.coord (a.cells.D*z)
def slowTheta (z : ℝ) := a.cells.B*z-(a.cells.B:ℝ)/a.cells.D*a.slowY s z
def innerY (z : ℝ) := a.cells.E*z+(a.cells.mp:ℝ)/a.cells.m*a.slowY s z
def slowX (z : ℝ) := a.slowY s z/a.cells.D+(a.cells.m:ℝ)/a.cells.U*s.coord (a.slowTheta s z)

def bendD (z : ℝ) := a.tune.b*(1-a.cells.c*a.cells.B)/(2*(a.cells.D:ℝ)^2)*s.square (a.cells.D*z)
def bendB (z : ℝ) := a.tune.b*a.cells.c/(2*a.cells.B)*s.square (a.cells.B*z)
def outerMask (z : ℝ) := s.maskD (a.cells.D*z)*s.maskB (a.cells.B*z)
def innerMask (z : ℝ) := s.maskY (a.innerY s z)*s.maskFast (a.cells.U*z)

def outer (i : ℝ) (z : ℝ) :=
  z+a.bendD s z+a.bendB s z+a.height/a.tune.L*s.square (a.slowTheta s z)+
    (a.tune.b^2/6+a.tune.C₃)*(a.slowX s z)^3+i*a.switch/a.tune.L*a.outerMask s z

def localFast (z : ℝ) :=
  let y := Int.fract (a.cells.U*z)
  s.fastCut y*(a.tune.U*ψ a.tune.ratio a.tune.b a.tune.U (y/a.tune.U)-y)

def fastLift (z : ℝ) := z+(a.tune.U)⁻¹*a.localFast s z

def fastSlopeProfile (v : ℝ → ℝ) (z : ℝ) :=
  1+deriv (a.localFast s) (v z)/a.tune.U

def adjustD (q : ℝ → ℝ) (z : ℝ) :=
  -2*a.shiftU*a.cells.D/(a.shiftD*a.cells.U)*a.bendD s z*(q z-1)
def adjustB (q : ℝ → ℝ) (z : ℝ) :=
  -2*a.shiftU*a.cells.B/(a.shiftB*a.cells.U)*a.bendB s z*(q z-1)
def adjustCube (z : ℝ) :=
  -(a.tune.m)^2/a.tune.L*s.cube (a.innerY s z-s.fastCoordinate (a.cells.U*z)/a.tune.m)

def inner (q : ℝ → ℝ) (l : ℝ) (z : ℝ) :=
  z+a.adjustD s q z+a.adjustB s q z+a.adjustCube s z+l*a.switch/a.tune.L*a.innerMask s z

def fourLift (q : ℝ → ℝ) (i l : ℝ) (x : ℝ) := a.outer s i (a.inner s q l (a.fastLift s x))

theorem direct_switch (z : ℝ) : a.tune.L*(a.outer s 1 z-a.outer s 0 z)=a.switch*a.outerMask s z := by
  unfold outer
  field_simp [a.tune.Lpos.ne']
  ring

theorem inner_switch (q : ℝ → ℝ) (z : ℝ) :
    a.tune.L*(a.inner s q 1 z-a.inner s q 0 z)=a.switch*a.innerMask s z := by
  unfold inner
  field_simp [a.tune.Lpos.ne']
  ring

theorem four_alternation (q : ℝ → ℝ) (x : ℝ) :
    let z := a.fastLift s x
    let w₀ := a.inner s q 0 z
    let w₁ := a.inner s q 1 z
    let F := fun i l => waveR (a.tune.L*a.fourLift s q i l x)
    F 0 0-F 1 0-F 0 1+F 1 1 =
      F 0 0*(mask (a.switch*a.outerMask s w₀)-
        waveR (a.tune.L*(a.outer s 0 w₁-a.outer s 0 w₀))*mask (a.switch*a.outerMask s w₁)) := by
  intro z w₀ w₁ F
  have ha := a.direct_switch s w₀
  have hb := a.direct_switch s w₁
  have ha' : a.tune.L*a.fourLift s q 1 0 x =
      a.tune.L*a.fourLift s q 0 0 x+a.switch*a.outerMask s w₀ := by
    unfold fourLift
    change a.tune.L*a.outer s 1 w₀ = _
    linarith only [ha]
  have hb' : a.tune.L*a.fourLift s q 1 1 x =
      a.tune.L*a.fourLift s q 0 0 x+a.tune.L*(a.outer s 0 w₁-a.outer s 0 w₀)+
        a.switch*a.outerMask s w₁ := by
    unfold fourLift
    change a.tune.L*a.outer s 1 w₁ = _
    linarith only [hb]
  have hc' : a.tune.L*a.fourLift s q 0 1 x =
      a.tune.L*a.fourLift s q 0 0 x+a.tune.L*(a.outer s 0 w₁-a.outer s 0 w₀) := by
    unfold fourLift
    change a.tune.L*a.outer s 0 w₁ = _
    ring
  unfold F
  rw [ha',hb',hc']
  exact factor _ _ _ _

theorem no_inner_switch (q : ℝ → ℝ) (x : ℝ)
    (h : a.innerMask s (a.fastLift s x)=0) :
    a.fourLift s q 0 0 x=a.fourLift s q 0 1 x ∧
      a.fourLift s q 1 0 x=a.fourLift s q 1 1 x := by
  have he := a.inner_switch s q (a.fastLift s x)
  rw [h,mul_zero,mul_eq_zero] at he
  have h' := sub_eq_zero.mp (he.resolve_left a.tune.Lpos.ne')
  exact ⟨congrArg (a.outer s 0) h'.symm,congrArg (a.outer s 1) h'.symm⟩

end LiftParameters

end KAM.III.History.LoudPhase

namespace KAM.III.History.LoudPhase.LiftParameters

variable (a : LiftParameters) (s : Shapes)

theorem scale_periodic {F : ℝ → ℝ} (hf : Function.Periodic F 1) (k : ℤ) :
    Function.Periodic (fun z => F (k*z)) 1 := by
  intro x
  dsimp only
  rw [mul_add,mul_one]
  simpa only [mul_one] using hf.int_mul k ((k:ℝ)*x)

theorem slowY_period : Function.Periodic (a.slowY s) 1 := scale_periodic s.perCoord a.cells.D

theorem slowTheta_degree (x : ℝ) : a.slowTheta s (x+1)=a.slowTheta s x+(a.cells.B:ℝ) := by
  unfold slowTheta
  rw [a.slowY_period s x]
  ring

theorem innerY_degree (x : ℝ) : a.innerY s (x+1)=a.innerY s x+(a.cells.E:ℝ) := by
  unfold innerY
  rw [a.slowY_period s x]
  ring

theorem slowX_period : Function.Periodic (a.slowX s) 1 := by
  intro x
  unfold slowX
  rw [a.slowY_period s x,a.slowTheta_degree s x]
  have he := s.perCoord.int_mul a.cells.B (a.slowTheta s x)
  rw [mul_one] at he
  rw [he]

theorem localFast_period : Function.Periodic (a.localFast s) 1 := by
  intro x
  unfold localFast
  rw [mul_add,mul_one,Int.fract_add_intCast]

theorem fastLift_degree (x : ℝ) : a.fastLift s (x+1)=a.fastLift s x+1 := by
  unfold fastLift
  rw [a.localFast_period s x]
  ring

theorem outer_degree (i x : ℝ) : a.outer s i (x+1)=a.outer s i x+1 := by
  have hD := scale_periodic s.perSquare a.cells.D
  have hB := scale_periodic s.perSquare a.cells.B
  have hMD := scale_periodic s.perD a.cells.D
  have hMB := scale_periodic s.perB a.cells.B
  have hT := s.perSquare.int_mul a.cells.B (a.slowTheta s x)
  rw [mul_one] at hT
  have hd := hD x
  have hb := hB x
  have hmd := hMD x
  have hmb := hMB x
  dsimp only at hd hb hmd hmb
  unfold outer bendD bendB outerMask
  rw [a.slowX_period s x,a.slowTheta_degree s x,hT,hd,hb,hmd,hmb]
  ring

theorem inner_degree (q : ℝ → ℝ) (hq : Function.Periodic q 1) (l x : ℝ) :
    a.inner s q l (x+1)=a.inner s q l x+1 := by
  have hD := scale_periodic s.perSquare a.cells.D
  have hB := scale_periodic s.perSquare a.cells.B
  have hN := scale_periodic s.perFast a.cells.U
  have hC := scale_periodic s.perFastCoordinate a.cells.U
  have hY := s.perY.int_mul a.cells.E (a.innerY s x)
  have hCube := s.perCube.int_mul a.cells.E (a.innerY s x-s.fastCoordinate (a.cells.U*x)/a.tune.m)
  rw [mul_one] at hY hCube
  have hd := hD x
  have hb := hB x
  have hn := hN x
  have hc := hC x
  dsimp only at hd hb hn hc
  unfold inner adjustD adjustB adjustCube bendD bendB innerMask
  rw [hq x,hd,hb,hn,hc,a.innerY_degree s x,hY]
  rw [show a.innerY s x+(a.cells.E:ℝ)-s.fastCoordinate (a.cells.U*x)/a.tune.m =
    (a.innerY s x-s.fastCoordinate (a.cells.U*x)/a.tune.m)+(a.cells.E:ℝ) by ring,hCube]
  ring

theorem four_degree (q : ℝ → ℝ) (hq : Function.Periodic q 1) (i l x : ℝ) :
    a.fourLift s q i l (x+1)=a.fourLift s q i l x+1 := by
  unfold fourLift
  rw [a.fastLift_degree,a.inner_degree s q hq,a.outer_degree]

end KAM.III.History.LoudPhase.LiftParameters
