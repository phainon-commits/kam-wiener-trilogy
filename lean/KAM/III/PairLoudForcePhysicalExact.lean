import KAM.III.PairLoudOuterResidual
import KAM.III.PairLoudRealFast
import KAM.III.PairLoudForceSpectrum

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter
namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

def W (i : ProfileIndex hw A) (l x : ℝ) :=
  i.p.inner smoothShapes (fun z => 1+i.qFast ((i.p.cells.U:ℝ)*z)) l
    (i.p.fastLift smoothShapes x)

def H (i : ProfileIndex hw A) (k l x : ℝ) :=
  i.p.outer smoothShapes k (i.W l x)

theorem H_eq_fourLift (i : ProfileIndex hw A) (k l x : ℝ) :
    i.H k l x=i.p.fourLift smoothShapes (fun z => 1+i.qFast ((i.p.cells.U:ℝ)*z)) k l x := rfl

theorem W_trace (i : ProfileIndex hw A) (l x : ℝ) :
    let z := i.p.fastLift smoothShapes x
    i.W l x=z+i.innerDisplacement l (i.p.anglePath z) := by
  intro z
  unfold W z innerDisplacement
  exact i.p.innerProfile_trace smoothShapes (fun y => 1+i.qFast y) l _

theorem outer_periodic (i : ProfileIndex hw A) (k : ℝ) :
    LatticePeriodic (i.p.outerProfile smoothShapes k) := by
  intro x b
  unfold LiftParameters.outerProfile LiftParameters.profileBendB LiftParameters.profileBendD
    LiftParameters.profileSlowX LiftParameters.profileTheta LiftParameters.profileY
  simp only [smoothShapes,Pi.add_apply,chartPower_int,chartMask_int]
  rw [show x 0+(b 0:ℝ)-(i.p.cells.B:ℝ)/i.p.cells.D*chartPower 1 (x 1) =
    x 0-(i.p.cells.B:ℝ)/i.p.cells.D*chartPower 1 (x 1)+(b 0:ℝ) by ring,
    chartPower_int,chartPower_int]

theorem inner_periodic (i : ProfileIndex hw A) (l : ℝ)
    (hq : Function.Periodic i.qFast 1) : LatticePeriodic (i.innerDisplacement l) := by
  intro x b
  unfold innerDisplacement LiftParameters.innerProfile LiftParameters.profileBendB LiftParameters.profileBendD
    LiftParameters.profileInnerY LiftParameters.profileY
  simp only [smoothShapes,Pi.add_apply,chartPower_int,fastMask_int,
    show i.qFast (x 3+(b 3:ℝ))=i.qFast (x 3) by simpa only [mul_one] using hq.int_mul (b 3) (x 3)]
  rw [show x 2+(b 2:ℝ)+(i.p.cells.mp:ℝ)/i.p.cells.m*chartPower 1 (x 1) =
      x 2+(i.p.cells.mp:ℝ)/i.p.cells.m*chartPower 1 (x 1)+(b 2:ℝ) by ring,
    show x 2+(i.p.cells.mp:ℝ)/i.p.cells.m*chartPower 1 (x 1)+(b 2:ℝ)-
        chartPower 1 (x 3)/i.p.tune.m =
      x 2+(i.p.cells.mp:ℝ)/i.p.cells.m*chartPower 1 (x 1)-
        chartPower 1 (x 3)/i.p.tune.m+(b 2:ℝ) by ring,
    chartPower_int,chartMask_int]

theorem W_edge_eq (h : Realization hw) (i : ProfileIndex hw A)
    (he : ∀ s, i.fastInv (s+i.fast s)=s) (hq : Function.Periodic i.qFast 1) (l x : ℝ) :
    let z := i.p.fastLift smoothShapes x
    i.W l (x+ω)=i.W l x+ω+i.innerEdge l 1 (i.p.anglePath z) ∧
    i.W l (x-ω)=i.W l x-ω+i.innerEdge l (-1) (i.p.anglePath z) := by
  intro z
  obtain ⟨hp,hm⟩ := i.fast_edge_physical h he x
  have hp' := i.p.shift_angles i.angleShift i.shiftNums (i.angleShift_trace h) (fun y => i.fastEdge 1 (y 3)) z
  have hneg (j : Fin 4) : (-i.angleShift) j=(i.p.axes j:ℝ)*(-ω)-(-i.shiftNums j:ℤ) := by
    rw [Pi.neg_apply,i.angleShift_trace h]
    push_cast
    ring
  have hm' := i.p.shift_angles (-i.angleShift) (fun j => -i.shiftNums j) hneg
    (fun y => i.fastEdge (-1) (y 3)) z
  constructor
  · rw [i.W_trace,i.W_trace,hp,hp',i.inner_periodic l hq]
    simp only [innerEdge,innerShift,one_smul]
    ring
  · rw [i.W_trace,i.W_trace,hm,show z-ω=z+(-ω) by ring,hm',i.inner_periodic l hq]
    simp only [innerEdge,innerShift,neg_one_smul]
    ring

theorem actual_force_eq (h : Realization hw) (i : ProfileIndex hw A)
    (he : ∀ s, i.fastInv (s+i.fast s)=s) (hq : Function.Periodic i.qFast 1) (k l x : ℝ) :
    let z := i.p.fastLift smoothShapes x
    let X := i.p.anglePath z
    i.H k l (x+ω)+i.H k l (x-ω)-2*i.H k l x =
      i.outerFixed k (i.p.anglePath (i.W l x))+i.fastSecond (X 3)+i.outerResidual k l X := by
  intro z X
  obtain ⟨hp,hm⟩ := i.W_edge_eq h he hq l x
  let Y := i.p.anglePath (i.W l x)
  have hY : slowBD Y = slowBD (i.innerCenter l X) := by
    change slowBD (i.p.anglePath (i.W l x)) = _
    rw [i.W_trace l x,i.p.anglePath_add]
    funext j
    fin_cases j <;> rfl
  have hNeg (j : Fin 4) : (-i.angleShift) j=(i.p.axes j:ℝ)*(-ω)-(-i.shiftNums j:ℤ) := by
    rw [Pi.neg_apply,i.angleShift_trace h]
    push_cast
    ring
  let S := i.p.outerProfile smoothShapes k
  have hP := i.p.shift_angles i.angleShift i.shiftNums (i.angleShift_trace h)
    (fun _ => i.innerEdge l 1 X) (i.W l x)
  have hM := i.p.shift_angles (-i.angleShift) (fun j => -i.shiftNums j) hNeg
    (fun _ => i.innerEdge l (-1) X) (i.W l x)
  unfold H
  rw [i.p.outerProfile_trace,i.p.outerProfile_trace,i.p.outerProfile_trace,hp,hm,
    show i.W l x-ω=i.W l x+(-ω) by ring,hP,hM,i.outer_periodic,i.outer_periodic]
  have hP₁ : S (i.p.shiftProfile (fun _ => i.innerEdge l 1 X) i.angleShift Y)=
      S (i.innerCenter l X+i.shiftBD+i.outerEdgeInput l 1 X) := by
    dsimp only [S]
    rw [← i.outerProfile_ignore k _, ← i.outerProfile_ignore k (i.innerCenter l X+_+_)]
    congr 1
    funext j
    fin_cases j
    · have hh := congrFun hY 0
      change Y 0=i.innerCenter l X 0 at hh
      change Y 0+i.angleShift 0+i.innerEdge l 1 X • i.p.anglePath 1 0 =
        i.innerCenter l X 0+i.angleShift 0+i.innerEdge l 1 X • i.p.anglePath 1 0
      rw [hh]
    · have hh := congrFun hY 1
      change Y 1=i.innerCenter l X 1 at hh
      change Y 1+i.angleShift 1+i.innerEdge l 1 X • i.p.anglePath 1 1 =
        i.innerCenter l X 1+i.angleShift 1+i.innerEdge l 1 X • i.p.anglePath 1 1
      rw [hh]
    · rfl
    · rfl
  have hM₁ : S (i.p.shiftProfile (fun _ => i.innerEdge l (-1) X) (-i.angleShift) Y)=
      S (i.innerCenter l X-i.shiftBD+i.outerEdgeInput l (-1) X) := by
    dsimp only [S]
    rw [← i.outerProfile_ignore k _, ← i.outerProfile_ignore k (i.innerCenter l X-_+_)]
    congr 1
    funext j
    fin_cases j
    · have hh := congrFun hY 0
      change Y 0=i.innerCenter l X 0 at hh
      change Y 0+(-i.angleShift 0)+i.innerEdge l (-1) X • i.p.anglePath 1 0 =
        i.innerCenter l X 0-i.angleShift 0+i.innerEdge l (-1) X • i.p.anglePath 1 0
      rw [hh,sub_eq_add_neg]
    · have hh := congrFun hY 1
      change Y 1=i.innerCenter l X 1 at hh
      change Y 1+(-i.angleShift 1)+i.innerEdge l (-1) X • i.p.anglePath 1 1 =
        i.innerCenter l X 1-i.angleShift 1+i.innerEdge l (-1) X • i.p.anglePath 1 1
      rw [hh,sub_eq_add_neg]
    · rfl
    · rfl
  have hS (s : ℝ) : S (Y+s • i.shiftBD)=S (i.innerCenter l X+s • i.shiftBD) := by
    dsimp only [S]
    rw [← i.outerProfile_ignore k _, ← i.outerProfile_ignore k (i.innerCenter l X+_)]
    congr 1
    funext j
    fin_cases j
    · exact congrArg (· + s • i.shiftBD 0) (congrFun hY 0)
    · exact congrArg (· + s • i.shiftBD 1) (congrFun hY 1)
    · rfl
    · rfl
  change _+S (i.p.shiftProfile _ _ Y)+(_+S (i.p.shiftProfile _ _ Y))-2*(_+S Y)=_
  rw [hP₁,hM₁]
  change _ = S (Y+i.shiftBD)+S (Y-i.shiftBD)-2 • S Y + _ + _
  have hS₀ : S Y=S (i.innerCenter l X) := by simpa only [zero_smul,add_zero] using hS 0
  rw [hS₀]
  have hSplus : S (Y+i.shiftBD)=S (i.innerCenter l X+i.shiftBD) := by simpa only [one_smul] using hS 1
  have hSminus : S (Y-i.shiftBD)=S (i.innerCenter l X-i.shiftBD) := by simpa only [neg_one_smul,sub_eq_add_neg] using hS (-1)
  rw [hSplus,hSminus]
  unfold outerResidual innerEven
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  ring

end ProfileIndex
end KAM.III.History.LoudPhase
