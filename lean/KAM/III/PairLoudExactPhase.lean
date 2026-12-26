import KAM.III.PairLoudChartTerms

noncomputable section
namespace KAM.III.History.LoudPhase
open Set

namespace LiftParameters
variable (a : LiftParameters)

/-- Errors before stationary reduction, with the local correction and
the unweighted change of the outer displacement kept separate. -/
def phaseEdgeError (q : ℝ → ℝ) (ell n : ℤ) (v : ℝ) : ℝ :=
  let z := a.cells.cellLift n v
  let W := a.inner smoothShapes q 0 z
  a.outer smoothShapes 0 W-a.outer smoothShapes 0 z-(W-z)+
    a.adjustB smoothShapes q z+
    (a.tune.C₃*((a.cells.X₀ ell n+v)^3-(a.cells.X₀ ell n)^3)+a.adjustD smoothShapes q z)

private theorem edge_lift_eq (q : ℝ → ℝ) (ell n : ℤ) (v : ℝ) :
    let z := a.cells.cellLift n v
    a.outer smoothShapes 0 (a.inner smoothShapes q 0 z) =
      a.outer smoothShapes 0 z + a.adjustCube smoothShapes z -
        a.tune.C₃*((a.cells.X₀ ell n+v)^3-(a.cells.X₀ ell n)^3)+a.phaseEdgeError q ell n v := by
  dsimp only
  unfold phaseEdgeError
  have h := show a.inner smoothShapes q 0 (a.cells.cellLift n v) =
      a.cells.cellLift n v + a.adjustD smoothShapes q (a.cells.cellLift n v) +
        a.adjustB smoothShapes q (a.cells.cellLift n v)+a.adjustCube smoothShapes (a.cells.cellLift n v) by
      unfold inner
      ring
  linear_combination h

/-- The exact phase congruence retains all errors inside the amplitude;
its error function is independent of the selected projected row. -/
theorem four_cell_phase (q : ℝ → ℝ) (ell n K L l J : ℤ) (u : ℝ)
    (hK : a.cells.M ∣ K) (hL : a.cells.P ∣ L) (hTK : a.tune.K₂=K) (hTL : a.tune.L=L)
    (hb : 0 < a.tune.b) (hB : 0 < (a.cells.B:ℝ))
    (hu : a.tune.U*u ∈ Icc (0.2:ℝ) 0.75)
    (hheight : a.height = a.tune.L*a.tune.b/2*(a.cells.c^2-a.cells.c/a.cells.B)
        -a.tune.K₂*(a.cells.D:ℝ)^2/(a.cells.M:ℝ)^2+(J:ℝ)*(a.cells.D:ℝ)^2)
    (hy : a.cells.cellD ell n (ψ a.tune.ratio a.tune.b a.tune.U u) ∈ Icc (0.19:ℝ) 0.71)
    (hθ : a.cells.θ ell ∈ Icc (0.19:ℝ) 0.71)
    (hw : a.cells.θ ell+(a.cells.B:ℝ)/a.cells.D*
        a.cells.cellD ell n (ψ a.tune.ratio a.tune.b a.tune.U u) ∈ Icc (0.19:ℝ) 0.71)
    (hv : (a.cells.U:ℝ)*ψ a.tune.ratio a.tune.b a.tune.U u ∈ Icc (0.19:ℝ) 0.71)
    (hc : Int.fract (((n-a.cells.mp*ell:ℤ):ℝ)/a.cells.m) ∈ Icc (0.19:ℝ) 0.71) :
    let x := (n:ℝ)/a.cells.U+u
    let y := a.cells.common ell n u
    let v := ψ a.tune.ratio a.tune.b a.tune.U u
    ∃ Z : ℤ, a.tune.L*a.fourLift smoothShapes q 0 0 x-(l:ℝ)*a.cells.P*x =
      Z + phase a.tune.U a.tune.L a.eta a.cells.P l y +
        a.tune.L*(phaseTaylorError a.tune.ratio a.tune.b (a.cells.X ell n) (a.cells.X₀ ell n) v+
          a.phaseEdgeError q ell n v) +
        (a.tune.K₃*(1+a.tune.κ)-1/a.tune.m)*((n-a.cells.center ell:ℤ):ℝ)^3 := by
  intro x y v
  have hfast := a.fastLift_cell n u hu
  rw [a.alignU] at hfast
  have hfast' : a.fastLift smoothShapes x=a.cells.cellLift n v := by
    simpa only [x,v,CenterData.cellLift,a.alignU] using hfast
  have hη : a.eta ≠ 0 := div_ne_zero hb.ne'
    (mul_ne_zero a.tune.Upos.ne' a.tune.Ratiopos.ne')
  have hTaylor := phaseTaylor_exact (u:=u) (X:=a.cells.X ell n) (X₀:=a.cells.X₀ ell n)
    a.tune.Ratiopos a.tune.Ratiosmall hb.ne' a.tune.Upos.ne'
  have hy' : a.tune.U*u+a.tune.ratio*a.tune.U*a.cells.X ell n=y := by
    change _=a.cells.common ell n u
    rw [a.alignU,a.alignRatio]
    rfl
  dsimp only at hTaylor
  rw [hy'] at hTaylor
  change a.cells.X ell n+v+a.tune.b*(a.cells.X ell n+v)^2/2+a.tune.b^2*(a.cells.X₀ ell n+v)^3/6 =
    (Real.exp (a.eta*y)-1)/(a.tune.U*a.eta)+(1-a.tune.ratio)*(a.cells.X ell n+
      a.tune.b*(a.cells.X ell n)^2/2+a.tune.b^2*(a.cells.X₀ ell n)^3/6)+
      phaseTaylorError a.tune.ratio a.tune.b (a.cells.X ell n) (a.cells.X₀ ell n) v at hTaylor
  obtain ⟨Z₀,hZ₀⟩ := a.cells.phase_integer_terms a.tune K L l hK hL hTK
    a.alignU a.alignm a.alignRatio hTL ell n u
  obtain ⟨Z₁,hZ₁⟩ := a.adjustCube_cell ell n v hy hv hc
  have houter := a.outer_paid_cell ell n J v hy hθ hw hB hheight
  refine ⟨Z₀+Z₁+J*(a.cells.residue ell)^2,?_⟩
  unfold fourLift
  rw [hfast',a.edge_lift_eq q ell n v]
  unfold phase
  push_cast
  have hZ₀' := hZ₀
  change a.tune.L*(a.cells.A ell+(1-a.tune.ratio)*(a.cells.X ell n+
    a.tune.b*(a.cells.X ell n)^2/2+a.tune.b^2*(a.cells.X₀ ell n)^3/6)+
    a.tune.C₃*(a.cells.X₀ ell n)^3)-(K:ℝ)*(a.cells.D:ℝ)^2*(a.cells.θ ell)^2/(a.cells.M:ℝ)^2-
    ((n-a.cells.mp*ell:ℤ):ℝ)^3/(a.cells.m:ℝ)-(l:ℝ)*a.cells.P*(x-y/a.cells.U)=_ at hZ₀'
  rw [← hTK,← a.alignU] at hZ₀'
  have he : a.tune.L/(a.tune.U*a.eta)*(Real.exp (a.eta*y)-1)=
      a.tune.L*((Real.exp (a.eta*y)-1)/(a.tune.U*a.eta)) := by ring
  rw [he]
  push_cast at hZ₀' hZ₁ houter
  linear_combination hZ₀' + hZ₁ + houter + a.tune.L*hTaylor

end LiftParameters
end KAM.III.History.LoudPhase
