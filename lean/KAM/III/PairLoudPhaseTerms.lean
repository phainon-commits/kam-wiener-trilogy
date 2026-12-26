import KAM.III.PairLoudPaid
import KAM.III.PairLoudRows

noncomputable section
namespace KAM.III.History.LoudPhase

def taylorRemainder3 (b x : ℝ) : ℝ :=
  x+b*x^2/2+b^2*x^3/6-exponentialPrimitive b x

def phaseTaylorError (ratio b X X₀ v : ℝ) : ℝ :=
  taylorRemainder3 b (X+v)-(1-ratio)*taylorRemainder3 b X +
    b^2/6*((X₀+v)^3-(X+v)^3-(1-ratio)*(X₀^3-X^3))

theorem phaseTaylor_exact {ratio b U u X X₀ : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1)
    (hb : b ≠ 0) (hU : U ≠ 0) :
    let η := b/(U*ratio)
    let v := ψ ratio b U u
    let y := U*u+ratio*U*X
    X+v+b*(X+v)^2/2+b^2*(X₀+v)^3/6 =
      (Real.exp (η*y)-1)/(U*η)+(1-ratio)*(X+b*X^2/2+b^2*X₀^3/6)+phaseTaylorError ratio b X X₀ v := by
  intro η v y
  have H := exp_primitive_comp (u:=u) (X:=X) hRat hRat₁ hb hU
  change exponentialPrimitive b (X+v) =
      (1-ratio)*exponentialPrimitive b X+(Real.exp (η*y)-1)/(U*η) at H
  unfold phaseTaylorError taylorRemainder3
  rw [H]
  ring

namespace CenterData
variable (d : CenterData)

theorem phase_integer_terms (T : Tuning) (K L l : ℤ)
    (hK : d.M ∣ K) (hL : d.P ∣ L) (hT : T.K₂=K) (hTU : T.U=d.U)
    (hTm : T.m=d.m) (hRat : T.ratio=d.ratio) (hTL : T.L=L) (ell n : ℤ) (u : ℝ) :
    let N := (n-d.center ell : ℤ)
    let X := d.X ell n
    let X₀ := d.X₀ ell n
    let θ := d.θ ell
    let x := (n:ℝ)/d.U+u
    let y := d.common ell n u
    ∃ J : ℤ, T.L*(d.A ell+(1-T.ratio)*(X+T.b*X^2/2+T.b^2*X₀^3/6)+T.C₃*X₀^3)
      -(K:ℝ)*(d.D:ℝ)^2*θ^2/(d.M:ℝ)^2
      -((n-d.mp*ell:ℤ):ℝ)^3/d.m-(l:ℝ)*d.P*(x-y/d.U) =
        J+(T.K₃*(1+T.κ)-1/T.m)*(N:ℝ)^3 := by
  intro N X X₀ θ x y
  obtain ⟨Jlin,hJlin⟩ := d.paid_linear hL (dvd_mul_left d.P l) ell n u
  obtain ⟨Jquad,hJquad⟩ := d.quadratic_integer ell n K hK
  obtain ⟨Jcube,hJcube⟩ := d.paid_cube_mod ell n
  have hU : (d.U:ℝ) ≠ 0 := by exact_mod_cast d.Upos.ne'
  have hq := T.quadratic_mass
  have hQuad : T.L*((1-T.ratio)*T.b*X^2/2)=(K:ℝ)*((n:ℝ)-d.U*d.A ell)^2 := by
    rw [← hT,← hq,hTU]
    unfold X CenterData.X
    field_simp
  have hCubic : T.L*((1-T.ratio)*T.b^2*X₀^3/6+T.C₃*X₀^3)=T.K₃*(1+T.κ)*(N:ℝ)^3 := by
    rw [show X₀=(N:ℝ)/T.U by unfold X₀ N CenterData.X₀; rw [hTU]]
    have H := T.correction_cubic (N:ℝ)
    nlinarith only [H]
  have hLin : T.L*(d.A ell+(1-T.ratio)*X)-(l:ℝ)*d.P*(x-y/d.U)=Jlin := by
    rw [hTL,hRat]
    push_cast at hJlin
    exact hJlin
  push_cast at hJcube
  refine ⟨Jlin+Jquad-Jcube,?_⟩
  push_cast
  rw [hTm]
  unfold N θ at *
  push_cast at hCubic ⊢
  linear_combination hLin + hQuad + hJquad + hCubic - hJcube

end CenterData

end KAM.III.History.LoudPhase
