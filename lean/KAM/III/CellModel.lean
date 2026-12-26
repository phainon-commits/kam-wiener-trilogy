import KAM.III.CellCarrier
import KAM.III.FlowEndpoints

/-! The phase and its first two physical derivatives for a column. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


def model (u v f g : Strip.Seq) (x : ℝ) :=
  liftJet u 0 (liftJet v 0 x) + value f x + value g x

def principal (u v : Strip.Seq) (x : ℝ) :=
  slopeJet u 0 (liftJet v 0 x)*liftJet v 1 x

def curvature (u v : Strip.Seq) (x : ℝ) :=
  slopeJet u 1 (liftJet v 0 x)*liftJet v 1 x^2+
    slopeJet u 0 (liftJet v 0 x)*liftJet v 2 x

def velocity (u v f g : Strip.Seq) (x : ℝ) :=
  principal u v x + evalJet f 1 x + evalJet g 1 x

def accel (u v f g : Strip.Seq) (x : ℝ) :=
  curvature u v x + evalJet f 2 x + evalJet g 2 x

def column (L : ℕ) (H : ℝ → ℝ) (x : ℝ) := (L:ℝ)*H x

structure PhysicalData (U : ℕ) (p C : ℝ) (u v f g : Strip.Seq) : Prop where
  jets : EndpointJets u v U p C
  slow : ∀ x, HasDerivAt (liftJet u 0) (slopeJet u 0 x) x
  fast : ∀ i : ℤ, Function.Periodic (value v) (node U i)
  first : ∀ x, HasDerivAt (model u v f g) (velocity u v f g x) x
  second : ∀ x, HasDerivAt (velocity u v f g) (accel u v f g x) x
  regular : Continuous (accel u v f g)
  slope_error : ∀ x, |velocity u v f g x-principal u v x| ≤ p^(-0.79:ℝ)
  curve_error : ∀ x, |accel u v f g x-curvature u v x| ≤ p^(0.001:ℝ)

theorem principal_deriv (h : EndpointJets u v U p C) (x : ℝ) :
    HasDerivAt (principal u v) (curvature u v x) x := by
  have he := ((h.dA 0 _).comp x (h.dψ 0 x)).mul (h.dψ 1 x)
  unfold curvature
  rw [sq,← mul_assoc]
  exact he

theorem eval_zero (f : Strip.Seq) : evalJet f 0 = value f := by
  ext x
  simp [evalJet,value,fourierJet_zero]

theorem value_deriv (hρ : 0 < ρ) (hf : Mem ρ f) (x : ℝ) :
    HasDerivAt (value f) (evalJet f 1 x) x := by
  simpa only [eval_zero] using evalJet_hasDeriv hρ hf 0 x

end KAM.III.Cells
