import KAM.II.PickOne
import KAM.II.UniformPhase

/-! The upper estimate and the selection property needed by the
arithmetic comparisons. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)

def amplitude (ω r t : ℝ) (P q : ℕ) (x : ℝ) :=
  (Nat.gcd q P:ℝ)/P * Real.sqrt (t*x*K ω r q)

theorem amplitude_nonneg (ω r t : ℝ) (P q : ℕ) (x : ℝ) :
    0 ≤ amplitude ω r t P q x := by unfold amplitude;positivity

theorem amplitude_eq (ω r t : ℝ) (P q : ℕ) (x : ℝ) :
    amplitude ω r t P q x = Real.sqrt (t*x*singletonWeight ω r P q)/P := by
  unfold amplitude singletonWeight
  rw [show t*x*((Nat.gcd q P:ℝ)^2*K ω r q) = (Nat.gcd q P:ℝ)^2*(t*x*K ω r q) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),div_mul_eq_mul_div]

def PureUpper (ω r s t U : ℝ) : Prop :=
  ∀ {q P L : ℕ} {g : X}, 0 < q → 0 < P → OneMode q g → ‖g‖ ≤ t →
    ResidueBound P (transported ω r s L g) (U*(1+amplitude ω r t P q L))

def Picked (ω r s t D : ℝ) : Prop :=
  ∀ {k q P : ℕ}, 0 < q → 10*q ≤ k → 0 < P → P ≤ k →
    ∃ L : ℕ, k ≤ L ∧ L ≤ 4*k ∧ Nat.gcd q P ∣ L ∧
      amplitude ω r t P q k ≤ D * projectedMass P L (transported ω r s L (halfInput t q))

structure PureLaws (ω r s t U D : ℝ) : Prop where
  upper : PureUpper ω r s t U
  lower : Picked ω r s t D

end KAM.II
