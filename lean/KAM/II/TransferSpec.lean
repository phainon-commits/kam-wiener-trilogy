import KAM.II.TransferCharge
import KAM.II.TransferCurvature
import KAM.II.TransferResponse
import KAM.II.ResidueCost
import KAM.II.RealCosine

noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

namespace Transfer
variable {N : ℕ} {P Q B t : ℝ} {w : Window ω N}

def lowerCost (s C : ℝ) := 2*C^2*2^s

def errorCost (γ r s : ℝ) :=
  outputFactor s * fullCost Window.residueConstant (dampCost (r-s) γ)

def mainCost (s : ℝ) := outputFactor s * front Window.residueConstant

def factor (γ r s : ℝ) :=
  let D := lowerCost s Window.residueConstant
  let E := |errorCost γ r s|
  2*|mainCost s| + 2*E + 2*D*(1+E) + 1

theorem lowerCost_pos (s : ℝ) : 0 < lowerCost s Window.residueConstant := by
  have := Window.residueConstant_pos
  unfold lowerCost
  positivity

theorem factor_positive (γ r s : ℝ) : 0 < factor γ r s := by
  have := lowerCost_pos s
  unfold factor
  dsimp
  positivity

theorem factor_pos (γ r : ℝ) (_hs : 0 ≤ s) : 0 < factor γ r s :=
  factor_positive γ r s

def threshold (τ γ C r s : ℝ) :=
  1 / (100 * (1 + |slopeCost τ γ C r s|) * (1 + factor γ r s))

theorem threshold_positive (τ γ C r s : ℝ) :
    0 < threshold τ γ C r s := by
  have := factor_positive γ r s
  unfold threshold
  positivity

theorem threshold_pos (_h : Shell.Regime ω τ γ C r) (_hs : 0 ≤ s) :
    0 < threshold τ γ C r s := threshold_positive _ _ _ _ _

structure Bounds (ω r s : ℝ) (f : X) (L : ℕ) (G S M ratio T B : ℝ) : Prop where
  coarse : ∀ z hz, ‖column ω r s f (cosine L z hz)‖ ≤ B * G * (1+M)
  fine : ∀ z hz, ‖column ω r s f (cosine L z hz)‖ ≤ B * G * (S+1+ratio*M)
  coarse_lower : G*S ≤ B * (‖column ω r s f (cosine L 1 norm_one)‖ +
    ‖column ω r s f (cosine L Complex.I Complex.norm_I)‖ + G*(1+T*M))
  lower : G*S ≤ B * (‖column ω r s f (cosine L 1 norm_one)‖ +
    ‖column ω r s f (cosine L Complex.I Complex.norm_I)‖ + G*(1+ratio*M))

def Law (ω τ γ C r s : ℝ) (N : ℕ) (w : Window ω N) : Prop :=
  ∀ {L : ℕ} {f : X} {t M : ℝ}, w.InRange (r-s) L → ‖f‖ ≤ t → t ≤ Shell.small τ C r →
    t ≤ threshold τ γ C r s → proj N f = f →
    ResidueBound w.P (carrier (L:ℤ) (axis ω r s f)) M →
    Bounds ω r s f L (gain (r-s) w.P w.Q L)
      (projectedMass w.P L (carrier (L:ℤ) (axis ω r s f))) M ((L:ℝ)/w.Q)
      (slopeCost τ γ C r s * t) (factor γ r s)

end Transfer
end KAM.II
