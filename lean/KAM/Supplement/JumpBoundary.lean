import KAM.Supplement.JumpLog
import KAM.Supplement.JumpDelayEdge

/-! Dependence of the counting question on the delayed row. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {hw : Irrational ω} (h : WidePairs hw)

/-- A uniform positive margin above the target already suffices at the zero observation. -/
theorem zero_budget_from_delay {z δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ᶠ j in atTop, z+δ ≤ h.delayRatio j) :
    ∀ᶠ j in atTop, ∀ (m : ℕ) (l : Loss) (b : CountRange),
      nu l b ω (h.P j) (h.Q j) m z = 0 :=
  (wide_inputs h).nu_eq_zero_of_delay_margin hδ ha

/-- The superlogarithmic budget keeps the varying maximum even for bounded delay. -/
theorem growing_with_delay {n : ℕ → ℕ}
    (hn : Tendsto (fun j => (n j:ℝ)/log (h.P j)) atTop atTop) (b : CountRange) :
    asymptoticRisk ω h.P h.Q (fun j => counted b (h.P j) (h.P j-1) (n j))
      (fun j => max (Zd 1) (h.delayRatio j)) ∧
    asymptoticRisk ω h.P h.Q (fun j => counted b (h.P j) (cut (h.P j)) (n j))
      (fun j => max Profile.K (h.delayRatio j)) :=
  (wide_inputs h).superlog_max hn b

end KAM.Supplement
