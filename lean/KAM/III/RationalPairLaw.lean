import KAM.III.RationalActualGroup

noncomputable section
namespace KAM.III
open KAM.I.Strip

def RationalIntervalLaw (u v Jd : Seq) (P U L M : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ ν z s w γ n₀ a b : ℝ,
    ∀ d : RationalSignedIntervalData u v P U ν z s L M w γ n₀ a b,
      ‖rationalIntervalValue u v Jd χ P U ν z s L a b d.ledger.betaExp‖ ≤
        rationalIntervalConstant M*P^(-(w-γ+0.0002))*(b-a+P^(-(0.1205+n₀)))

def RationalLabelLaw (P U : ℝ) : Prop :=
  ∀ q : ℚ, (q.den:ℝ) ≤ P^(0.00972:ℝ) →
    1/(8*(q.den:ℝ)^2) ≤ |(q:ℝ)-P/U|

end KAM.III
