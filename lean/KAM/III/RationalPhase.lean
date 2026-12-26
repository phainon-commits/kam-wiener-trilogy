import KAM.III.RationalShift
import KAM.III.SignedProxy

noncomputable section
namespace KAM.III

def fastPurePhase (F ψ : ℝ → ℝ) (L U τ X s z : ℝ) : ℝ :=
  L*(F (X+τ+ψ (z/U+s))-F (X+ψ (z/U)))

theorem fastPurePhase_exact (F ψ : ℝ → ℝ) (L U τ X s z : ℝ) :
    let x := X+ψ (z/U)
    let δ := τ+ψ (z/U+s)-ψ (z/U)
    fastPurePhase F ψ L U τ X s z = signedPhase L δ F F x := by
  unfold fastPurePhase signedPhase
  dsimp only
  rw [show X+ψ (z/U)+(τ+ψ (z/U+s)-ψ (z/U))=X+τ+ψ (z/U+s) by ring]

theorem fastPurePhase_hasDeriv {F A ψ ψ' : ℝ → ℝ} {L U ν τ X s z : ℝ}
    (hU : U ≠ 0) (hν : ν ≠ 0)
    (hA : ∀ x, HasDerivAt F (A x) x) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) :
    HasDerivAt (fastPurePhase F ψ L U τ X s)
      ((L*ν/U^2)*fastSlope A ψ ψ' U ν τ X (z/U) s) z := by
  have hu : HasDerivAt (fun q : ℝ => q/U) (1/U) z :=
    (hasDerivAt_id z).div_const U
  have hv := hu.add_const s
  have ha := ((hψ (z/U+s)).comp z hv).const_add (X+τ)
  have hb := ((hψ (z/U)).comp z hu).const_add X
  have h₁ := (hA (X+τ+ψ (z/U+s))).comp z ha
  have h₀ := (hA (X+ψ (z/U))).comp z hb
  have H := (h₁.sub h₀).const_mul L
  have he : (L*ν/U^2)*fastSlope A ψ ψ' U ν τ X (z/U) s =
      L*(A (X+τ+ψ (z/U+s))*(ψ' (z/U+s)*(1/U))-
        A (X+ψ (z/U))*(ψ' (z/U)*(1/U))) := by
    unfold fastSlope
    field_simp [hU,hν]
  rw [he]
  exact H
end KAM.III
