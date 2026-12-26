import KAM.III.RationalCandidate
import KAM.III.FineGeometry

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem near_fine_geometry {ν τ s z μ w N : ℝ}
    (hP : 1 ≤ P) (hU : 0 < U) (hU₀ : P^(0.5:ℝ) ≤ 2*U) (hU₁ : U ≤ P^(0.5:ℝ))
    (hν : ν=P^μ) (hτ : τ=ν/U) (hμ : 0 ≤ μ) (hμ' : μ ≤ 0.156) (hw : 0 ≤ w)
    (hN : 0 ≤ N) (hLarge : 4*N ≤ P^(0.437:ℝ))
    (hs : U*|s| ≤ N*P^(-0.437+μ-w)) :
    let δ := τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U)
    let ψ₁ := Flow.liftJet v 1 (z/U)
    let ψ₂ := Flow.liftJet v 1 (z/U+s)
    FineGeometry P U μ δ ψ₁ ψ₂ ∧ |δ/τ-1| ≤ 2*N*P^(-0.437-w) := by
  let δ := τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U)
  let ψ₁ := Flow.liftJet v 1 (z/U)
  let ψ₂ := Flow.liftJet v 1 (z/U+s)
  have hp := zero_lt_one.trans_le hP
  have hν₀ : 0 < ν := by rw [hν]; positivity
  have hd : |δ/τ-1| ≤ 2*N*P^(-0.437-w) :=
    rational_chord_relative_error hP hU hν₀ (by norm_num) hτ rfl hν
      (fun x => J.dψ 0 x) (fun x => by
        rw [abs_of_nonneg ((show (0:ℝ)≤1/2 by norm_num).trans (J.psi x).1)]
        exact (J.psi x).2) hs
  have hSmall : 2*N*P^(-0.437-w) ≤ 1/2 := by
    calc
      _ ≤ 2*N*P^(-(0.437:ℝ)) := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
      _ = (2*N)/(P^(0.437:ℝ)) := by rw [Real.rpow_neg hp.le,div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ (pow_pos_of_large hP _)).2 (by linarith)
  have hg := rational_chord_geometry hU hν₀ hτ (hd.trans hSmall)
  rw [hν] at hg
  change FineGeometry P U μ δ ψ₁ ψ₂ ∧ _
  exact ⟨⟨hP,hU₀,hU₁,hμ,by linarith,hg.1,hg.2,J.psi _,J.psi _⟩,hd⟩

end Flow.EndpointJets
end KAM.III
