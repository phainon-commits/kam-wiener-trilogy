import KAM.III.RationalFineWindow
import KAM.III.RationalNearGeometry

noncomputable section
namespace KAM.III
open Set KAM.I KAM.I.Strip

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem fine_local_c5 {ν τ X s z μ σ w N M T : ℝ}
    (hP : 1 ≤ P) (hU : 0 < U) (hU₀ : P^(0.5:ℝ) ≤ 2*U) (hU₁ : U ≤ P^(0.5:ℝ))
    (hU' : P^(0.4950501:ℝ) ≤ U) (hν : ν=P^μ) (hτ : τ=ν/U)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 0.156) (hw : 0 ≤ w) (hw' : w ≤ 0.00958)
    (hN : 0 ≤ N) (hLarge : 4*N ≤ P^(0.437:ℝ))
    (hS : U*|s| ≤ N*P^(-0.437+μ-w)) (hT : 0 < T)
    (hScale : (U*|s|/ν)*T ≤ N*P^σ)
    (hW : P^(0.4950501:ℝ)/T ≤ N*P^(0.00965-w)) (hσ : -(0.02447:ℝ) ≤ σ)
    (hD : |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 0 z| ≤ P^(-(0.025:ℝ)))
    (hM : 1 ≤ M) (hBud : 2*(N+8*Real.exp 1+8*(2*C+4*C^2)) ≤ C*M)
    (hLocal : let δ := τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U)
      let B := -(Real.log (Flow.liftJet v 1 (z/U+s))-Real.log (Flow.liftJet v 1 (z/U)))/δ
      |B| ≤ N*P^σ ∧ δ*(2*C*P^(0.0484:ℝ))+(2*C*P^(0.495:ℝ))*|s| ≤ 1)
    (k : ℕ) (hk : k ≤ 5) :
    |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s k z| ≤
      rationalJetCost C*(2*M+N^2)*P^(σ+0.00965-w) := by
  let t := z/U
  let x := X+Flow.liftJet v 0 t
  let δ := τ+Flow.liftJet v 0 (t+s)-Flow.liftJet v 0 t
  let y := x+δ
  let B := -(Real.log (Flow.liftJet v 1 (t+s))-Real.log (Flow.liftJet v 1 t))/δ
  have hν₀ : 0 < ν := by rw [hν]; positivity
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  have hp := zero_lt_one.trans_le hP
  have hg := (J.near_fine_geometry hP hU hU₀ hU₁ (z := z) hν hτ hμ hμ' hw hN hLarge hS).1
  have hδ : 0 < δ := hg.shift_pos
  have hArg := J.fast_chord_argument_small (x := x) (t := t) hδ hLocal.2
  have hDlo : 1/2 ≤ U*δ/ν := by rw [hν]; exact hg.dl
  have hDhi : U*δ/ν ≤ 2 := by rw [hν]; exact hg.du
  have hHit : |chordLog u δ x-B| ≤ (8*Real.exp 1)*P^σ := by
    have H := J.fast_slope_small_chord hδ (x := x) rfl rfl rfl rfl hDlo hArg hD
    exact H.trans (mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity))
  have hδSmall : (2*C+4*C^2)*P^(0.14:ℝ)*(2*δ) ≤ (8*(2*C+4*C^2))*P^σ := by
    calc
      _ ≤ (2*C+4*C^2)*P^(0.14:ℝ)*(2*(4*P^(μ-0.5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg.shift.2 (by norm_num)) (by positivity)
      _ = (8*(2*C+4*C^2))*P^(μ-0.36) := by
        rw [show (2*C+4*C^2)*P^(0.14:ℝ)*(2*(4*P^(μ-0.5))) =
          (8*(2*C+4*C^2))*(P^(0.14:ℝ)*P^(μ-0.5)) by ring,← Real.rpow_add hp,
          show (0.14:ℝ)+(μ-0.5)=μ-0.36 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
  have hY : X+τ+Flow.liftJet v 0 (t+s)=y := by dsimp [y,x,δ]; ring
  refine J.local_fast_slope_jets hP hU' hν₀ (δ := δ) rfl hδ.le hDhi hN hM hT hw' hσ hScale hW ?_ k hk
  dsimp only
  rw [hY]
  intro p hp'
  have hxy : x ≤ y := by dsimp [y]; linarith
  rw [min_eq_left hxy,max_eq_right hxy] at hp'
  exact (J.slope_derivative_from_chord hP hδ hp' hLocal.1 hHit hδSmall).trans
    ((mul_le_mul_of_nonneg_right hBud (by positivity : 0 ≤ P^σ)).trans_eq (by ring))

end Flow.EndpointJets
end KAM.III
