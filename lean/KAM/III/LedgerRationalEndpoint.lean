import KAM.III.RationalEndpointSlope
import KAM.III.LedgerRationalCutoff

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem global_fast_slope_jets (hP : 1 ≤ P) (hU : P^(0.4950501:ℝ) ≤ U)
    {ν τ X s z δ N w μ : ℝ} (hν : 0 < ν) (hν' : ν=P^μ)
    (hδ : δ=τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U))
    (hδ₀ : 0 ≤ δ) (hδ₁ : U*δ/ν ≤ 2)
    (hN : 0 ≤ N) (hw : 0 ≤ w) (hs : U* |s| ≤ N*P^(-0.437+μ-w))
    (k : ℕ) (hk : k ≤ 5) :
    |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s k z| ≤
      rationalJetCost C*(2+N)*P^(0.059:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hUp := (Real.rpow_pos_of_pos hp (0.4950501:ℝ)).trans_le hU
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  have hR : P^(0.14:ℝ) ≤ U*P^(0.0484:ℝ) := by
    refine ((pow_order hP (show (0.14:ℝ) ≤ 0.4950501+0.0484 by norm_num))).trans ?_
    rw [Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right hU (by positivity)
  have H := J.fast_slope_jets hP hU (τ := τ) (X := X) (s := s) (z := z) hν (R := P^(0.0484:ℝ)) (by positivity) hR
    (fun t _ => J.first t) k hk
  dsimp only at H
  rw [← hδ,abs_of_nonneg hδ₀] at H
  have hA : (U/ν)*(P^(0.0484:ℝ)*δ) ≤ 2*P^(0.059:ℝ) := by
    calc
      _ = (U*δ/ν)*P^(0.0484:ℝ) := by ring
      _ ≤ 2*P^(0.0484:ℝ) := mul_le_mul_of_nonneg_right hδ₁ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by norm_num)) (by norm_num)
  have hS : (U/ν)*(P^(0.4950501:ℝ)* |s|) ≤ N*P^(0.059:ℝ) := by
    calc
      _ = (U* |s|/ν)*P^(0.4950501:ℝ) := by ring
      _ ≤ ((N*P^(-0.437+μ-w))/ν)*P^(0.4950501:ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hν.le) (by positivity)
      _ = N*P^(-0.437+μ-w-μ+0.4950501) := by
        rw [hν',mul_div_assoc,← Real.rpow_sub hp,mul_assoc,← Real.rpow_add hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hN
  refine H.trans ?_
  rw [mul_assoc,mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hA hS) (rationalJetCost_nonneg hC)).trans_eq (by ring)

theorem local_fast_slope_jets (hP : 1 ≤ P) (hU : P^(0.4950501:ℝ) ≤ U)
    {ν τ X s z δ N M σ w T : ℝ} (hν : 0 < ν)
    (hδ : δ=τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U))
    (hδ₀ : 0 ≤ δ) (hδ₁ : U*δ/ν ≤ 2)
    (hN : 0 ≤ N) (hM : 1 ≤ M) (hT : 0 < T)
    (hw : w ≤ 0.00958) (hσ : -(0.02447:ℝ) ≤ σ)
    (hs : (U* |s|/ν)*T ≤ N*P^σ)
    (hW : P^(0.4950501:ℝ)/T ≤ N*P^(0.00965-w))
    (hA : let x := X+Flow.liftJet v 0 (z/U)
      let y := X+τ+Flow.liftJet v 0 (z/U+s)
      ∀ t ∈ Icc (min x y) (max x y), |Flow.slopeJet u 1 t| ≤ C*(M*P^σ))
    (k : ℕ) (hk : k ≤ 5) :
    |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s k z| ≤
      rationalJetCost C*(2*M+N^2)*P^(σ+0.00965-w) := by
  have hp := zero_lt_one.trans_le hP
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hR : P^(0.14:ℝ) ≤ U*(M*P^σ) := by
    calc
      _ ≤ P^(0.4950501+σ) := pow_order hP (by linarith)
      _ ≤ U*P^σ := by rw [Real.rpow_add hp]; exact mul_le_mul_of_nonneg_right hU (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hM)
        ((Real.rpow_pos_of_pos hp (0.4950501:ℝ)).trans_le hU).le
  have H := J.fast_slope_jets hP hU hν (R := M*P^σ) (by positivity) hR hA k hk
  dsimp only at H
  rw [← hδ,abs_of_nonneg hδ₀] at H
  have hA₀ : (U/ν)*(M*P^σ*δ) ≤ 2*M*P^(σ+0.00965-w) := by
    calc
      _ = (U*δ/ν)*(M*P^σ) := by ring
      _ ≤ 2*(M*P^σ) := mul_le_mul_of_nonneg_right hδ₁ (by positivity)
      _ = (2*M)*P^σ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
  have hS : (U/ν)*(P^(0.4950501:ℝ)* |s|) ≤ N^2*P^(σ+0.00965-w) := by
    calc
      _ = ((U* |s|/ν)*T)*(P^(0.4950501:ℝ)/T) := by field_simp [hT.ne']
      _ ≤ (N*P^σ)*(N*P^(0.00965-w)) := mul_le_mul hs hW (by positivity) (by positivity)
      _ = _ := by
        rw [show (N*P^σ)*(N*P^(0.00965-w))=N^2*(P^σ*P^(0.00965-w)) by ring,← Real.rpow_add hp]
        congr 2
        ring
  refine H.trans ?_
  rw [mul_assoc,mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hA₀ hS) (rationalJetCost_nonneg hC)).trans_eq (by ring)

end Flow.EndpointJets
end KAM.III
