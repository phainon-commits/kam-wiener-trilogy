import KAM.III.LedgerSignedScale
import KAM.III.RationalSlopeJet
import KAM.III.FlowJetData

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Finset Set FastExpr

theorem rational_jet_secant {f d : ℝ → ℝ} {x y M : ℝ}
    (hf : ∀ t, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc (min x y) (max x y), |d t| ≤ M) :
    |f y-f x| ≤ M* |y-x| := by
  rcases le_total x y with h|h
  · have H := signed_secant h (fun t _ => hf t) (fun t ht =>
      abs_le.mp (hd t (by simpa only [min_eq_left h,max_eq_right h] using ht)))
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [H.1],H.2⟩
  · have H := signed_secant h (fun t _ => hf t) (fun t ht =>
      abs_le.mp (hd t (by simpa only [min_eq_right h,max_eq_left h] using ht)))
    rw [abs_sub_comm (f y) (f x),abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [H.1],H.2⟩

def rationalJetCost (C : ℝ) :=
  C*(∑ k ∈ range 6, (FastExpr.derivativeProduct k).lip (2*C))

theorem rationalJetCost_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ rationalJetCost C := by
  unfold rationalJetCost
  exact mul_nonneg hC (sum_nonneg (fun k _ => (derivativeProduct k).lip_nonneg (by positivity)))

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem scaled_slope_atoms (hP : 1 ≤ P) (hU : P^(0.4950501:ℝ) ≤ U)
    (k : ℕ) (hk : k ≤ 5) (x : ℝ) :
    |Flow.slopeJet u k x/U^k| ≤ 2*C := by
  have hU₀ : 1 ≤ U := (Real.one_le_rpow hP (by norm_num)).trans hU
  have hUp := zero_lt_one.trans_le hU₀
  have hC : 0 ≤ C := (zero_le_one.trans J.positive)
  rw [abs_div,abs_of_pos (pow_pos hUp _)]
  apply (div_le_iff₀ (pow_pos hUp _)).2
  rcases k with _|_ |k
  · simp only [pow_zero,mul_one,abs_of_nonneg ((show (0:ℝ) ≤ 1/2 by norm_num).trans (J.slope x).1)]
    linarith [J.positive,(J.slope x).2]
  · rw [pow_one]
    have hA : P^(0.0484:ℝ) ≤ U := (pow_order hP (by norm_num)).trans hU
    refine (J.first x).trans ((mul_le_mul_of_nonneg_left hA hC).trans ?_)
    nlinarith only [mul_nonneg hC hUp.le]
  · have hA : P^(0.14:ℝ) ≤ U := (pow_order hP (by norm_num)).trans hU
    refine (J.rest k (by omega) x).trans ((mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_)
    have hB : U^(k+1) ≤ U^(k+2) := pow_le_pow_right₀ hU₀ (by omega)
    have H := mul_le_mul_of_nonneg_left hB hC
    rw [pow_succ U k] at H
    nlinarith only [H,mul_nonneg hC (pow_nonneg hUp.le (k+2))]

theorem scaled_fast_atoms (hP : 1 ≤ P) (hU : P^(0.4950501:ℝ) ≤ U)
    (k : ℕ) (hk : k ≤ 5) (x : ℝ) :
    |Flow.liftJet v (k+1) x/U^k| ≤ 2*C := by
  have hU₀ : 1 ≤ U := (Real.one_le_rpow hP (by norm_num)).trans hU
  have hUp := zero_lt_one.trans_le hU₀
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  rw [abs_div,abs_of_pos (pow_pos hUp _)]
  apply (div_le_iff₀ (pow_pos hUp _)).2
  cases k with
  | zero =>
    simp only [pow_zero,mul_one,abs_of_nonneg ((show (0:ℝ) ≤ 1/2 by norm_num).trans (J.psi x).1)]
    linarith [J.positive,(J.psi x).2]
  | succ k =>
    refine (J.chart k (by omega) x).trans ((mul_le_mul_of_nonneg_left hU (by positivity)).trans ?_)
    rw [pow_succ U k]
    nlinarith only [mul_nonneg (mul_nonneg hC (pow_nonneg hUp.le k)) hUp.le]

end Flow.EndpointJets
end KAM.III
