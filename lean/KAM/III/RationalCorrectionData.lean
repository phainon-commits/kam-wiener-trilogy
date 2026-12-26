import KAM.III.CellActual
import KAM.III.RationalBrightTransport

noncomputable section
namespace KAM.III
open KAM.I.Strip KAM.I KAM.II

theorem rational_actual_correction_data {U : ℕ} {ω P t C : ℝ} {u v Jt Jd : Seq}
    (A : Cells.Actual U ω P t C u v Jt Jd) (hP : 1 ≤ P) (hU : 0 < U)
    (hU₂ : (U:ℝ)^2 ≤ P) (hLarge : Flow.jetCost ≤ P^(0.2049:ℝ)) :
    (∀ x, HasDerivAt (value Jt) (evalJet Jt 1 x) x) ∧
      (∀ x, HasDerivAt (value Jd) (evalJet Jd 1 x) x) ∧
      Continuous (evalJet Jt 1) ∧ Continuous (evalJet Jd 1) ∧
      (∀ x, |evalJet Jt 1 x| ≤ P^(-(0.8:ℝ))) ∧
      (∀ x, |evalJet Jd 1 x| ≤ P^(-(0.8:ℝ))) ∧
      (∀ x, |evalJet Jd 1 x| ≤ Flow.jetCost*U^3*High.gamma P t) := by
  obtain ⟨ρ,hρ,ht,hd⟩ := A.strip
  have hp := zero_lt_one.trans_le hP
  have hU₀ : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hU₃ : (U:ℝ)^3 ≤ P^(1.5:ℝ) := by
    have hRoot : (U:ℝ) ≤ P^(0.5:ℝ) := by
      rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt hU₀.le hp.le).2 hU₂
    have H := pow_le_pow_left₀ hU₀.le hRoot 3
    rw [← Real.rpow_natCast (P^(0.5:ℝ)) 3,← Real.rpow_mul hp.le] at H
    norm_num at H ⊢
    exact H
  have hΓ := Flow.Under.gamma hP A.small.1.le A.small.2
  have hCtrl : Flow.jetCost*U^3*High.gamma P t ≤ P^(-(0.8:ℝ)) := calc
    _ ≤ P^(0.2049:ℝ)*P^(1.5:ℝ)*P^(-(2.5049499:ℝ)) :=
      mul_le_mul (mul_le_mul hLarge hU₃ (by positivity) (by positivity)) hΓ.le hΓ.nn (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; exact pow_order hP (by norm_num)
  refine ⟨Cells.value_deriv hρ ht,Cells.value_deriv hρ hd,Cells.jet_cont hρ ht 1,Cells.jet_cont hρ hd 1,
    ?_,?_,Cells.direct_slope A.physical hρ hd⟩
  · intro x
    rw [← iteratedDeriv_evalJet hρ ht 1]
    exact A.transmitted.first x
  · intro x
    exact (Cells.direct_slope A.physical hρ hd x).trans hCtrl

end KAM.III
