import KAM.III.RationalFinalPartition

noncomputable section
namespace KAM.III
open KAM.I.Strip Finset

theorem rational_final_eta_le {P U T ell w : ℝ} {i : Fin 8} {ν : ℕ} {j : ℤ}
    (hP : 1 ≤ P) :
    rationalFinalEta P U T ell w i ν j ≤ P^(-(0.27:ℝ)) := by
  unfold rationalFinalEta
  split
  · rename_i h
    have H := (Ledger.all_bounds h.2.2.2).beta.1
    apply pow_order hP
    unfold Ledger.Point.betaExp
    linarith only [H]
  · exact le_rfl

theorem rational_final_support {P T ell w s z : ℝ} {U ν : ℕ} {u v : Seq}
    {i : Fin 8} {j n : ℤ} (hP : 1 ≤ P)
    (h : rationalSlopeMask u v U ν n s (rationalFinalEta P U T ell w i ν j) rationalCutoff z ≠ 0) :
    |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0 z| ≤
      2*P^(-(0.27:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  let η := rationalFinalEta P U T ell w i ν j
  let D := fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0 z
  have hη : 0 < η := rational_final_eta_pos hp
  have hD : |D| ≤ 2*η := by
    by_contra! hl
    have H : 2 ≤ |D/η| := by rw [abs_div,abs_of_pos hη,le_div_iff₀ hη]; exact hl.le
    have H₀ := rationalCutoff_zero H
    exact h (by simp only [rationalSlopeMask,η,D,H₀,Complex.ofReal_zero])
  exact hD.trans (mul_le_mul_of_nonneg_left (rational_final_eta_le hP) (by norm_num))

theorem rational_nonshort_lag_lower {P ell w : ℝ} {i : Fin 8} {ν : ℕ}
    (hP : 1 < P) (hν : 0 < ν) (hS : ¬rationalShortLag P ell w i ν) :
    (paperClassBounds i).2.2-w-0.00020 ≤ rationalLagExp P ν-max 0 (alpha-ell) := by
  unfold rationalShortLag at hS
  rw [rationalLagExp_eq hP hν] at hS
  have H := (Real.rpow_lt_rpow_left_iff hP).1 (lt_of_not_ge hS)
  linarith only [H]

theorem rational_class_lag_upper {P ell : ℝ} {i : Fin 8} {ν : ℕ}
    (hP : 1 < P) (hν : ν∈Finset.Ico 1 (slowLag P ell i)) :
    rationalLagExp P ν-max 0 (alpha-ell) ≤ (paperClassBounds i).2.2 := by
  let d := (paperClassBounds i).2.2+max 0 (alpha-ell)
  have hv : (ν:ℝ) ≤ P^d :=
    (Nat.cast_le.mpr (mem_Ico.mp hν).2.le).trans (slowLag_spec hP.le i).2.2
  rw [rationalLagExp_eq hP (mem_Ico.mp hν).1] at hv
  have H := (Real.rpow_le_rpow_left_iff hP).1 hv
  dsimp [d] at H
  linarith only [H]

end KAM.III
