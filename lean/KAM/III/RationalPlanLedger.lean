import KAM.III.RationalPlanLabels
import KAM.III.RationalClassLayer

noncomputable section
namespace KAM.III
open Finset

def rationalBinExp (P : ℝ) (k : ℤ) : ℝ := (k:ℝ)*Real.log 2/Real.log P

def rationalPlanLedger (P w ell : ℝ) (g : ℤ×ℤ) (ν : ℕ) : Ledger.Point :=
  rationalLedgerPoint w (rationalBinExp P g.1) (rationalBinExp P g.2)
    (rationalLagExp P ν) (max 0 (alpha-ell))

theorem rationalPlanLedger_coords (P w ell : ℝ) (g : ℤ×ℤ) (ν : ℕ) :
    let p := rationalPlanLedger P w ell g ν
    p.wExp=w ∧ p.gExp=rationalBinExp P g.1 ∧ p.sExp=rationalBinExp P g.2 ∧
      p.mu/100000=rationalLagExp P ν ∧ p.e/100000=max 0 (alpha-ell) := by
  dsimp [rationalPlanLedger]
  exact rational_ledger_phys _ _ _ _ _

theorem rational_plan_label_dyadic {P U W : ℝ} (hP : 1 < P) (q : ℚ)
    (hSize : 0 < rationalLabelSize P U W q) :
    let g := rationalLabelGroup P U W q
    P^(rationalBinExp P g.1) ≤ (q.den:ℝ) ∧ (q.den:ℝ) < 2*P^(rationalBinExp P g.1) ∧
    P^(rationalBinExp P g.2) ≤ rationalLabelSize P U W q ∧
    rationalLabelSize P U W q < 2*P^(rationalBinExp P g.2) := by
  have hD : 0 < (q.den:ℝ) := Nat.cast_pos.mpr q.den_pos
  exact ⟨(rational_dyadic_scale hP hD).1,(rational_dyadic_scale hP hD).2,rational_dyadic_scale hP hSize⟩

theorem rational_plan_gamma {P U W w : ℝ} (hP : 1 < P) (q : ℚ)
    (hq : (q.den:ℝ) ≤ P^(w+0.00012)) :
    let g := rationalLabelGroup P U W q
    0 ≤ rationalBinExp P g.1 ∧ rationalBinExp P g.1 ≤ w+0.00012 := by
  have hd : 0 < (q.den:ℝ) := Nat.cast_pos.mpr q.den_pos
  have hd₁ : 1 ≤ (q.den:ℝ) := Nat.one_le_cast.mpr q.den_pos
  constructor
  · change 0 ≤ rationalBinExp P (rationalDyadicIndex q.den)
    have h₁ : 0 ≤ Real.log (q.den:ℝ)/Real.log 2 :=
      div_nonneg (Real.log_nonneg hd₁) (Real.log_nonneg (by norm_num))
    have h₀ : 0 ≤ rationalDyadicIndex q.den := Int.floor_nonneg.mpr h₁
    unfold rationalBinExp
    exact div_nonneg (mul_nonneg (show (0:ℝ) ≤ (rationalDyadicIndex q.den:ℝ) by exact_mod_cast h₀) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg hP.le)
  · exact (Real.rpow_le_rpow_left_iff hP).1 ((rational_dyadic_scale hP hd).1.trans hq)

end KAM.III
