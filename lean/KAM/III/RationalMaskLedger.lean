import KAM.III.RationalBandTarget

noncomputable section
namespace KAM.III
open Polynomial

theorem rational_plan_ledger_of_mask {P U W w ell M G : ℝ} {ν : ℕ}
    (hP : 1 < P) (hM : 1 ≤ M) (hG : 0 ≤ G) (hM' : M ≤ P^(0.00005:ℝ))
    (hG' : M*G ≤ P^(0.00015:ℝ))
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 0.00958)
    (he : max 0 (alpha-ell) ≤ 0.00958)
    {b : ℝ[X]} {U₀ : ℕ} {n : ℤ} (q : ℚ)
    (hq : (q.den:ℝ) ≤ P^(w+0.00012))
    (hlow : -(0.01459:ℝ)+w-2*rationalBinExp P (rationalLabelGroup P U W q).1 ≤
      rationalBinExp P (rationalLabelGroup P U W q).2)
    (h₁ : P^(rationalBinExp P (rationalLabelGroup P U W q).2)/M ≤ |b.eval ((n:ℝ)/U₀)|)
    (h₂ : |b.eval ((n:ℝ)/U₀)| ≤ M*P^(rationalBinExp P (rationalLabelGroup P U W q).2))
    (h₃ : |b.eval ((n:ℝ)/U₀)| ≤ G*P^(0.0484:ℝ))
    (hμ₀ : (paperClassBounds (slowClass P b U₀ n)).2.2-w-0.00020 ≤
      rationalLagExp P ν-max 0 (alpha-ell))
    (hμ₁ : rationalLagExp P ν-max 0 (alpha-ell) ≤ (paperClassBounds (slowClass P b U₀ n)).2.2) :
    Ledger.Domain (rationalPlanLedger P w ell (rationalLabelGroup P U W q) ν) := by
  let g := rationalLabelGroup P U W q
  have hγ := rational_plan_gamma (U:=U) (W:=W) hP q hq
  have hγ' : rationalBinExp P g.1 ≤ w+0.00015 := by linarith only [hγ.2]
  have hσ := rational_band_exponent_floor hw₁ hγ' hlow
  have hb := rational_class_layer_range hP hM hG hM' hG' hσ h₁ h₂ h₃
  exact rational_ledger_domain (slowClass P b U₀ n) hw₀ hw₁ hγ.1 hγ'
    hb.1 hb.2 hlow hμ₀ hμ₁ (le_max_left ..) he

end KAM.III
