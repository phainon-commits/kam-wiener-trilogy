import KAM.III.ProfileCertificateComparison

/-! Regroup the weighted reference energy by Fourier separation. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

def referenceCorrelation (d : ℤ) : ℝ := ∑' j : ℤ, signedWeight j*signedWeight (j+d)

theorem correlation_summable (d : ℤ) :
    Summable (fun j : ℤ => signedWeight j*signedWeight (j+d)) := by
  apply Summable.of_norm_bounded (weight_summable.mul_right W)
  intro j
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,signedWeight_abs,signedWeight_abs]
  exact mul_le_mul_of_nonneg_left (w_peak _) (weight_nonneg _)

theorem correlation_even : Function.Even referenceCorrelation := by
  intro d
  let e : ℤ ≃ ℤ := Equiv.addRight d
  unfold referenceCorrelation
  rw [← e.tsum_eq (fun j => signedWeight j*signedWeight (j+ -d))]
  apply tsum_congr
  intro j
  change signedWeight (j+d)*signedWeight (j+d+ -d) = _
  rw [add_neg_cancel_right,mul_comm]

theorem referenceEnergy_series :
    weightedEnergy referenceSeq = ∑' d : ℤ, (p d.natAbs:ℝ)*referenceCorrelation d := by
  have hs : HasSum (pairValue referenceSeq) (weightedEnergy referenceSeq) :=
    weighted_pair_sum (fun j => (anchoredSeq_norm (u:=fun _ => 1) (fun _ => norm_one) j).le)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun v => (v.2+v.1,v.2)
      invFun := fun v => (v.1-v.2,v.2)
      left_inv := fun v => by simp [add_comm]
      right_inv := fun v => by simp }
  have he := e.summable_iff.mpr hs.summable
  change Summable (fun v => pairValue referenceSeq (e v)) at he
  rw [← hs.tsum_eq,← e.tsum_eq (pairValue referenceSeq),he.tsum_prod]
  apply tsum_congr
  intro d
  change (∑' j : ℤ, pairValue referenceSeq (j+d,j)) = _
  have hd (j : ℤ) : pairValue referenceSeq (j+d,j) =
      (p d.natAbs:ℝ)*(signedWeight j*signedWeight (j+d)) := by
    have h : j+d-j=d := by ring
    simp only [pairValue,referenceSeq,anchoredSeq,mul_one,Complex.conj_ofReal,
      h,← Complex.ofReal_mul,Complex.ofReal_re]
    ring
  simp_rw [hd]
  rw [tsum_mul_left,referenceCorrelation]

end KAM.III.Profile.Certificate



