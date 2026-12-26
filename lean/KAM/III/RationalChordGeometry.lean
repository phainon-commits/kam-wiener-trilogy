import KAM.III.RationalPhase
import KAM.III.LedgerRationalLambda

noncomputable section
namespace KAM.III
open Set

theorem rational_lipschitz_of_deriv {f d : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : ∀ x, |d x| ≤ M) (x y : ℝ) : |f y-f x| ≤ M* |y-x| := by
  rcases le_total x y with h|h
  · have H := signed_secant h (fun z _ => hf z) (fun z _ => abs_le.mp (hd z))
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [H.1],H.2⟩
  · have H := signed_secant h (fun z _ => hf z) (fun z _ => abs_le.mp (hd z))
    rw [abs_sub_comm (f y) (f x),abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [H.1],H.2⟩

theorem rational_chord_relative_error {ψ ψ' : ℝ → ℝ} {u s U ν τ δ P μ w C M : ℝ}
    (hP : 1 ≤ P) (hU : 0 < U) (hν : 0 < ν) (hM : 0 ≤ M)
    (hτ : τ=ν/U) (hδ : δ=τ+ψ (u+s)-ψ u)
    (hν' : ν=P^μ) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x, |ψ' x| ≤ M) (hs : U* |s| ≤ C*P^(-0.437+μ-w)) :
    |δ/τ-1| ≤ M*C*P^(-0.437-w) := by
  have ht := div_pos hν hU
  have hp := zero_lt_one.trans_le hP
  have ht' : 0 < τ := hτ.symm ▸ ht
  rw [show δ/τ-1=(ψ (u+s)-ψ u)/τ by rw [hδ]; field_simp [ht'.ne']; ring]
  rw [abs_div,abs_of_pos ht',hτ,div_div_eq_mul_div]
  calc
    _ ≤ (M* |s|)*U/ν := by
      apply div_le_div_of_nonneg_right _ hν.le
      apply mul_le_mul_of_nonneg_right _ hU.le
      simpa only [add_sub_cancel_left] using rational_lipschitz_of_deriv hψ hψ' u (u+s)
    _ = M*(U* |s|)/ν := by ring
    _ ≤ M*(C*P^(-0.437+μ-w))/ν :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hM) hν.le
    _ = _ := by
      rw [hν',mul_div_assoc,mul_div_assoc,← Real.rpow_sub hp]
      rw [← mul_assoc,show -0.437+μ-w-μ = -0.437-w by ring]

theorem rational_chord_geometry {U ν τ δ : ℝ} (_hU : 0 < U) (_hν : 0 < ν)
    (hτ : τ=ν/U) (h : |δ/τ-1| ≤ 1/2) :
    U*δ/ν ∈ Icc (1/2:ℝ) 2 := by
  have he : U*δ/ν=δ/τ := by rw [hτ,div_div_eq_mul_div,mul_comm]
  rw [he]
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

end KAM.III
