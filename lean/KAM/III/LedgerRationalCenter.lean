import KAM.III.RationalCenter
import KAM.III.RationalSelectionBounds

noncomputable section
namespace KAM.III

theorem rational_center_exponents {P a w μ C : ℝ} (hP : 1 ≤ P) (_hC : 0 ≤ C)
    (ha : a ≤ 0.01458) (hw : 0 ≤ w) (hμ : μ ≤ 0.156) :
    C*P^(a-w)*(C*P^(-(0.27:ℝ))+C*P^(-0.379+μ-2*w)+C*P^(-0.36+μ)) ≤
      3*C^2*P^(-(0.189:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  have h (e : ℝ) (he : a-w+e ≤ -0.189) :
      C*P^(a-w)*(C*P^e) ≤ C^2*P^(-(0.189:ℝ)) := by
    rw [show C*P^(a-w)*(C*P^e)=C^2*(P^(a-w)*P^e) by ring,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (pow_order hP he) (sq_nonneg _)
  have h₁ := h (-0.27) (by linarith)
  have h₂ := h (-0.379+μ-2*w) (by linarith)
  have h₃ := h (-0.36+μ) (by linarith)
  simpa only [mul_add,show 3*C^2*P^(-(0.189:ℝ)) =
    C^2*P^(-(0.189:ℝ))+C^2*P^(-(0.189:ℝ))+C^2*P^(-(0.189:ℝ)) by ring] using
    add_le_add (add_le_add h₁ h₂) h₃

theorem rational_center_paper {P U k r B bc c C a w μ : ℝ}
    (hP : 1 ≤ P) (hU : 0 < U) (hk : k ≠ 0) (hC : 0 ≤ C)
    (ha : a ≤ 0.01458) (hw : 0 ≤ w) (hμ : μ ≤ 0.156)
    (hscale : P/U/|k| ≤ C*P^(a-w))
    (hchord : |bc-B| ≤ C*P^(-(0.27:ℝ)))
    (hB : |B-rationalTarget P U k r| ≤ C*P^(-0.379+μ-2*w))
    (hc : |bc-c| ≤ C*P^(-0.36+μ)) :
    |r-rationalCenter P U k c| ≤ 3*C^2*P^(-(0.189:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  refine (rational_center_from_chord hp hU hk hchord hB hc).trans ?_
  exact (mul_le_mul_of_nonneg_right hscale (by positivity)).trans
    (rational_center_exponents hP hC ha hw hμ)

theorem rational_target_count {P d w γ σ C : ℝ} {S : Finset ℚ} (hP : 1 ≤ P)
    (hd : 0 < d) (hC : 1 ≤ C) {B : ℚ → ℝ}
    (hB : ∀ q ∈ S, |B q| ≤ C*P^σ)
    (hSep : ∀ q ∈ S, ∀ t ∈ S, q ≠ t → d ≤ |B q-B t|)
    (hd' : P^(-(0.01458:ℝ)+w-2*γ)/C ≤ d) :
    (S.card:ℝ) ≤ (2*C^2+2)*P^(max 0 (σ+0.01458-w+2*γ)) := by
  have hp := zero_lt_one.trans_le hP
  have hC' := zero_lt_one.trans_le hC
  have H := separated_interval_card (c := 0) (by positivity : 0 ≤ C*P^σ) hd
    (by simpa only [sub_zero] using hB) hSep
  have h₀ : 2*C*P^σ/d ≤ 2*C^2*P^(σ+0.01458-w+2*γ) := by
    calc
      _ ≤ 2*C*P^σ/(P^(-(0.01458:ℝ)+w-2*γ)/C) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd'
      _ = _ := by
        rw [div_div_eq_mul_div,div_eq_mul_inv,← Real.rpow_neg hp.le]
        rw [show 2*C*P^σ*C*P^(-(-(0.01458:ℝ)+w-2*γ)) =
          2*C^2*(P^σ*P^(-(-(0.01458:ℝ)+w-2*γ))) by ring,← Real.rpow_add hp]
        congr 2
        ring
  have h₁ := pow_order hP (le_max_right 0 (σ+0.01458-w+2*γ))
  have h₂ : 1 ≤ P^(max 0 (σ+0.01458-w+2*γ)) := Real.one_le_rpow hP (le_max_left _ _)
  refine H.trans ?_
  rw [show 2*(C*P^σ)=2*C*P^σ by ring]
  nlinarith [h₀,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*C^2 by positivity)]

end KAM.III
