import KAM.I.Flux
namespace KAM.I.Flux

section
variable {K : Type*} [NormedField K]

theorem delta_bound {φ w : K → K} (hi : ∀ x, φ x - w (φ x) = x)
    (x s : K) (hl : ∀ u v, ‖w u - w v‖ ≤ ‖u - v‖ / 2) :
    ‖delta φ x s‖ ≤ 2 * ‖w (φ x + s) - w (φ x)‖ := by
  have ha := norm_sub_le (w (φ x + s + delta φ x s) - w (φ x + s))
    (w (φ x) - w (φ x + s))
  rw [sub_sub_sub_cancel_right, ← delta_eq hi, norm_sub_rev (w (φ x))] at ha
  have hb := hl (φ x + s + delta φ x s) (φ x + s)
  rw [add_sub_cancel_left] at hb
  linarith

/-- Quantitative cancellation, with separate Taylor errors U for w and V for h. -/
theorem defect_bound {b E E' p m u v r s : K} {B M e U V : ℝ}
    (he : (1-b) * E' = -b * E + p * u + m * v + (1-b) * (r + s))
    (hb : ‖b‖ ≤ B) (hB : B ≤ 1/2) (hE : ‖E‖ ≤ e)
    (hp : ‖p‖ ≤ M) (hm : ‖m‖ ≤ M)
    (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ U) (hr : ‖r‖ ≤ V) (hs : ‖s‖ ≤ V) :
    ‖E'‖ ≤ 2 * (B * e + 2 * M * U) + 2 * V := by
  have ht : (1-b)*(E' - (r+s)) = -b * E + p * u + m * v := by
    rw [mul_sub, he, add_sub_cancel_right]
  have h₀ : 1/2 ≤ ‖1-b‖ := by
    have hh := norm_sub_norm_le (1:K) b
    rw [norm_one] at hh
    linarith
  have h₁ : ‖(1-b)*(E' - (r+s))‖ ≤ B * e + M * U + M * U := by
    rw [ht]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_neg]
      exact mul_le_mul hb hE (norm_nonneg _) ((norm_nonneg _).trans hb)
    · rw [norm_mul]
      exact mul_le_mul hp hu (norm_nonneg _) ((norm_nonneg _).trans hp)
    · rw [norm_mul]
      exact mul_le_mul hm hv (norm_nonneg _) ((norm_nonneg _).trans hm)
  rw [norm_mul] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)).trans h₁
  linarith [norm_sub_norm_le E' (r+s), norm_add_le r s]

end

end KAM.I.Flux
