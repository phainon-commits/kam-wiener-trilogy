import KAM.III.RationalArcSelect

noncomputable section
namespace KAM.III
open Classical Finset Set

theorem rational_pointwise_average_error {ι κ : Type*} {D : ℕ}
    (S : Finset ι) (V : Finset κ) (F G : ι → κ → ℂ)
    {e c : ℝ} (hD : 0 < D) (he : 0 ≤ e) (hcard : S.card ≤ D)
    (hE : ∀ ν∈S, (∑ b ∈ V, ‖F ν b-G ν b‖) ≤ e)
    (hG : (∑ ν ∈ S, ∑ b ∈ V, ‖G ν b‖)/(D:ℝ) ≤ c) :
    (∑ ν ∈ S, ∑ b ∈ V, ‖F ν b‖)/(D:ℝ) ≤ c+e := by
  have hF ν (hν : ν∈S) : (∑ b ∈ V, ‖F ν b‖) ≤ (∑ b ∈ V, ‖G ν b‖) + e := by
    calc
      _ ≤ ∑ b ∈ V, (‖G ν b‖+‖F ν b-G ν b‖) := by
        refine sum_le_sum (fun b _ => ?_)
        have H := norm_add_le (G ν b) (F ν b-G ν b)
        rwa [add_comm (G ν b),sub_add_cancel] at H
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_right (hE ν hν) _
  have H := sum_le_sum hF
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at H
  refine (div_le_div_of_nonneg_right H (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  refine add_le_add hG ?_
  exact (div_le_iff₀ (Nat.cast_pos.mpr hD)).2 (by
    rw [mul_comm e]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) he)

end KAM.III