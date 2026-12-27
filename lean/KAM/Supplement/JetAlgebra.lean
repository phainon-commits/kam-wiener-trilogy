import KAM.III.RotationJacobi
import KAM.II.ColumnFlat

/-! Sequence identities and a strip estimate for the normalized displacement
in terms of the differentiated rotation difference. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III

theorem jet_edge_apply (ω : ℝ) (u : Seq) (i : ℤ) :
    edgeDifference ω u i = symbol ω i * u i := by
  simp [edgeDifference, translate, symbol, sub_mul]

theorem jet_edge_derivative (ω : ℝ) (u : Seq) :
    D (edgeDifference ω u) = edgeDifference ω (D u) := by
  funext i
  simp only [D, Coeff.diagonal_apply, jet_edge_apply]
  ring

theorem jet_edge_slope (ω : ℝ) (u : Seq) :
    edgeDifference ω (Newton.slope u) = D (edgeDifference ω u) := by
  rw [jet_edge_derivative]
  funext i
  simp only [Newton.slope, jet_edge_apply, Pi.add_apply, mul_add]
  by_cases hi : i = 0
  · simp [hi, symbol, wave, mode]
  · simp [unit, spike, hi]

theorem jet_translate_conv (ω : ℝ) (a b : Seq) :
    translate ω (conv a b) = conv (translate ω a) (translate ω b) := by
  funext i
  simp only [translate, conv, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [show wave i (ω : ℂ) = wave j ω * wave (i-j) ω by
    rw [← wave_add]
    simp]
  ring

theorem jet_edge_conv {ρ : ℝ} {a b : Seq} (hρ : 0 ≤ ρ)
    (ha : Mem ρ a) (hb : Mem ρ b) (ω : ℝ) :
    edgeDifference ω (conv a b) =
      conv (edgeDifference ω a) (translate ω b) + conv a (edgeDifference ω b) := by
  unfold edgeDifference
  rw [jet_translate_conv,
    (ha.translate_bound ω).1.sub_conv ha (hb.translate_bound ω).1 hρ,
    conv_comm a (translate ω b - b),
    (hb.translate_bound ω).1.sub_conv hb ha hρ, conv_comm (translate ω b) a,
    conv_comm b a, sub_add_sub_cancel]

theorem jet_u_from_edge_derivative {ω γ ρ σ : ℝ} {u : Seq}
    (hγ : 0 < γ) (hd : dioph ω 2 γ) (hσ : 0 < σ) (hu₀ : u 0 = 0)
    (hu : Mem ρ (D (edgeDifference ω u))) :
    Mem (ρ-σ) u ∧ size (ρ-σ) u ≤
      (rate 1 σ / (2*Real.pi*γ)) * size ρ (D (edgeDifference ω u)) := by
  let m : Seq := fun j => (mode j * symbol ω j)⁻¹
  have hch (i : ℤ) (hi : i ≠ 0) :
      0 < ‖symbol ω i‖ := by
    have h := hd i hi
    by_contra hn
    have he : ‖symbol ω i‖ = 0 :=
      le_antisymm (le_of_not_gt hn) (norm_nonneg _)
    rw [he, zero_mul] at h
    exact hγ.not_ge h
  have hk (i : ℤ) (hi : i ≠ 0) : 0 < |(i : ℝ)| := by
    exact abs_pos.mpr (by exact_mod_cast hi)
  have he : Coeff.diagonal m (D (edgeDifference ω u)) = u := by
    funext i
    by_cases hi : i = 0
    · simp [hi, hu₀, Coeff.diagonal_apply, D, jet_edge_apply]
    · have hm : mode i ≠ 0 := by
        apply norm_pos_iff.mp
        rw [norm_mode]
        exact mul_pos (by positivity) (hk i hi)
      have hne : mode i * symbol ω i ≠ 0 :=
        mul_ne_zero hm (norm_pos_iff.mp (hch i hi))
      simp only [Coeff.diagonal_apply, D, jet_edge_apply, m]
      rw [← mul_assoc (mode i), inv_mul_cancel_left₀ hne]
  have hmul (i : ℤ) : ‖m i‖ ≤ (rate 1 σ / (2*Real.pi*γ)) * weight σ i := by
    by_cases hi : i = 0
    · simp only [hi, m, mode, Int.cast_zero, mul_zero, Complex.ofReal_zero,
        zero_mul, inv_zero, norm_zero]
      exact mul_nonneg (div_nonneg (by unfold rate; positivity) (by positivity))
        (weight_pos _ _).le
    have hi' := hk i hi
    have hc := hch i hi
    have hlow := hd i hi
    rw [Real.rpow_two] at hlow
    have hπ : 0 < 2 * Real.pi := by positivity
    have hden : 0 < 2 * Real.pi * γ := mul_pos hπ hγ
    calc
      ‖m i‖ = |(i:ℝ)| / (2 * Real.pi * (‖symbol ω i‖ * |(i:ℝ)|^2)) := by
        dsimp [m]
        rw [norm_inv, norm_mul, norm_mode]
        field_simp [hπ.ne', hc.ne', hi'.ne']
      _ ≤ |(i:ℝ)| / (2*Real.pi*γ) :=
        div_le_div_of_nonneg_left hi'.le hden (mul_le_mul_of_nonneg_left hlow hπ.le)
      _ ≤ (rate 1 σ * weight σ i) / (2*Real.pi*γ) := by
        apply div_le_div_of_nonneg_right _ hden.le
        simpa only [Real.rpow_one] using
          (power_loss (a := 1) (by norm_num) hσ i)
      _ = _ := by ring
  simpa only [he] using hu.multiplier (m := m) hmul

end KAM.Supplement
