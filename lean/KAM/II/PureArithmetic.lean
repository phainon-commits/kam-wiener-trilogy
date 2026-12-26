import KAM.II.PureRestart

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton

theorem chord_rescale (ω : ℝ) (q : ℕ) (j : ℤ) :
    chord ((q:ℝ)*ω) j = chord ω ((q:ℤ)*j) := by
  unfold chord symbol
  have h : wave j (((q:ℝ)*ω : ℝ):ℂ) = wave ((q:ℤ)*j) (ω:ℂ) := by
    unfold wave mode
    congr 1
    push_cast
    ring
  rw [h]

theorem dioph_rescale {ω τ γ : ℝ} (hd : dioph ω τ γ) (q : ℕ) (hq : 0 < q) :
    dioph ((q:ℝ)*ω) τ (γ/(q:ℝ)^τ) := by
  intro j hj
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hqi : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : γ ≤ chord ω ((q:ℤ)*j) * |(((q:ℤ)*j : ℤ):ℝ)|^τ := hd _ (mul_ne_zero hqi hj)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hq₀ _)).2
  rw [← chord_rescale,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hq₀,
    Real.mul_rpow hq₀.le (abs_nonneg _)] at h
  simpa only [chord, mul_left_comm, mul_comm, mul_assoc] using h

def strength (ω r : ℝ) (q : ℕ) : ℝ := (q:ℝ)^(-r) / (chord ω q)^2

theorem strength_nonneg (ω r : ℝ) (q : ℕ) : 0 ≤ strength ω r q := by
  unfold strength
  positivity

theorem strength_bound {ω τ γ r : ℝ} (hγ : 0 < γ) (hd : dioph ω τ γ)
    (hr : 2*τ+1 ≤ r) {q : ℕ} (hq : 0 < q) :
    (q:ℝ) * strength ω r q ≤ γ⁻¹^2 := by
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hq₁ : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hqi : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hD : γ ≤ chord ω q * (q:ℝ)^τ := by
    simpa only [chord, Int.cast_natCast, abs_of_pos hq₀] using hd _ hqi
  have hch : 0 < chord ω q := pos_of_mul_pos_left (hγ.trans_le hD) (Real.rpow_nonneg hq₀.le _)
  have hc : γ / (q:ℝ)^τ ≤ chord ω q := (div_le_iff₀ (Real.rpow_pos_of_pos hq₀ _)).2 hD
  have hbound : (chord ω q)⁻¹ ≤ (q:ℝ)^τ / γ := by
    calc
      _ ≤ (γ / (q:ℝ)^τ)⁻¹ := (inv_le_inv₀ hch (by positivity)).2 hc
      _ = _ := inv_div _ _
  have hpow : (q:ℝ) * (q:ℝ)^(-r) * ((q:ℝ)^τ)^2 ≤ 1 := by
    rw [show ((q:ℝ)^τ)^2 = (q:ℝ)^(τ+τ) by rw [Real.rpow_add hq₀, pow_two],
      show (q:ℝ)*(q:ℝ)^(-r) = (q:ℝ)^(1-r) by
        rw [sub_eq_add_neg,Real.rpow_add hq₀,Real.rpow_one], ← Real.rpow_add hq₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq₁ (by linarith)
  unfold strength
  calc
    _ = (q:ℝ)*(q:ℝ)^(-r)*((chord ω q)⁻¹)^2 := by ring
    _ ≤ (q:ℝ)*(q:ℝ)^(-r)*((q:ℝ)^τ/γ)^2 := by gcongr
    _ = ((q:ℝ)*(q:ℝ)^(-r)*((q:ℝ)^τ)^2)*γ⁻¹^2 := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (sq_nonneg γ⁻¹)

theorem cost_rescale (τ C : ℝ) (q : ℕ) :
    cost τ (C*(q:ℝ)^τ) (1/28) = (cost τ C (1/28))*((q:ℝ)^τ)^2 := by
  unfold cost scale
  ring

theorem pow_loss (τ r : ℝ) (hr : 2*τ+1 ≤ r) {q : ℕ} (hq : 0 < q) :
    ((q:ℝ)^τ)^2 * (q:ℝ)^(1-r) ≤ 1 := by
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hq₁ : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  rw [show ((q:ℝ)^τ)^2 = (q:ℝ)^(τ+τ) by rw [Real.rpow_add hq₀, pow_two], ← Real.rpow_add hq₀]
  exact Real.rpow_le_one_of_one_le_of_nonpos hq₁ (by linarith)

theorem q_amplitude (ω r m : ℝ) (q : ℕ) (hq : 0 < q) (hw : Irrational ω) :
    (m*(q:ℝ)*strength ω r q) * chord ((q:ℝ)*ω) 1^2 = m*(q:ℝ)^(1-r) := by
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hc := chord_pos hw (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)
  rw [chord_rescale, mul_one, strength, sub_eq_add_neg, Real.rpow_add hq₀, Real.rpow_one]
  field_simp [hc.ne']

end KAM.II.Pure

