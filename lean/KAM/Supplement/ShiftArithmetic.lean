import KAM.III.ProfileShiftCoefficients

/-! The integer shift of an observed harmonic below its nominal lattice point. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II.Packet

/-- Move all observed harmonics down by multiples of the same positive integer. -/
def shiftWidth (d P m : ℕ) : ℕ :=
  max 1 ⌈(((d : ℝ) * P - m) / d)⌉₊

theorem shiftWidth_pos (d P m : ℕ) : 0 < shiftWidth d P m :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem shiftWidth_degree {d P m : ℕ} (hd : 0 < d)
    (hs : shiftWidth d P m ≤ P) :
    d * (P - shiftWidth d P m) ≤ m := by
  have hdc : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hceil : (((d : ℝ) * P - m) / d) ≤ (shiftWidth d P m : ℝ) :=
    Nat.ceil_le.mp (le_max_right _ _)
  have hmul := (div_le_iff₀ hdc).mp hceil
  have hbound : (d : ℝ) * ((P - shiftWidth d P m : ℕ) : ℝ) ≤ (m : ℝ) := by
    rw [Nat.cast_sub hs, mul_sub]
    nlinarith only [hmul]
  exact_mod_cast hbound

theorem shiftWidth_bound {d P m : ℕ} (hd : 0 < d) {u : ℝ}
    (hu : 0 ≤ u) (hm : (d : ℝ) * P - m ≤ (d : ℝ) * u) :
    (shiftWidth d P m : ℝ) ≤ 1 + u := by
  have hdc : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hceil : ⌈(((d : ℝ) * P - m) / d)⌉₊ ≤ ⌈u⌉₊ :=
    Nat.ceil_le.mpr (((div_le_iff₀ hdc).mpr (by simpa only [mul_comm] using hm)).trans
      (Nat.le_ceil u))
  have hu' : (⌈u⌉₊ : ℝ) < u + 1 := Nat.ceil_lt_add_one hu
  rw [shiftWidth, Nat.cast_max, Nat.cast_one]
  apply max_le
  · linarith only [hu]
  · have h := (Nat.cast_le (α := ℝ)).mpr hceil
    linarith only [h, hu']

theorem shifted_frequency_off_lattice {P s j : ℕ} (hs : s ≤ P)
    (hj : 0 < j * s) (hjp : j * s < P) :
    ¬ P ∣ j * (P - s) := by
  intro h
  have hP : P ∣ j * P := ⟨j, by rw [mul_comm]⟩
  have he : j * P - j * (P - s) = j * s := by
    rw [Nat.mul_sub_left_distrib]
    have hle := Nat.mul_le_mul_left j hs
    omega
  have hjd : P ∣ j * s := by
    rw [← he]
    exact Nat.dvd_sub hP h
  exact (not_le_of_gt hjp) (Nat.le_of_dvd hj hjd)

/-- Target carrier before the preliminary physical displacement. -/
def shiftTarget (P Q : ℕ) (b : ℤ) : ℤ := (Q : ℤ) + b * (P : ℤ)

def shiftTurns (P : ℕ) (J : ℤ) (s : ℕ) : ℤ :=
  round ((J : ℝ) * (s : ℝ) / (P : ℝ))

def shiftCarrier (P : ℕ) (J : ℤ) (s : ℕ) : ℤ := J - shiftTurns P J s

def shiftAmplitude (P : ℕ) (J : ℤ) (s : ℕ) : ℝ :=
  (shiftTurns P J s : ℝ) / (shiftCarrier P J s : ℝ)

theorem shiftCarrier_add_turns (P : ℕ) (J : ℤ) (s : ℕ) :
    shiftCarrier P J s + shiftTurns P J s = J := sub_add_cancel _ _

theorem shift_round_error {P : ℕ} (hP : 0 < P) (J : ℤ) (s : ℕ) :
    |(P : ℝ) * (shiftTurns P J s : ℝ) - (J : ℝ) * (s : ℝ)| ≤ (P : ℝ) / 2 := by
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hr : |(shiftTurns P J s : ℝ) - (J : ℝ) * (s : ℝ) / P| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  have he : (P : ℝ) * (shiftTurns P J s : ℝ) - (J : ℝ) * (s : ℝ) =
      (P : ℝ) * ((shiftTurns P J s : ℝ) - (J : ℝ) * (s : ℝ) / P) := by
    field_simp [hp.ne']
  rw [he, abs_mul, abs_of_nonneg hp.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hr) hp.le

theorem shift_turns_bound {P : ℕ} (hP : 0 < P) (J : ℤ) (s : ℕ) :
    |(shiftTurns P J s : ℝ)| ≤ |(J : ℝ)| * (s : ℝ) / P + 1 / 2 := by
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hr : |(shiftTurns P J s : ℝ) - (J : ℝ) * (s : ℝ) / P| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  have h := abs_sub_abs_le_abs_sub (shiftTurns P J s : ℝ) ((J : ℝ) * (s : ℝ) / P)
  rw [abs_div, abs_mul, abs_of_nonneg hp.le, abs_of_nonneg (show 0 ≤ (s : ℝ) from Nat.cast_nonneg s)] at h
  linarith only [h, hr]

theorem shift_amplitude_cancel {P s : ℕ} {J : ℤ}
    (hL : (shiftCarrier P J s : ℝ) ≠ 0) :
    (shiftCarrier P J s : ℝ) * shiftAmplitude P J s = (shiftTurns P J s : ℝ) := by
  unfold shiftAmplitude
  field_simp [hL]

theorem shift_amplitude_match {P s : ℕ} (hs : s ≤ P) {J : ℤ}
    (hL : (shiftCarrier P J s : ℝ) ≠ 0) :
    ((P - s : ℕ) : ℝ) * shiftAmplitude P J s - (s : ℝ) =
      ((P : ℝ) * (shiftTurns P J s : ℝ) - (J : ℝ) * (s : ℝ)) /
        (shiftCarrier P J s : ℝ) := by
  rw [Nat.cast_sub hs, shiftAmplitude]
  have he : (shiftCarrier P J s : ℝ) = (J : ℝ) - (shiftTurns P J s : ℝ) := by
    simp [shiftCarrier]
  field_simp [hL]
  rw [he]
  ring

theorem shift_match_error {P s : ℕ} (hP : 0 < P) (hs : s ≤ P) {J : ℤ}
    (hL : (shiftCarrier P J s : ℝ) ≠ 0) :
    |((P - s : ℕ) : ℝ) * shiftAmplitude P J s - (s : ℝ)| ≤
      (P : ℝ) / (2 * |(shiftCarrier P J s : ℝ)|) := by
  rw [shift_amplitude_match hs hL, abs_div,
    show (P : ℝ) / (2 * |(shiftCarrier P J s : ℝ)|) =
      ((P : ℝ) / 2) / |(shiftCarrier P J s : ℝ)| by ring]
  exact div_le_div_of_nonneg_right (shift_round_error hP J s) (abs_nonneg _)

theorem shift_wave_affine {P s : ℕ} {J : ℤ}
    (hL : (shiftCarrier P J s : ℝ) ≠ 0) (x : ℝ) :
    wave (shiftCarrier P J s) (x + shiftAmplitude P J s * (x - 1/2)) =
      waveR (-(shiftTurns P J s : ℝ) / 2) * wave J x := by
  have hsum : (shiftCarrier P J s : ℝ) + (shiftTurns P J s : ℝ) = (J : ℝ) := by
    exact_mod_cast shiftCarrier_add_turns P J s
  have he : (shiftCarrier P J s : ℝ) * (x + shiftAmplitude P J s * (x - 1/2)) =
      (J : ℝ) * x + (-(shiftTurns P J s : ℝ) / 2) := by
    rw [mul_add, ← mul_assoc, shift_amplitude_cancel hL]
    linarith only [congrArg (fun y : ℝ => y * x) hsum]
  calc
    _ = waveR ((shiftCarrier P J s : ℝ) * (x + shiftAmplitude P J s * (x - 1/2))) :=
      by
        rw [waveR_cast_mul]
        congr 1
        push_cast
        norm_num
    _ = _ := by rw [he, waveR_add, waveR_cast_mul, mul_comm]

end KAM.Supplement
