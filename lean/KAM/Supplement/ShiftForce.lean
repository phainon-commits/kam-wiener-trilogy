import KAM.Supplement.ShiftArithmetic
import KAM.III.ProfilePhaseForcePack

/-! The physical force obtained by moving each harmonic of a prescribed phase. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.III KAM.III.Profile
open Wiener (X proj)
open scoped ComplexConjugate

def shiftSource (ω : ℝ) (P : ℕ) (L : ℝ) (p : Phase) (j : ℤ) : ℂ :=
  Jet.divisor ω (j * (P : ℤ)) * p.seq j / (↑(2 * Real.pi * L) : ℂ)

/-- The sign corrects the half-integer offset of the affine part of the lift. -/
def shiftSourceSign (s : ℕ) (j : ℤ) : ℂ := wave j (((s : ℝ) / 2 : ℝ) : ℂ)

def shiftedPhaseForce (ω : ℝ) (P D s : ℕ) (L : ℝ) (p : Phase) (k : ℤ) : ℂ :=
  if (D : ℤ) ∣ k then
    shiftSourceSign s (k / (D : ℤ)) * shiftSource ω P L p (k / (D : ℤ))
  else 0

theorem shiftSource_zero (ω : ℝ) (P : ℕ) (L : ℝ) (p : Phase) :
    shiftSource ω P L p 0 = 0 := by simp [shiftSource, p.mean_zero]

theorem shiftSource_neg (ω : ℝ) (P : ℕ) (L : ℝ) (p : Phase) (j : ℤ) :
    shiftSource ω P L p (-j) = conj (shiftSource ω P L p j) := by
  unfold shiftSource
  rw [neg_mul, Jet.divisor_real, Jet.divisor_real, chord_neg, p.real]
  have ht : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  simp [ht]

theorem shiftedPhaseForce_row {D : ℕ} (hD : 0 < D) (ω : ℝ)
    (P s : ℕ) (L : ℝ) (p : Phase) (j : ℤ) :
    shiftedPhaseForce ω P D s L p (j * (D : ℤ)) =
      shiftSourceSign s j * shiftSource ω P L p j := by
  rw [shiftedPhaseForce, if_pos (dvd_mul_left _ _),
    Int.mul_ediv_cancel _ (by exact_mod_cast hD.ne')]

theorem shiftedPhaseForce_zero (ω : ℝ) (P D s : ℕ) (L : ℝ) (p : Phase) :
    shiftedPhaseForce ω P D s L p 0 = 0 := by
  simp [shiftedPhaseForce, shiftSource_zero]

theorem shiftedPhaseForce_real (ω : ℝ) (P D s : ℕ) (L : ℝ) (p : Phase) :
    RealSeq (shiftedPhaseForce ω P D s L p) := by
  intro k
  by_cases hk : (D : ℤ) ∣ k
  · rw [shiftedPhaseForce, shiftedPhaseForce, if_pos hk, if_pos (dvd_neg.mpr hk),
      Int.neg_ediv_of_dvd hk, shiftSource_neg, shiftSourceSign, shiftSourceSign,
      map_mul, wave_conjugate]
  · simp [shiftedPhaseForce, hk]

theorem shiftedPhaseForce_support {D d : ℕ} (hD : 0 < D) (ω : ℝ)
    (P s : ℕ) (L : ℝ) (p : Phase)
    (hdeg : ∀ j : ℤ, d < j.natAbs → p.seq j = 0) (k : ℤ) (hk : D * d < k.natAbs) :
    shiftedPhaseForce ω P D s L p k = 0 := by
  by_cases h : (D : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := h
    have hj : d < j.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hk
      exact lt_of_not_ge fun hle => (not_lt_of_ge (Nat.mul_le_mul_left D hle)) hk
    rw [mul_comm (D : ℤ) j, shiftedPhaseForce_row hD]
    simp [shiftSource, hdeg j hj]
  · simp [shiftedPhaseForce, h]

theorem shiftedPhaseForce_avoids_lattice {P s d : ℕ} (hs : s ≤ P)
    (hD : 0 < P - s) (hs₀ : 0 < s) (hds : d * s < P) (ω L : ℝ) (p : Phase)
    (hdeg : ∀ j : ℤ, d < j.natAbs → p.seq j = 0)
    {k : ℤ} (hk : (P : ℤ) ∣ k) : shiftedPhaseForce ω P (P - s) s L p k = 0 := by
  by_cases h : ((P - s : ℕ) : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := h
    rw [mul_comm ((P - s : ℕ) : ℤ) j, shiftedPhaseForce_row hD]
    by_cases hj : j = 0
    · simp [hj, shiftSource_zero]
    by_cases hlarge : d < j.natAbs
    · simp [shiftSource, hdeg j hlarge]
    have hja : 0 < j.natAbs := Int.natAbs_pos.mpr hj
    have hk' : P ∣ (P - s) * j.natAbs := by
      have hh := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hk)
      simpa [Int.natAbs_mul] using hh
    exact False.elim (shifted_frequency_off_lattice hs (Nat.mul_pos hja hs₀)
      ((Nat.mul_le_mul_right s (le_of_not_gt hlarge)).trans_lt hds)
      (by simpa [mul_comm] using hk'))
  · simp [shiftedPhaseForce, h]

theorem shiftedPhaseForce_weight {P D : ℕ} {ω Q L : ℝ}
    (hP : 0 < P) (hD : 0 < D) (hDP : D ≤ P)
    (hQ : 0 < Q) (hL : Q / 2 ≤ L) (herr : err ω (P : ℤ) ≤ Q⁻¹)
    (s : ℕ) (p : Phase) (j : ℤ) :
    Wiener.weight r (j * (D : ℤ)) *
        ‖shiftedPhaseForce ω P D s L p (j * (D : ℤ))‖ ≤
      (2 * Real.pi * (P : ℝ)^r / (Q / 2)^3) *
        (Wiener.weight KAM.III.Profile.s j * ‖p.seq j‖) := by
  have hW : Wiener.weight r (j * (D : ℤ)) ≤ Wiener.weight r (j * (P : ℤ)) := by
    have hD' : (D : ℝ) ≤ P := by exact_mod_cast hDP
    unfold Wiener.weight
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num [r])
    apply max_le_max le_rfl
    simp only [Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (show 0 ≤ (D : ℝ) from Nat.cast_nonneg D),
      abs_of_nonneg (show 0 ≤ (P : ℝ) from Nat.cast_nonneg P)]
    exact mul_le_mul_of_nonneg_left hD' (abs_nonneg _)
  have hErr : err ω (P : ℤ) ≤ (Q / 2)⁻¹ := by
    have hhalf : (Q / 2)⁻¹ = 2 * Q⁻¹ := by field_simp
    rw [hhalf]
    linarith only [herr, inv_nonneg.mpr hQ.le]
  rw [shiftedPhaseForce_row hD, norm_mul, shiftSourceSign, wave_real, one_mul]
  exact (mul_le_mul_of_nonneg_right hW (norm_nonneg _)).trans
    (phase_force_weight hP (by positivity : 0 < Q / 2) hL hErr p j)

theorem shiftedPhaseForce_pack {ω Q L : ℝ} {P s d : ℕ}
    (hP : 0 < P) (hs : s < P) (hs₀ : 0 < s) (hds : d * s < P)
    (hQ : 0 < Q) (hL : Q / 2 ≤ L) (herr : err ω (P : ℤ) ≤ Q⁻¹)
    (p : Phase) (hdeg : ∀ j : ℤ, d < j.natAbs → p.seq j = 0) :
    ∃ F : X, Jet.unpack r F = shiftedPhaseForce ω P (P - s) s L p ∧
      proj ((P - s) * d) F = F ∧
      (∀ k : ℤ, (P : ℤ) ∣ k → Jet.unpack r F k = 0) ∧
      ‖F‖ ≤ (2 * Real.pi * (P : ℝ)^r / (Q / 2)^3) * p.cost := by
  let D := P - s
  let a := shiftedPhaseForce ω P D s L p
  let B := 2 * Real.pi * (P : ℝ)^r / (Q / 2)^3
  let m (k : ℤ) := Wiener.weight r k * ‖a k‖
  have hD : 0 < D := Nat.sub_pos_of_lt hs
  have hB : 0 ≤ B := by unfold B; positivity
  have hm₀ (k : ℤ) : 0 ≤ m k := mul_nonneg (Wiener.weight_pos r k).le (norm_nonneg _)
  have hmZ (k : ℤ) (hk : ¬(D : ℤ) ∣ k) : m k = 0 := by
    simp [m, a, shiftedPhaseForce, hk]
  have hM (k : ℤ) : m ((D : ℤ) * k) ≤
      B * (Wiener.weight KAM.III.Profile.s k * ‖p.seq k‖) := by
    rw [mul_comm (D : ℤ) k]
    exact shiftedPhaseForce_weight hP hD (Nat.sub_le _ _) hQ hL herr s p k
  have hm := sum_dilated_majorant hD hm₀ hmZ (p.weighted.mul_left B)
    (fun k => mul_nonneg hB
      (mul_nonneg (Wiener.weight_pos KAM.III.Profile.s k).le (norm_nonneg _))) hM
  have hMem : Wiener.Mem (Wiener.weight r) a := hm.1
  obtain ⟨F, hF⟩ := Shell.to_real hMem
    (shiftedPhaseForce_real ω P D s L p) (shiftedPhaseForce_zero ω P D s L p)
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · apply Jet.unpack_inj r
    funext k
    rw [show Jet.unpack r (proj (D * d) F) k =
        (if k.natAbs ≤ D * d then Jet.unpack r F k else 0) from Wiener.coeff_proj _ _ _ _, hF]
    split
    · rfl
    next hk =>
      exact (shiftedPhaseForce_support hD ω P s L p hdeg k (lt_of_not_ge hk)).symm
  · intro k hk
    rw [hF]
    exact shiftedPhaseForce_avoids_lattice hs.le hD hs₀ hds ω L p hdeg hk
  · rw [Jet.unpack_norm r, hF, Wiener.size]
    exact hm.2.trans_eq (tsum_mul_left)

end KAM.Supplement
