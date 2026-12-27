import KAM.Supplement.BandLatticeMix
import KAM.III.ProfileForceFourier

/-! Sum exponentially small rows on the lattice, retaining a positive
width for the next inverse. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

def bandLateLattice (P d : ℕ) (f : Strip.Seq) : Strip.Seq :=
  fun i => if (P:ℤ) ∣ i ∧ d*P < i.natAbs then f i else 0

theorem band_late_lattice_size {P d : ℕ} (hP : 0 < P) {f : Strip.Seq} {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hrow : ∀ j : ℤ, d < j.natAbs → ‖f (j*(P:ℤ))‖ ≤ B*Real.exp (-4*Real.pi*c*|(j:ℝ)|)) :
    Mem (c/P) (bandLateLattice P d f) ∧ size (c/P) (bandLateLattice P d f) ≤
      (4/((2*Real.pi*c)^2))*Profile.forceSeriesMass*B := by
  let X := bandLateLattice P d f
  let s : ℝ := 2*Real.pi*c
  let D : ℝ := B*(4/s^2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he (k : ℤ) (hk : ¬(P:ℤ) ∣ k) : mass (c/P) X k = 0 := by
    have hk' : ¬((P:ℤ) ∣ k ∧ d*P < k.natAbs) := fun h => hk h.1
    simp only [mass,X,bandLateLattice,if_neg hk',norm_zero,mul_zero]
  have hh (j : ℤ) : mass (c/P) X ((P:ℤ)*j) ≤ D*(1/|(j:ℝ)|^2) := by
    by_cases hj : d < j.natAbs
    · have hj0 : j ≠ 0 := by rintro rfl; simp at hj
      have hjP : d*P < (((P:ℤ)*j):ℤ).natAbs := by
        simpa only [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm P] using Nat.mul_lt_mul_of_pos_right hj hP
      rw [mass,show X ((P:ℤ)*j) = f ((P:ℤ)*j) from if_pos ⟨dvd_mul_right _ _,hjP⟩,
        mul_comm (P:ℤ) j]
      have hTerm := mul_le_mul_of_nonneg_left (hrow j hj) (weight_pos (c/P) (j*(P:ℤ))).le
      refine hTerm.trans ?_
      have hW : weight (c/P) (j*(P:ℤ)) = Real.exp (s*|(j:ℝ)|) := by
        rw [weight,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P)]
        congr 1
        dsimp [s]
        field_simp
      rw [hW,mul_left_comm,← Real.exp_add,show s*|(j:ℝ)| + -4*Real.pi*c*|(j:ℝ)| = -(s*|(j:ℝ)|) by
        dsimp [s]; ring]
      have hAbs : 0 < |(j:ℝ)| := by exact_mod_cast abs_pos.mpr hj0
      have hpow := power_exp (a := (2:ℝ)) (by norm_num) (mul_nonneg hs.le hAbs.le)
      rw [Real.rpow_two,Real.rpow_two] at hpow
      rw [Real.exp_neg]
      have hI : (Real.exp (s*|(j:ℝ)|))⁻¹ ≤ 4/(s*|(j:ℝ)|)^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos (mul_pos hs hAbs))).mpr
        exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (by norm_num at hpow ⊢; simpa only [mul_comm] using hpow)
      refine (mul_le_mul_of_nonneg_left hI hB).trans_eq ?_
      dsimp [D]
      rw [mul_pow]
      field_simp [hs.ne',hAbs.ne']
    · have hjP : ¬d*P < (((P:ℤ)*j):ℤ).natAbs := by
        simpa only [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm P] using
          not_lt_of_ge (Nat.mul_le_mul_right P (le_of_not_gt hj))
      rw [mass,show X ((P:ℤ)*j) = 0 from if_neg (fun hh => hjP hh.2),norm_zero,mul_zero]
      exact mul_nonneg hD (by positivity)
  have h := Profile.sum_dilated_majorant hP (mass_nonneg _ X) he
    (Profile.forceSeriesMass_summable.mul_left D) (fun _ => mul_nonneg hD (by positivity)) hh
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [tsum_mul_left]
  change D*Profile.forceSeriesMass = _
  dsimp [D,s]
  ring

end KAM.Supplement
