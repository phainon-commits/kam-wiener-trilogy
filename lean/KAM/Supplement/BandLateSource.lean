import KAM.Supplement.BandSource

/-! The first inverse's discarded-lattice forcing, recovered from the
actual finite observed modes with an explicit margin. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III

theorem band_late_source {ω ρ : ℝ} {f u R : Strip.Seq}
    (hu : Solution ω ρ f u) (hreal : RealSeq u) (hdd : Mem ρ (D (D u)))
    {P d S : ℕ} (hP : 0 < P) (hR : Jet.Supported (Wiener.indices S) R)
    {c t K B : ℝ} (hc : 0 < c) (hStrip : 2*c/(P:ℝ) < ρ) (ht : 0 < t) (hK : 0 ≤ K)
    (hB₀ : 0 ≤ B) (hB : size ρ (D (D u)) ≤ B) (hs : size ρ (D u) ≤ K*t)
    (hmargin : (S:ℝ) ≤ (1-(K+1)*t)*((d+1:ℕ):ℝ)*P) :
    let X := conv (Newton.slope u) (compose R u)
    let A := size 0 R*(B*Real.exp (8*Real.pi*c*S/P)/(2*Real.pi*t^2*P))
    Mem (c/P) (bandLateLattice P d X) ∧ size (c/P) (bandLateLattice P d X) ≤
      (4/((2*Real.pi*c)^2))*Profile.forceSeriesMass*A := by
  let X := conv (Newton.slope u) (compose R u)
  let A := size 0 R*(B*Real.exp (8*Real.pi*c*S/P)/(2*Real.pi*t^2*P))
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (size_nonneg _ _) (by positivity)
  have hρ : 0 ≤ ρ := (show 0 ≤ 2*c/(P:ℝ) by positivity).trans hStrip.le
  have hM : 0 ≤ 1-(K+1)*t := by
    have hPD : 0 < (((d+1:ℕ):ℝ)*(P:ℝ)) := by positivity
    exact nonneg_of_mul_nonneg_left (show 0 ≤ (1-(K+1)*t)*(((d+1:ℕ):ℝ)*(P:ℝ)) by
      rw [← mul_assoc]; exact (Nat.cast_nonneg S).trans hmargin) hPD
  apply band_late_lattice_size hP hc hA
  intro j hj
  let i := j*(P:ℤ)
  let y : ℝ := if 0 ≤ j then -(2*c/(P:ℝ)) else 2*c/(P:ℝ)
  have habs : |y|=2*c/(P:ℝ) := by
    dsimp [y]
    split
    · rw [abs_neg,abs_of_nonneg (by positivity)]
    · rw [abs_of_nonneg (by positivity)]
  have hi : i ≠ 0 := mul_ne_zero (by rintro rfl; simp at hj) (by exact_mod_cast hP.ne')
  have hiA : |(i:ℝ)| = |(j:ℝ)| * P := by
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg hp.le]
  have hj₁ : (1:ℝ) ≤ |(j:ℝ)| := by
    exact_mod_cast Int.one_le_abs (show j ≠ 0 by rintro rfl; simp at hj)
  have hiP : (P:ℝ) ≤ |(i:ℝ)| := by
    rw [hiA]
    exact le_mul_of_one_le_left hp.le hj₁
  have hjd : ((d+1:ℕ):ℝ) ≤ |(j:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt hj)
  have he : 2*Real.pi*(i:ℝ)*y = -4*Real.pi*c*|(j:ℝ)| := by
    dsimp [i,y]
    push_cast
    split_ifs with hj'
    · rw [abs_of_nonneg (by exact_mod_cast hj' : (0:ℝ) ≤ j)]
      field_simp [hp.ne']
      ring
    · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge hj') : (j:ℝ) ≤ 0)]
      field_simp [hp.ne']
      ring
  have hCol (q : ℤ) (hq : q ∈ Wiener.indices S) (_hqR : R q ≠ 0) :
      ‖conv (Newton.slope u) (carrier q u) i‖ ≤
        B*Real.exp (8*Real.pi*c*S/P)/(2*Real.pi*t^2*P)*Real.exp (-4*Real.pi*c*|(j:ℝ)|) := by
    have hqS : |(q:ℝ)| ≤ S := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact Nat.cast_le.mpr ((Wiener.mem_indices _ _).mp hq)
    have hqI : |(q:ℝ)| ≤ (1-(K+1)*t)*|(i:ℝ)| := hqS.trans (hmargin.trans (by
      rw [hiA,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjd hp.le) hM))
    have hC : Real.exp (4*Real.pi * |(q:ℝ)| * |y|) ≤ Real.exp (8*Real.pi*c*S/P) := by
      rw [habs]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqS (by positivity : 0 ≤ 4*Real.pi))
        (show 0 ≤ 2*c/(P:ℝ) by positivity)
      exact h.trans_eq (by ring)
    have h := band_discarded_row hu hreal hdd q i hi (habs.trans_lt hStrip) ht hK hB hs hqI hC
    rw [he] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hiP (by positivity))
  have hh := band_source_coefficient hρ (mem_slope hu.deriv) hu.mem hR hCol
  have hm : (∑ q ∈ Wiener.indices S, ‖R q‖) = size 0 R := by
    unfold size mass
    simp only [weight_real,one_mul]
    exact (tsum_eq_sum (s := Wiener.indices S) fun i hi => by rw [hR i hi,norm_zero]).symm
  rw [hm] at hh
  exact hh.trans_eq (by dsimp [A]; ring)

end KAM.Supplement
