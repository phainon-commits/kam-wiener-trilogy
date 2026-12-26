import KAM.I.Diophantine

/-! Irrational rotations for testing uniform powers of the Diophantine constant.
A quadratic integer norm supplies the lower bound simultaneously at all modes. -/
noncomputable section
namespace KAM.I.Strip

def nearZero (m : ℕ) : ℝ := Real.sqrt 2 / m

theorem nearZero_irrational {m : ℕ} (hm : 0 < m) : Irrational (nearZero m) :=
  irrational_sqrt_two.div_natCast hm.ne'

theorem nearZero_upper (m q : ℕ) (hm : 0 < m) :
    chord (nearZero m) q ≤ 4 * Real.pi * q / m := by
  have hp := Real.pi_pos
  have h : err (nearZero m) q ≤ (q:ℝ) * nearZero m := by
    rw [err,residue,Int.cast_natCast]
    apply (round_le _ 0).trans
    rw [Int.cast_zero,sub_zero,abs_of_nonneg (by unfold nearZero; positivity)]
  apply (chord_upper _ _).trans
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)).trans
  have hr : Real.sqrt 2 ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 2)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  unfold nearZero
  calc
    _ ≤ 2 * Real.pi * ((q:ℝ)*(2/m)) := by gcongr
    _ = _ := by ring

theorem quadratic_distance {q : ℕ} (hq : 0 < q) (p : ℤ) :
    1 ≤ 5 * q * |(q:ℝ)*Real.sqrt 2 - p| := by
  let x := (q:ℝ)*Real.sqrt 2
  have hir : Irrational x := irrational_sqrt_two.natCast_mul hq.ne'
  have hne : x^2 - (p:ℝ)^2 ≠ 0 := by
    rw [sq_sub_sq]
    apply mul_ne_zero
    · rw [← sub_neg_eq_add]
      apply sub_ne_zero.mpr
      rw [← Int.cast_neg]
      exact hir.ne_int _
    · exact sub_ne_zero.mpr (hir.ne_int p)
  have he : x^2 - (p:ℝ)^2 = ((2*(q:ℤ)^2-p^2:ℤ):ℝ) := by
    unfold x
    push_cast
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  have hd : 1 ≤ |x^2 - (p:ℝ)^2| := by
    rw [he] at hne ⊢
    have h' : 2*(q:ℤ)^2-p^2 ≠ 0 := by exact_mod_cast hne
    exact_mod_cast Int.one_le_abs h'
  have hq1 : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  change 1 ≤ 5 * q * |x - p|
  by_cases h : 1 ≤ |x - (p:ℝ)|
  · exact h.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 2*(q:ℝ) := by
    have h₂ : Real.sqrt 2 ≤ 2 :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hu : |x+(p:ℝ)| ≤ 5*(q:ℝ) := by
    apply abs_le.mpr
    obtain ⟨hl,hr⟩ := abs_lt.mp (not_le.mp h)
    constructor <;> linarith
  rw [sq_sub_sq, abs_mul] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

theorem nearZero_dioph {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 1 ≤ τ) :
    dioph (nearZero m) τ (1 / (2 * (m:ℝ))) := by
  intro k hk
  let q := k.natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr hk
  have hq1 : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  let p := round (q * nearZero m)
  have he : |(q:ℝ) * Real.sqrt 2 - ((p*(m:ℤ):ℤ):ℝ)| =
      err (nearZero m) q * (m:ℝ) := by
    rw [err, residue, Int.cast_natCast]
    have ha (z : ℝ) : |z| * (m:ℝ) = |z * m| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    rw [ha]
    congr 1
    rw [Int.cast_mul, Int.cast_natCast]
    unfold p nearZero
    field_simp
  have h₁ := quadratic_distance hq (p*m)
  rw [he] at h₁
  have h₂ : (q:ℝ) ≤ (q:ℝ)^τ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 hτ
  change 1 / _ ≤ chord (nearZero m) k * |(k:ℝ)|^τ
  rw [← chord_abs, ← abs_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ chord (nearZero m) q from norm_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_right (chord_lower _ _) (Nat.cast_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  have hp := mul_nonneg (mul_nonneg (err_nonneg (nearZero m) q) (Nat.cast_nonneg (α := ℝ) q))
    (Nat.cast_nonneg (α := ℝ) m)
  nlinarith only [h₁,hp]

theorem nearZero_gamma {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 1 ≤ τ) :
    1 / (2 * (m:ℝ)) ≤ gamma (nearZero m) τ ∧
    gamma (nearZero m) τ ≤ 4 * Real.pi / m := by
  refine ⟨(nearZero_dioph hm hτ).le_gamma, (gamma_le _ _ one_pos).trans ?_⟩
  simpa using nearZero_upper m 1 hm

end KAM.I.Strip
