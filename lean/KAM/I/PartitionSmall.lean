import KAM.I.Diophantine

/-! Low indices and the rational determinant alternative. -/
noncomputable section
namespace KAM.I.Strip

variable {ω A ν L X : ℝ}

/-- Move an index into the first octave starting at a real threshold. -/
theorem first_multiple {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∃ l : ℕ, 0 < l ∧ y ≤ l*x ∧ l*x ≤ 2*y := by
  have hy := hx.trans_le hxy
  let l := ⌈y/x⌉₊
  have hl : y ≤ (l:ℝ)*x := (div_le_iff₀ hx).mp (Nat.le_ceil _)
  have hu : (l:ℝ)*x < (y/x+1)*x :=
    mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hy hx).le) hx
  rw [add_mul,div_mul_cancel₀ _ hx.ne',one_mul] at hu
  have hp : (0:ℝ) < l := pos_of_mul_pos_left (hy.trans_le hl) hx.le
  exact ⟨l,by exact_mod_cast hp,hl,by linarith⟩

theorem low_chord (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hA : 0 ≤ A) {k : ℤ} (hk : k ≠ 0) (hν : |(k:ℝ)| ≤ ν) :
    |(k:ℝ)| ≤ 2 * Z ω A ν (2*ν) * ν * chord ω k := by
  have hx : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have hv := hx.trans_le hν
  obtain ⟨l,hl,h₁,h₂⟩ := first_multiple hx hν
  have hp : (l:ℤ)*k ≠ 0 := mul_ne_zero (by exact_mod_cast hl.ne') hk
  have he : |((↑((l:ℤ)*k)):ℝ)| = (l:ℝ)*|(k:ℝ)| := by
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)]
  have hu := Z_bound hω h hp (he.symm ▸ h₁)
  have hz := Z_pos hω h ν (show 0 < 2*ν by positivity)
  have hr : 1 ≤ Z ω A ν (2*ν) * chord ω (l*k) := by
    apply (inv_le_iff_one_le_mul₀ (chord_pos hω hp)).mp
    exact hu.trans (Z_mono _ _ hA (abs_nonneg _) (by rwa [he]))
  have ha := hr.trans (mul_le_mul_of_nonneg_left (chord_mul ω l k) hz.le)
  calc
    _ ≤ |(k:ℝ)| * (Z ω A ν (2*ν) * (l*chord ω k)) := le_mul_of_one_le_right hx.le ha
    _ = (l*|(k:ℝ)|) * (Z ω A ν (2*ν) * chord ω k) := by ring
    _ ≤ 2*ν * (Z ω A ν (2*ν) * chord ω k) := mul_le_mul_of_nonneg_right h₂
      (mul_nonneg hz.le (chord_pos hω hk).le)
    _ = _ := by ring

def badCost (ω A ν : ℝ) : ℝ := 4 * Real.pi * Z ω A ν (2*ν)

theorem badCost_pos (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hv : 0 < ν) : 0 < badCost ω A ν :=
  mul_pos (by positivity) (Z_pos hω h ν (by positivity))

theorem low_err (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hA : 0 ≤ A) {k : ℤ} (hk : k ≠ 0) (hν : |(k:ℝ)| ≤ ν) :
    |(k:ℝ)| ≤ badCost ω A ν * ν * err ω k := by
  have hv := (show 0 < |(k:ℝ)| from abs_pos.mpr (by exact_mod_cast hk)).trans_le hν
  have hz := Z_pos hω h ν (show 0 < 2*ν by positivity)
  apply (low_chord hω h hA hk hν).trans
  apply (mul_le_mul_of_nonneg_left (chord_upper ω k) (by positivity :
    0 ≤ 2 * Z ω A ν (2*ν) * ν)).trans_eq
  unfold badCost
  ring

theorem determinant_bound {B : ℝ} {i q : ℤ} (hB : 0 < B) (hq : 0 < |(q:ℝ)|)
    (hv : 0 < ν) (hi : ν/4 ≤ |(i:ℝ)|) (hiX : |(i:ℝ)| ≤ X)
    (hvX : ν ≤ X) (hsmall : err ω q ≤ 1/(2*X))
    (hlow : |(q:ℝ)| ≤ B * ν * err ω q) : 1 ≤ B * chord ω i := by
  have hx := hv.trans_le hvX
  have he : X * err ω q ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*X)).mp hsmall
    linarith
  have hc := mul_le_mul_of_nonneg_left (chord_lower ω i) hB.le
  apply le_trans _ hc
  rcases determinant ω i q with h|h
  · have hi0 : 0 < |(i:ℝ)| := by linarith
    have hh : |(q:ℝ)| * (ν/4) ≤ |(q:ℝ)| * (B * ν * err ω i) := by
      calc
        _ ≤ |(q:ℝ)| * |(i:ℝ)| := mul_le_mul_of_nonneg_left hi hq.le
        _ ≤ B * ν * err ω q * |(i:ℝ)| := mul_le_mul_of_nonneg_right hlow hi0.le
        _ = B * ν * (|(i:ℝ)| * err ω q) := by ring
        _ = _ := by rw [h]; ring
    have h' := (mul_le_mul_iff_right₀ hq).mp hh
    apply (mul_le_mul_iff_right₀ hv).mp
    nlinarith only [h']
  · have hqB : |(q:ℝ)| ≤ B / 2 := by
      have h' := (mul_le_mul_of_nonneg_right hvX (err_nonneg ω q)).trans he
      rw [mul_assoc] at hlow
      exact hlow.trans ((mul_le_mul_of_nonneg_left h' hB.le).trans_eq (by ring))
    have ht := (mul_le_mul_of_nonneg_right hiX (err_nonneg ω q)).trans he
    nlinarith only [h,ht,mul_le_mul_of_nonneg_right hqB (err_nonneg ω i),
      mul_nonneg hB.le (err_nonneg ω i)]

end KAM.I.Strip
