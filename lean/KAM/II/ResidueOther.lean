import KAM.II.ResidueMultiple

/-! Nonzero residues in the quarter band retain the separation of
the initial block. This comparison does not require a numeric bound on π. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω A : ℝ} {N L j : ℕ} {w : Window ω N} {i : ℤ}

theorem InRange.err_shift (hr : w.InRange A L) (hi : Quarter i L) (hj : 0 < j)
    (hp : j < w.P) (hd : (w.P:ℤ) ∣ i-j) :
    err ω j ≤ 2*err ω i := by
  have hv := w.err_before hj hp
  have hu := multiple_error (w := w) hd
  have hj' : (j:ℝ) ≤ 2*(i:ℝ) :=
    ((Nat.cast_le.mpr hp.le).trans (Nat.cast_le.mpr hr.lo)).trans hi.low
  have ht : |((i-(j:ℤ):ℤ):ℝ)| ≤ (i:ℝ) := by
    rw [Int.cast_sub,Int.cast_natCast]
    exact abs_le.mpr ⟨by linarith,sub_le_self _ (by positivity)⟩
  have hb : 4*((w.P:ℝ)*err ω (i-j)) ≤ 1 := by
    have hs := hu.trans (mul_le_mul_of_nonneg_right ht w.u.xp.le)
    linarith only [hs,mul_le_mul_of_nonneg_right (hi.half hr).le w.u.xp.le,w.u.x_upper]
  have he : err ω j ≤ err ω i + err ω (i-j) := by
    have he' := (err_sub ω i (i-j)).trans (abs_sub _ _)
    rwa [sub_sub_cancel] at he'
  apply le_of_mul_le_mul_left _ w.Ppos
  linarith only [mul_le_mul_of_nonneg_left he w.Ppos.le,hv,hb]

theorem InRange.other (hr : w.InRange A L) (hi : Quarter i L) (hj : 0 < j)
    (hp : j < w.P) (hd : (w.P:ℤ) ∣ i-j) :
    (chord ω i)⁻¹ ≤ Real.pi * (chord ω j)⁻¹ := by
  obtain ⟨hw,_⟩ := w.genuine
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (chord_pos hw (hi.pos hr).ne'),
    div_mul_eq_mul_div,one_le_div (chord_pos hw (by positivity))]
  linarith only [chord_upper ω j,
    mul_le_mul_of_nonneg_left (hr.err_shift hi hj hp hd) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left (chord_lower ω i) Real.pi_pos.le]

def profile (w : Window ω N) (L : ℕ) (i : ℤ) : ℝ :=
  if i%(w.P:ℤ) = 0 then 2*((w.P:ℝ)*w.Q/L) else Real.pi*(chord ω (i%(w.P:ℤ)))⁻¹

theorem InRange.cover (hr : w.InRange A L) (hi : Quarter i L) :
    (chord ω i)⁻¹ ≤ w.profile L i := by
  unfold profile
  split
  · exact hr.central_upper hi
  rename_i hn
  have hp : 0 < (w.P:ℤ) := by exact_mod_cast w.u.hq
  have ht := Int.emod_add_mul_ediv i (w.P:ℤ)
  have hd : (w.P:ℤ) ∣ i-i%(w.P:ℤ) := ⟨i/w.P,by omega⟩
  have he := Int.emod_nonneg i hp.ne'
  have hb := Int.emod_lt_of_pos i hp
  let j := (i%(w.P:ℤ)).toNat
  have hj : (j:ℤ) = i%(w.P:ℤ) := Int.toNat_of_nonneg he
  rw [← hj] at hd ⊢
  exact hr.other hi (by omega) (by omega) hd

end KAM.II.Window
