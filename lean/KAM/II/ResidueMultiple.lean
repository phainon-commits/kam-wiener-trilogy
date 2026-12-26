import KAM.II.ResidueSpacing

/-! Arithmetic of the central quarter band, in the regime 8L < Q. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω A : ℝ} {N L : ℕ} {w : Window ω N} {i : ℤ}

def Quarter (i : ℤ) (L : ℕ) := |(i:ℝ)-L| ≤ (L:ℝ)/4

theorem InRange.pos (hr : w.InRange A L) : 0 < (L:ℝ) :=
  w.Ppos.trans_le (Nat.cast_le.mpr hr.lo)

theorem Quarter.low (hi : Quarter i L) : (L:ℝ) ≤ 2*(i:ℝ) := by
  linarith only [(abs_le.mp hi).1,Nat.cast_nonneg (α := ℝ) L]

theorem Quarter.high (hi : Quarter i L) : (i:ℝ) ≤ 2*(L:ℝ) := by
  linarith only [(abs_le.mp hi).2,Nat.cast_nonneg (α := ℝ) L]

theorem Quarter.pos (hi : Quarter i L) (hr : w.InRange A L) : 0 < i := by
  have : 0 < (i:ℝ) := by linarith only [hr.pos,hi.low]
  exact_mod_cast this

theorem Quarter.half (hi : Quarter i L) (hr : w.InRange A L) : 4*(i:ℝ) < w.Q := by
  have hu : 8*(L:ℝ) < w.Q := by exact_mod_cast hr.hi
  linarith only [hu,hi.high]

theorem InRange.central_upper (hr : w.InRange A L) (hi : Quarter i L) :
    (chord ω i)⁻¹ ≤ 2*((w.P:ℝ)*w.Q/L) := by
  lift i to ℕ using (hi.pos hr).le
  have hx : 0 < i := by exact_mod_cast hi.pos hr
  have hu := hi.half hr
  rw [Int.cast_natCast] at hu
  have hb : 2*i < w.Q := by exact_mod_cast (show 2*(i:ℝ)<w.Q by linarith)
  apply (w.u.first_half_gain w.strict hx hb).trans
  have hh := hi.low
  rw [Int.cast_natCast] at hh
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hr.pos]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (w.Q:ℝ)*w.P)).trans_eq (by ring)

theorem multiple_error {k : ℤ} (hk : (w.P:ℤ) ∣ k) :
    (w.P:ℝ)*err ω k ≤ |(k:ℝ)| * w.u.x := by
  obtain ⟨d,rfl⟩ := hk
  rw [mul_comm (w.P:ℤ),Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos w.Ppos]
  apply (mul_le_mul_of_nonneg_left (err_mul ω d w.P) w.Ppos.le).trans_eq
  rw [w.u.err_eq w.strict]
  ring

theorem InRange.central_lower (hr : w.InRange A L) (hi : Quarter i L)
    (hd : (w.P:ℤ) ∣ i) :
    (w.P:ℝ)*w.Q/L ≤ 4*Real.pi * (chord ω i)⁻¹ := by
  have hm := multiple_error (w := w) hd
  rw [abs_of_pos (show 0 < (i:ℝ) by exact_mod_cast hi.pos hr)] at hm
  have hx : (w.Q:ℝ)*(w.P*err ω i) ≤ 2*(L:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (hm.trans
      (mul_le_mul_of_nonneg_right hi.high w.u.xp.le)) w.Qpos.le).trans
    linarith only [mul_le_mul_of_nonneg_left w.u.x_upper.le (Nat.cast_nonneg (α := ℝ) L)]
  obtain ⟨hw,_⟩ := w.genuine
  rw [← div_eq_mul_inv,div_le_div_iff₀ hr.pos (chord_pos hw (hi.pos hr).ne')]
  linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le,
    mul_le_mul_of_nonneg_left (chord_upper ω i) (mul_pos w.Ppos w.Qpos).le]

end KAM.II.Window
