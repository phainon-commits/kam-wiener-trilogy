import KAM.I.Chord
import KAM.II.ResidueMultiple
import KAM.II.ResidueSpacing
import KAM.II.ResidueSum
import KAM.III.PairDivisors

/-! Divisors on nonzero residue classes around the first jump. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

def multiples (U : ℕ) : Set ℤ := {i | (U:ℤ) ∣ i}
def off (U : ℕ) : Set ℤ := {i | ¬ (U:ℤ) ∣ i}

theorem off_ne (hi : i ∈ off U) : i ≠ 0 := fun he => hi (he.symm ▸ dvd_zero _)

theorem residue_shift (h : 8*(w.P:ℝ) ≤ w.Q) (hi : 8*|(i:ℝ)| ≤ w.Q)
    (hk : k ≠ 0) (hk' : k.natAbs < w.P) (hd : (w.P:ℤ) ∣ i-k) :
    err ω k ≤ 2*err ω i := by
  have hv := w.err_before (Int.natAbs_pos.mpr hk) hk'
  have hl : err ω (k.natAbs:ℤ) = err ω k := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 k with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,err_neg]
  rw [hl] at hv
  have hu := Window.multiple_error (w := w) hd
  have hm : |(k:ℝ)| ≤ (w.P:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr hk'.le
  have ht : 4*|((i-k:ℤ):ℝ)| ≤ w.Q := by
    rw [Int.cast_sub]
    linarith only [abs_sub (i:ℝ) (k:ℝ),hm,h,hi]
  have hb : 4*((w.P:ℝ)*err ω (i-k)) ≤ 1 := by
    linarith only [hu,mul_le_mul_of_nonneg_right ht w.u.xp.le,w.u.x_upper]
  have he : err ω k ≤ err ω i + err ω (i-k) := by
    have he' := (err_sub ω i (i-k)).trans (abs_sub _ _)
    rwa [sub_sub_cancel] at he'
  apply le_of_mul_le_mul_left _ w.Ppos
  linarith only [mul_le_mul_of_nonneg_left he w.Ppos.le,hv,hb]

theorem off_lower (h : 8*(w.P:ℝ) ≤ w.Q) (hi : 8*|(i:ℝ)| ≤ w.Q) (ho : i ∈ off w.P) :
    1 ≤ (w.P:ℝ)*chord ω i := by
  have hp : 0 < (w.P:ℤ) := by exact_mod_cast w.u.hq
  let k := i % (w.P:ℤ)
  have hn : k ≠ 0 := fun he => ho (Int.dvd_of_emod_eq_zero he)
  have hk : 0 ≤ k := Int.emod_nonneg i hp.ne'
  have hku : k < w.P := Int.emod_lt_of_pos i hp
  have hkd : k.natAbs < w.P := by omega
  have hd : (w.P:ℤ) ∣ i-k := ⟨i/w.P,by dsimp [k]; have := Int.emod_add_mul_ediv i (w.P:ℤ); omega⟩
  have he := residue_shift h hi hn hkd hd
  have ha := w.err_before (Int.natAbs_pos.mpr hn) hkd
  rw [Int.natCast_natAbs,abs_of_nonneg hk] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left he w.Ppos.le,
    mul_le_mul_of_nonneg_left (chord_lower ω i) w.Ppos.le]

theorem off_compare (hw : Irrational ω) (h : 8*(w.P:ℝ) ≤ w.Q) (hi : 8*|(i:ℝ)| ≤ w.Q)
    (ho : i ∈ off w.P) (hk : k.natAbs < w.P) (hd : (w.P:ℤ) ∣ i-k) :
    (chord ω i)⁻¹ ≤ Real.pi*(chord ω k)⁻¹ := by
  have hn : k ≠ 0 := by
    rintro rfl
    rw [sub_zero] at hd
    exact ho hd
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (chord_pos hw (off_ne ho)),
    div_mul_eq_mul_div,one_le_div (chord_pos hw hn)]
  linarith only [chord_upper ω k,
    mul_le_mul_of_nonneg_left (residue_shift h hi hn hk hd) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left (chord_lower ω i) Real.pi_pos.le]

end KAM.III.Lattice
