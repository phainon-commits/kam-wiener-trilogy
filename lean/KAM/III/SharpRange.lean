import KAM.III.SharpFuture

/-! Recenter the arithmetic window at the carrier, independent of the observed cutoff. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem future_discount {l q : ℝ} (hl : 0 < l) (hh : 8*l ≤ q) :
    4*q^(2-r) ≤ l^(-r)*q^2/2 := by
  have hq : 0 < q := by linarith
  have hh' : (8:ℝ) ≤ (8:ℝ)^r := Real.self_le_rpow_of_one_le (by norm_num) (by norm_num [r])
  have h₁ := (mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hl.le r)).trans
    ((Real.mul_rpow (by norm_num) hl.le).symm.trans_le (Real.rpow_le_rpow (by positivity) hh
      (by norm_num [r])))
  rw [Real.rpow_sub hq,Real.rpow_two,Real.rpow_neg hl.le]
  have h₂ := Real.rpow_pos_of_pos hl r
  have h₃ := Real.rpow_pos_of_pos hq r
  field_simp
  linarith

theorem chosen_range (h : SparsePairs hw) (j : ℕ) (hP : h.P j ≤ L) (hQ : 8*L < h.Q j) :
    ∃ w : Window ω (L-1), w.P = h.P j ∧ w.Q = h.Q j ∧ w.InRange r L := by
  have hl : 0 < L := (show 0 < h.P j from SparsePairs.den_pos hw _).trans_le hP
  have hl' : 0 < (L:ℝ) := by positivity
  let w : Window ω (L-1) :=
    ⟨CF.pair hw (h.index j+1),show h.P j ≤ 8*(L-1+1) by omega,
      show 8*(L-1+1) < h.Q j by omega,⟨hw,h.index j+1,rfl⟩⟩
  refine ⟨w,rfl,rfl,by omega,hP,hQ,?_⟩
  have hq := w.Qpos
  have hbound : rho ω r (L-1) ≤ (L:ℝ)^(-r)*(w.Q:ℝ)^2/2 := by
    apply rho_le (by positivity)
    intro i hi
    have hi' : L ≤ i := by omega
    by_cases hb : i < w.Q
    · have hc := chord_pos hw (by exact_mod_cast (hl.trans_le hi').ne' : (i:ℤ) ≠ 0)
      have he : (chord ω i)⁻¹ ≤ (w.Q:ℝ)/2 := by
        rw [inv_le_iff_one_le_mul₀ hc]
        linarith only [w.chord_min (hl.trans_le hi') hb]
      rw [Strip.K,div_eq_mul_inv,← inv_pow]
      refine (mul_le_mul (Real.rpow_le_rpow_of_nonpos hl' (Nat.cast_le.mpr hi')
        (by norm_num [r] : -r ≤ 0)) (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) he 2)
        (sq_nonneg _) (by positivity)).trans ?_
      linarith only [mul_nonneg (Real.rpow_nonneg hl'.le (-r)) (sq_nonneg (w.Q:ℝ))]
    exact (future_row h j (le_of_not_gt hb)).trans (future_discount hl'
      (show 8*(L:ℝ) ≤ h.Q j by exact_mod_cast hQ.le))
  refine (mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ (L:ℝ)^r)).trans_lt ?_
  rw [Real.rpow_neg hl'.le]
  have he := Real.rpow_pos_of_pos hl' r
  field_simp
  norm_num

end KAM.III.Sharp
