import KAM.II.RealCosine

/-! An arithmetic phase net obtained by radial projection of a square grid. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I
open scoped ComplexConjugate

abbrev Phase (D : ℕ) := Fin (2*D+1) × Fin (2*D+1)

def mark {D : ℕ} (j : Fin (2*D+1)) : ℝ := (j.val:ℝ)/D - 1
def square {D : ℕ} (p : Phase D) : ℂ := ⟨mark p.1,mark p.2⟩

def radial (z : ℂ) := if z = 0 then (1:ℂ) else (‖z‖:ℂ)⁻¹ * z
def phase {D : ℕ} (p : Phase D) := radial (square p)

variable {D : ℕ}

theorem radial_unit (z : ℂ) : ‖radial z‖ = 1 := by
  unfold radial
  split
  · exact norm_one
  · rename_i h
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_pos_iff.mpr h).ne']

theorem radial_distance (z : ℂ) : ‖radial z - z‖ = |1-‖z‖| := by
  have he : (‖z‖:ℂ) * radial z = z := by
    unfold radial
    split
    · rename_i h; simp [h]
    · rename_i h
      exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h).ne') z
  rw [show radial z - z = (1-(‖z‖:ℂ))*radial z by rw [sub_mul,one_mul,he],
    norm_mul,radial_unit,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]

theorem mark_cover (hD : 0 < D) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ j : Fin (2*D+1), |mark j - x| ≤ 1/D := by
  have hd : 0 < (D:ℝ) := by positivity
  have hl := (abs_le.mp hx).1
  have hr := (abs_le.mp hx).2
  have hn := Nat.floor_le (show 0 ≤ (x+1)*D from mul_nonneg (by linarith) hd.le)
  have hh := Nat.lt_floor_add_one ((x+1)*D)
  have hi : ⌊(x+1)*D⌋₊ ≤ 2*D := by
    have : (⌊(x+1)*D⌋₊:ℝ) ≤ 2*D := hn.trans
      (mul_le_mul_of_nonneg_right (by linarith) hd.le)
    exact_mod_cast this
  refine ⟨⟨_,Nat.lt_succ_of_le hi⟩,?_⟩
  unfold mark
  dsimp only
  rw [abs_le]
  rw [mul_comm (x+1)] at hn hh ⊢
  constructor <;> field_simp <;> linarith

theorem phase_unit (p : Phase D) : ‖phase p‖ = 1 := radial_unit _

theorem phase_cover (hD : 0 < D) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ p : Phase D, ‖phase p-z‖ ≤ 4/D := by
  obtain ⟨j,hj⟩ := mark_cover hD ((Complex.abs_re_le_norm z).trans hz.le)
  obtain ⟨k,hk⟩ := mark_cover hD ((Complex.abs_im_le_norm z).trans hz.le)
  let p : Phase D := (j,k)
  have he : ‖square p-z‖ ≤ 1/(D:ℝ)+1/D :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hj hk)
  have hu := abs_norm_sub_norm_le z (square p)
  rw [hz,norm_sub_rev] at hu
  refine ⟨p,(norm_sub_le_norm_sub_add_norm_sub _ (square p) _).trans ?_⟩
  rw [phase,radial_distance]
  exact (add_le_add (hu.trans he) he).trans_eq (by ring)

theorem cosine_distance {L : ℕ} (hL : 0 < L) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖cosine L z hz - cosine L w hw‖ = ‖z-w‖ := by
  have he : (cosine L z hz - cosine L w hw).val = pairVector L (z-w) := by
    apply lp.ext
    funext i
    change (cosine L z hz).val i - (cosine L w hw).val i = _
    rw [cosine_apply hL,cosine_apply hL,pairVector_apply hL]
    split_ifs <;> simp [map_sub,sub_div]
  change ‖(cosine L z hz - cosine L w hw).val‖ = _
  rw [he,Wiener.norm_eq,tsum_eq_sum (s := {(L:ℤ),-(L:ℤ)})]
  · rw [Finset.sum_pair (by omega),pairVector_apply hL,pairVector_apply hL,
      if_pos rfl,if_neg (by omega),if_pos rfl]
    rw [norm_div,norm_div,Complex.norm_ofNat,Complex.norm_conj];ring
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [pairVector_apply hL,if_neg (by omega),if_neg (by omega),norm_zero]

end KAM.II.Effective
