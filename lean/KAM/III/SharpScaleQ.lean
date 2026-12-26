import KAM.III.SharpHigh

/-! The cutoff Q controls both the middle path and the entire late path. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {I H : ℕ}

def peakFactor := 8*spacingConstant

theorem peakFactor_pos : 0 < peakFactor := mul_pos (by norm_num) spacingConstant_pos

theorem whole_prefix (h : SparsePairs hw) (j : ℕ) (hl : 0 < L) :
    ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω L m r ∧
      m^2 = spacingConstant*(4*((h.Q j:ℝ)^2+volume (h.Q j) L)) := by
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hV := volume_pos hq hl
  have hl' : (0:ℝ) < L := by positivity
  have hr : 0 ≤ r := by norm_num [r]
  apply Slow.prefix_of_point hw hl' (by positivity) hr
  intro i hi
  apply (future_prefix h j i hi).trans
  rcases le_total i (h.Q j) with ht|ht
  · rw [max_eq_left (Nat.cast_le.mpr ht),mul_assoc,← Real.rpow_add (by positivity),
      sub_add_cancel,Real.rpow_two]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV.le)
      (by norm_num : (0:ℝ) ≤ 4)).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hr))
  rw [max_eq_right (Nat.cast_le.mpr ht)]
  have hv := profile_power hl' hr le_rfl (le_refl i)
  apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by norm_num)

theorem early_prefix (h : SparsePairs hw) (j : ℕ) (hl : 0 < L) (he : L ≤ h.Q j) :
    ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω L m r ∧ m^2 ≤ peakFactor*(h.Q j:ℝ)^2 := by
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  obtain ⟨m,hm,ha,hb⟩ := whole_prefix h j hl
  have hh : volume (h.Q j) L ≤ (h.Q j:ℝ)^2 := by
    rw [← volume_Q hq,volume,volume]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr he) (by norm_num [r])) (by positivity)
  refine ⟨m,hm,ha,?_⟩
  rw [hb,peakFactor]
  linarith only [mul_le_mul_of_nonneg_left hh spacingConstant_pos.le]

theorem late_prefix (h : SparsePairs hw) (j : ℕ) (hi : 0 < I) (he : I ≤ h.Q j) (hl : I ≤ L) :
    ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω L m r ∧
      m^2*(L:ℝ)^(-r) ≤ peakFactor*(h.Q j:ℝ)^2*(I:ℝ)^(-r) := by
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  obtain ⟨m,hm,ha,hb⟩ := whole_prefix h j (hi.trans_le hl)
  refine ⟨m,hm,ha,?_⟩
  have ht (n : ℕ) (hn : I ≤ n) : (h.Q j:ℝ)^2*(n:ℝ)^(-r) ≤ (h.Q j:ℝ)^2*(I:ℝ)^(-r) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (Nat.cast_le.mpr hn) (by norm_num [r])) (sq_nonneg _)
  have hu := ht _ he
  have hv := ht _ hl
  rw [← volume_Q hq,mul_comm (volume _ _),volume_cancel hq,volume_Q hq] at hu
  have hw' := volume_cancel (Q:=h.Q j) (hi.trans_le hl)
  rw [hb,peakFactor]
  linarith only [mul_le_mul_of_nonneg_left hu spacingConstant_pos.le,
    mul_le_mul_of_nonneg_left hv spacingConstant_pos.le,congrArg (fun x : ℝ => spacingConstant*x) hw']

end KAM.III.Sharp
