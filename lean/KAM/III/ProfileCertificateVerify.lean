import KAM.III.ProfileCertificateSparse
import KAM.III.ProfileCertificateWitness

/-! Reading and checking the supplied integer lower-triangular factor. -/
namespace KAM.III.Profile.Certificate

def factor (i k : ℕ) : ℤ :=
  if k ≤ i then (integerFactor[i]?.getD [])[k]?.getD 0 else 0

def pivot (k : ℕ) : ℤ := factor k k

def precedingPivot (k : ℕ) : ℤ :=
  match k with
  | 0 => 1
  | n+1 => pivot n

def denominator (k : ℕ) : ℤ := pivot k * precedingPivot k

def factorEntry (i j k : ℕ) : ℚ := (factor i k:ℚ)*(factor j k:ℚ)/(denominator k:ℚ)

def reconstruction (i j : ℕ) : ℚ :=
  tally (min i j+1) (factorEntry i j)

theorem factorEntry_symm (i j k : ℕ) : factorEntry i j k = factorEntry j i k := by
  unfold factorEntry
  rw [mul_comm (factor i k:ℚ)]

theorem reconstruction_symm (i j : ℕ) : reconstruction i j = reconstruction j i := by
  unfold reconstruction
  rw [min_comm]
  congr 1
  funext k
  exact factorEntry_symm i j k

theorem reconstruction_full {i j : ℕ} (hi : i < 30) (_hj : j < 30) :
    reconstruction i j = ∑ k ∈ Finset.range 30, factorEntry i j k := by
  unfold reconstruction
  rw [tally_eq]
  apply Finset.sum_subset
  · exact Finset.range_mono (Nat.succ_le_of_lt ((min_le_left i j).trans_lt hi))
  · intro k _ hk
    have hkn : ¬ k < min i j+1 := fun ht => hk (Finset.mem_range.mpr ht)
    have hk' : min i j < k := by omega
    unfold factorEntry
    rcases (show i < k ∨ j < k by omega) with h|h
    · simp [factor,if_neg (not_le.mpr h)]
    · have hf : factor j k = 0 := if_neg (not_le.mpr h)
      rw [hf]
      simp

def rowValid (i : ℕ) : Bool :=
  (List.range (i+1)).all fun j => decide (reconstruction i j = (grid:ℚ)*formSparse i j)

theorem rowValid_sound {i j : ℕ} (hj : j ≤ i) (h : rowValid i = true) :
    reconstruction i j = (grid:ℚ)*formSparse i j := by
  unfold rowValid at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h j (List.mem_range.mpr (by omega)))

def pivotValid (k : ℕ) : Bool :=
  decide (0 < pivot k ∧ 0 < precedingPivot k ∧ 5646*10^8*precedingPivot k < pivot k)

theorem pivotValid_sound {k : ℕ} (hk : pivotValid k = true) :
    0 < denominator k ∧ (pivotFloor:ℝ) < (pivot k:ℝ)/((grid:ℝ)*(precedingPivot k:ℝ)) := by
  have h := of_decide_eq_true hk
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₂' : (0:ℝ) < (precedingPivot k:ℝ) := by exact_mod_cast h₂
  have hg : 0 < (grid:ℝ) := by norm_num [grid]
  refine ⟨mul_pos h₁ h₂,?_⟩
  apply (lt_div_iff₀ (mul_pos hg h₂')).2
  have he : (5646:ℝ)*10^8*precedingPivot k < pivot k := by exact_mod_cast h₃
  unfold pivotFloor
  push_cast
  norm_num [grid] at he ⊢
  linarith

theorem first_row_valid : rowValid 0 = true := by decide +kernel

theorem first_pivot_valid : pivotValid 0 = true := by decide +kernel

end KAM.III.Profile.Certificate


