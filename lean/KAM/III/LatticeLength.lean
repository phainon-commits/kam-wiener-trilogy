import KAM.III.LatticeOff

/-! Signed nearest representatives and quotient word length for the two-angle lift. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

def fast (U : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then round ((k:ℝ)/U) else -round (((-k:ℤ):ℝ)/U)
def slow (U : ℕ) (k : ℤ) : ℤ := k - (U:ℤ) * fast U k
def len (U : ℕ) (k : ℤ) : ℝ := |((slow U k):ℝ)|

theorem fast_neg (U : ℕ) (k : ℤ) : fast U (-k) = -fast U k := by
  rcases lt_trichotomy k 0 with h|h|h
  · simp [fast, h.not_ge, h.le]
  · simp [fast, h]
  · simp [fast, h.le, h.not_ge]

theorem slow_neg (U : ℕ) (k : ℤ) : slow U (-k) = -slow U k := by
  rw [slow, slow, fast_neg]
  ring

theorem reconstruct (U : ℕ) (k : ℤ) : slow U k + (U:ℤ) * fast U k = k := sub_add_cancel _ _

theorem len_nn (U : ℕ) (k : ℤ) : 0 ≤ len U k := abs_nonneg _

theorem len_eq (hU : 0 < U) (k : ℤ) :
    len U k = (U:ℝ) * |(k:ℝ)/U - fast U k| := by
  have hu : 0 < (U:ℝ) := by exact_mod_cast hU
  rw [len, slow, ← abs_of_pos hu, ← abs_mul]
  rw [abs_of_pos hu]
  push_cast
  congr 1
  field_simp

theorem fast_best (U : ℕ) (k z : ℤ) :
    |(k:ℝ)/U - fast U k| ≤ |(k:ℝ)/U - z| := by
  unfold fast
  split
  · exact round_le _ _
  · have H := round_le (((-k:ℤ):ℝ)/U) (-z)
    rw [Int.cast_neg, neg_div, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm, Int.cast_neg,
      neg_sub_neg, abs_sub_comm (z:ℝ)] at H
    rw [Int.cast_neg, Int.cast_neg, neg_div, sub_neg_eq_add]
    exact H

theorem len_half (hU : 0 < U) (k : ℤ) : len U k ≤ (U:ℝ)/2 := by
  rw [len_eq hU, div_eq_mul_one_div (U:ℝ) 2]
  exact mul_le_mul_of_nonneg_left ((fast_best U k _).trans (abs_sub_round _)) (by positivity)

theorem len_le (hU : 0 < U) {s : ℤ} (h : (U:ℤ) ∣ k-s) : len U k ≤ |(s:ℝ)| := by
  obtain ⟨z,hz⟩ := h
  have hu : 0 < (U:ℝ) := by exact_mod_cast hU
  have he : (k:ℝ) - s = U*(z:ℝ) := by exact_mod_cast hz
  rw [len_eq hU]
  refine (mul_le_mul_of_nonneg_left (fast_best U k z) hu.le).trans_eq ?_
  rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, mul_sub, mul_div_cancel₀ _ hu.ne']
  rw [← he, sub_sub_cancel]

theorem len_self (hU : 0 < U) (k : ℤ) : len U k ≤ |(k:ℝ)| := len_le hU (by simp)

theorem len_zero (hU : 0 < U) (h : (U:ℤ) ∣ k) : len U k = 0 := by
  exact le_antisymm (by simpa using len_le hU (k:=k) (s:=0) (by simpa)) (len_nn _ _)

theorem len_add (hU : 0 < U) (i j : ℤ) : len U (i+j) ≤ len U i + len U j := by
  have h : (U:ℤ) ∣ i+j-(slow U i + slow U j) := by
    refine ⟨fast U i + fast U j, ?_⟩
    unfold slow
    ring
  exact (len_le hU h).trans (by rw [Int.cast_add]; exact abs_add_le _ _)

end KAM.III.Lattice
