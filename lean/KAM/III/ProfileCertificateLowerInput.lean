import KAM.III.ProfileCertificateLowerData
import KAM.III.ProfileCertificateListPolynomial

/-! Check the supplied input coefficients against the exact rounded weight formula. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def lowerIntegerInput (n : ℕ) : ℤ :=
  if n < 1026 then
    if n=513 then (grid:ℤ)
    else (if n < 513 then -1 else 1)*⌊(weightLower ((n:ℤ)-512)/lowerScale)*(grid:ℚ)⌋
  else 0

def lowerInputStart : ℤ := -513

def lowerInputValid (u : List ℤ) (n : ℕ) : Bool := decide (coefficient u n = lowerIntegerInput n)

def lowerInputBlockValid (u : List ℤ) (k : ℕ) : Bool :=
  (List.range 64).all (fun n => lowerInputValid u (64*k+n))

theorem lowerInput_check_sound {u : List ℤ} {k r : ℕ}
    (h : lowerInputBlockValid u k = true) (hr : r < 64) :
    coefficient u (64*k+r) = lowerIntegerInput (64*k+r) := by
  unfold lowerInputBlockValid at h
  exact of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr hr))

theorem lowerWitness_eq_grid_of_check {u : List ℤ} (hlen : u.length = 1026)
    (h : ∀ j < 1026, coefficient u j = lowerIntegerInput j) (j : ℤ) :
    lowerWitness j = lowerScale*((gridIndex lowerInputStart u (j-1):ℚ)/(grid:ℚ)) := by
  by_cases hj : -512 ≤ j ∧ j ≤ 513
  · let n : ℕ := (j+512).toNat
    have hn : n < 1026 := by omega
    have hn' : (n:ℤ)-512 = j := by omega
    have hidx : gridIndex lowerInputStart u (j-1) = coefficient u n := by
      unfold gridIndex coefficient lowerInputStart
      rw [if_pos (by omega : (-513:ℤ) ≤ j-1),show (j-1- -513).toNat = n by unfold n; omega]
    rw [lowerWitness,if_pos hj,hidx,h n hn,lowerIntegerInput,if_pos hn]
    by_cases he : j=1
    · rw [if_pos he,if_pos (by omega : n=513)]
      push_cast
      have hG : (grid:ℚ) ≠ 0 := by norm_num [grid]
      rw [div_self hG,mul_one]
    · rw [if_neg he,if_neg (by omega : n ≠ 513),hn']
      unfold roundDown
      push_cast
      by_cases hl : j ≤ 0
      · rw [if_pos hl,if_pos (by omega : n < 513)]
        ring
      · rw [if_neg hl,if_neg (by omega : ¬ n < 513)]
        ring
  · rw [lowerWitness,if_neg hj]
    have hS : j-1 ∉ Finset.Icc lowerInputStart (lowerInputStart+(u.length:ℤ)-1) := by
      unfold lowerInputStart
      rw [hlen]
      simp only [Finset.mem_Icc]
      omega
    simp [gridIndex_zero hS]

end KAM.III.Profile.Certificate

