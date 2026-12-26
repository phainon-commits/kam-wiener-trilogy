import KAM.III.ProfileCertificateListPolynomial

/-! Integer data checks for the reciprocal multiplier's rounded powers. -/
namespace KAM.III.Profile.Certificate

theorem roundStep_zero : roundStep 0 = 0 := by decide +kernel

theorem roundStep_error (x : ℤ) : 2*|roundStep x*(inputDen:ℤ)-x| ≤ (inputDen:ℤ) := by
  have h₁ := Int.emod_nonneg (x+500000000000) (by decide : (1000000000000:ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos (x+500000000000) (by decide : 0 < (1000000000000:ℤ))
  unfold roundStep inputDen
  norm_num only [Int.natCast_pow,Int.cast_ofNat]
  have h₃ := Int.emod_add_mul_ediv (x+500000000000) 1000000000000
  have he : |(x+500000000000)/1000000000000*1000000000000-x| ≤ 500000000000 := by
    rw [abs_le]
    rw [mul_comm ((x+500000000000)/1000000000000)]
    omega
  omega

theorem gridIndex_map_roundStep (a j : ℤ) (u : List ℤ) :
    gridIndex a (u.map roundStep) j = roundStep (gridIndex a u j) := by
  unfold gridIndex
  by_cases h : a ≤ j
  · rw [if_pos h,if_pos h,List.getElem?_map]
    cases u[(j-a).toNat]? <;> simp [roundStep_zero]
  · rw [if_neg h,if_neg h,roundStep_zero]

theorem checked_residual_integer {n : ℕ} {u v : List ℤ}
    (h : reciprocalPairValid n u v = true) (j : ℤ) :
    2*|gridIndex (-(12*(n:ℤ))+ -12) v j*(inputDen:ℤ)-
      convolutionInteger (-(12*(n:ℤ))) (-12) j u reciprocalBase| ≤ (inputDen:ℤ) := by
  have he := (of_decide_eq_true h).2.2
  rw [he,exactNextRow,gridIndex_map_roundStep,gridIndex_polynomialMul]
  exact roundStep_error _

end KAM.III.Profile.Certificate





