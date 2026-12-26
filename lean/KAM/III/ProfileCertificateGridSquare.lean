import KAM.III.ProfileCertificateGridEval

/-! Reconstruct a square and its residual from integer coefficient equalities. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

theorem gridSquare_reconstruct {a : ℤ} {D offset : ℕ} (hD : 0 < D)
    (root input residual : List ℤ)
    (h : ∀ n, coefficient (polynomialMul root root) n =
      coefficient (polynomialAdd ((List.replicate offset 0) ++ input.map (fun x => (D:ℤ)*x)) residual) n) :
    conv (gridSeq a root D) (gridSeq a root D) =
      gridSeq (a+a+(offset:ℤ)) input D+gridSeq (a+a) residual (D^2) := by
  let target := (List.replicate offset 0) ++ input.map (fun x => (D:ℤ)*x)
  have ht (j : ℤ) : gridIndex (a+a) target j = (D:ℤ)*gridIndex (a+a+(offset:ℤ)) input j := by
    dsimp only [target]
    rw [gridIndex_zeroPad,gridIndex_map_mul]
  funext j
  rw [convolution_integer _ _ _ _ _ hD hD,← gridIndex_polynomialMul]
  have he : gridIndex (a+a) (polynomialMul root root) j =
      gridIndex (a+a) (polynomialAdd target residual) j := by
    unfold gridIndex
    by_cases hj : a+a ≤ j
    · rw [if_pos hj,if_pos hj]
      exact h _
    · rw [if_neg hj,if_neg hj]
  rw [he,gridIndex_add,ht]
  unfold gridSeq
  rw [Pi.add_apply]
  push_cast
  have hD' : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [pow_two]
  field_simp

end KAM.III.Profile.Certificate
