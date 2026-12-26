import KAM.III.ProfileCertificateVInteger

/-! Real Wiener residuals from the checked integer reciprocal powers. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

theorem reciprocal_base_length : reciprocalBase.length = 25 := by decide +kernel

theorem reciprocal_base_eq : gridSeq (-12) reciprocalBase inputDen = reciprocalInputSeq := by
  funext j
  by_cases hj : j = 0
  · subst j
    have he : gridIndex (-12) reciprocalBase 0 = 0 := by decide +kernel
    simp [gridSeq,he,reciprocalInputSeq,spike,multiplierSeq,p_zero]
  by_cases h : -12 ≤ j ∧ j ≤ 12
  · have hpos : -12 ≤ j := h.1
    let n := (j-(-12)).toNat
    have hn : n < 25 := by omega
    have hj' : (n:ℤ)-12 = j := by omega
    have hx : n ≠ 12 := by omega
    have he : gridIndex (-12) reciprocalBase j = -((coefficients[j.natAbs]?.getD 0:ℕ):ℤ) := by
      unfold gridIndex reciprocalBase
      rw [if_pos hpos,List.getElem?_map]
      rw [List.getElem?_range hn]
      simp only [Option.map_some,Option.getD_some]
      rw [if_neg hx,show Int.ofNat n - 12 = j from hj',Int.ofNat_eq_natCast]
    unfold gridSeq reciprocalInputSeq
    simp only [he,Int.cast_neg,Int.cast_natCast,Pi.sub_apply,spike,if_neg hj,zero_sub,multiplierSeq,neg_div]
    unfold inputDen p
    push_cast
    norm_num
  · have hs : j ∉ Finset.Icc (-12:ℤ) (-12+(reciprocalBase.length:ℤ)-1) := by
      rw [reciprocal_base_length]
      simpa using h
    have hn : 13 ≤ j.natAbs := by omega
    simp [gridSeq,gridIndex_zero hs,reciprocalInputSeq,spike,hj,multiplierSeq,p_outside hn]

def roundedReciprocalPower (rows : ℕ → List ℤ) (n : ℕ) : Seq :=
  gridSeq (-(12*(n:ℤ))) (rows n) grid

def reciprocalResidualAllowance (n : ℕ) : ℝ :=
  (24*(n+1:ℕ)+1:ℕ)/(2*(grid:ℝ))

theorem roundedReciprocalPower_mem (rows : ℕ → List ℤ) (n : ℕ) : Mem 0 (roundedReciprocalPower rows n) :=
  gridSeq_mem _ _ _

theorem roundedReciprocalPower_zero {rows : ℕ → List ℤ}
    (h0 : rows 0 = [10000000000000000000]) :
    roundedReciprocalPower rows 0 = spike 0 1 := by
  funext j
  rw [roundedReciprocalPower,h0]
  have he : (-(12*((0:ℕ):ℤ))) = 0 := by norm_num
  rw [he]
  by_cases h : j=0
  · subst j
    norm_num [gridSeq,gridIndex,grid,spike]
  · have h' : j ∉ Finset.Icc (0:ℤ) (0+[10000000000000000000].length-1) := by simpa using h
    have hz : gridIndex 0 ([10000000000000000000]:List ℤ) j = 0 := gridIndex_zero h'
    simp only [gridSeq,hz,Int.cast_zero,zero_div,spike,if_neg h]

theorem roundedReciprocalPower_residual {n : ℕ} {rows : ℕ → List ℤ}
    (h : reciprocalPairValid n (rows n) (rows (n+1)) = true) :
    size 0 (roundedReciprocalPower rows (n+1)-
      conv (roundedReciprocalPower rows n) reciprocalInputSeq) ≤ reciprocalResidualAllowance n := by
  obtain ⟨hp,hn,_⟩ := of_decide_eq_true h
  let B : ℤ := -(12*((n+1:ℕ):ℤ))
  let S := Finset.Icc B (-B)
  have hB : -(12*(n:ℤ))+ -12 = B := by dsimp [B]; ring
  have hS₁ : Finset.Icc (-(12*(n:ℤ))+ -12)
      (-(12*(n:ℤ))+ -12+((rows n).length:ℤ)+(reciprocalBase.length:ℤ)-2) ⊆ S := by
    rw [hp,reciprocal_base_length,hB]
    intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hl,by dsimp [B] at *; omega⟩
  have hS₂ : Finset.Icc (-(12*(n:ℤ))+ -12)
      (-(12*(n:ℤ))+ -12+((rows (n+1)).length:ℤ)-1) ⊆ S := by
    rw [hn,hB]
    intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hl,by dsimp [B] at *; omega⟩
  have hcard : S.card = 24*(n+1)+1 := by
    unfold S
    rw [Int.card_Icc]
    dsimp [B]
    omega
  have hr := rounded_integer_residual (rows n) reciprocalBase (rows (n+1))
    (D:=grid) (E:=inputDen) (by norm_num [grid]) (by norm_num [inputDen])
    hS₁ hS₂ (fun j _ => checked_residual_integer h j)
  rw [hB,hcard,reciprocal_base_eq] at hr
  exact hr

end KAM.III.Profile.Certificate




