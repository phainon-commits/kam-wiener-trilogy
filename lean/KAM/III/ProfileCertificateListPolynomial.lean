import KAM.III.ProfileCertificateConvolutionInteger

/-! Sequential convolution of finite integer coefficient lists. -/
namespace KAM.III.Profile.Certificate

theorem coefficient_nil (n : ℕ) : coefficient [] n = 0 := by simp [coefficient]

theorem coefficient_cons_zero (x : ℤ) (v : List ℤ) : coefficient (x::v) 0 = x := by
  simp [coefficient]

theorem coefficient_cons_succ (x : ℤ) (v : List ℤ) (n : ℕ) :
    coefficient (x::v) (n+1) = coefficient v n := by
  simp [coefficient]

theorem coefficient_add (u v : List ℤ) (n : ℕ) :
    coefficient (polynomialAdd u v) n = coefficient u n+coefficient v n := by
  induction n generalizing u v with
  | zero => cases u <;> cases v <;> simp [polynomialAdd,coefficient_nil,coefficient_cons_zero]
  | succ n ih =>
    cases u <;> cases v <;>
      simp [polynomialAdd,coefficient_nil,coefficient_cons_succ,ih]

theorem coefficient_map_mul (v : List ℤ) (x : ℤ) (n : ℕ) :
    coefficient (v.map (fun y => x*y)) n = x*coefficient v n := by
  induction n generalizing v with
  | zero => cases v <;> simp [coefficient_nil,coefficient_cons_zero]
  | succ n ih => cases v <;> simp [coefficient_nil,coefficient_cons_succ,ih]

theorem coefficient_shift (a j : ℤ) (v : List ℤ) :
    gridIndex a (0::v) j = gridIndex (a+1) v j := by
  unfold gridIndex
  by_cases h : a ≤ j
  · by_cases h' : a+1 ≤ j
    · rw [if_pos h,if_pos h']
      have he : (j-a).toNat = (j-(a+1)).toNat+1 := by omega
      rw [he]
      rfl
    · have he : (j-a).toNat = 0 := by omega
      rw [if_pos h,if_neg h',he]
      rfl
  · rw [if_neg h,if_neg (by omega : ¬ a+1 ≤ j)]

theorem gridIndex_add (a j : ℤ) (u v : List ℤ) :
    gridIndex a (polynomialAdd u v) j = gridIndex a u j+gridIndex a v j := by
  unfold gridIndex
  by_cases h : a ≤ j
  · simp only [h,if_pos]
    exact coefficient_add u v _
  · simp [h]

theorem gridIndex_map_mul (a j : ℤ) (v : List ℤ) (x : ℤ) :
    gridIndex a (v.map (fun y => x*y)) j = x*gridIndex a v j := by
  unfold gridIndex
  by_cases h : a ≤ j
  · simp only [h,if_pos]
    exact coefficient_map_mul v x _
  · simp [h]

theorem convolutionInteger_range (a b j : ℤ) (v u : List ℤ) :
    convolutionInteger a b j v u =
      ∑ n ∈ Finset.range u.length, coefficient u n*gridIndex a v (j-(b+n)) := by
  unfold convolutionInteger
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ => b+n)
  · intro n hn
    have h := Finset.mem_range.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n _ m _ h
    omega
  · intro k hk
    have h := Finset.mem_Icc.mp hk
    let n := (k-b).toNat
    have hn : (n:ℤ) = k-b := Int.toNat_of_nonneg (by omega)
    exact ⟨n,Finset.mem_range.mpr (by omega),by omega⟩
  · intro n _
    have he : gridIndex b u (b+(n:ℤ)) = coefficient u n := by
      unfold gridIndex coefficient
      rw [if_pos (by omega : b ≤ b+(n:ℤ)),show (b+(n:ℤ)-b).toNat = n by omega]
    rw [he]

theorem gridIndex_translate (a b j : ℤ) (v : List ℤ) :
    gridIndex (a+b) v j = gridIndex a v (j-b) := by
  unfold gridIndex
  by_cases h : a+b ≤ j
  · rw [if_pos h,if_pos (by omega : a ≤ j-b),show j-(a+b) = j-b-a by ring]
  · rw [if_neg h,if_neg (by omega : ¬ a ≤ j-b)]

theorem gridIndex_polynomialMul (a b j : ℤ) (v u : List ℤ) :
    gridIndex (a+b) (polynomialMul v u) j = convolutionInteger a b j v u := by
  induction u generalizing b with
  | nil =>
    rw [convolutionInteger_range,polynomialMul]
    simp [gridIndex]
  | cons x u ih =>
    rw [polynomialMul,gridIndex_add,gridIndex_map_mul,coefficient_shift,
      add_assoc,ih,convolutionInteger_range,convolutionInteger_range,List.length_cons,Finset.sum_range_succ']
    rw [coefficient_cons_zero,Int.natCast_zero,add_zero,gridIndex_translate a b j v,add_comm]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by
      rw [coefficient_cons_succ,Int.natCast_succ]
      congr 3
      ring

end KAM.III.Profile.Certificate



