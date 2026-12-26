import KAM.III.ProfileCertificateListPolynomial

/-! Evaluation and norm sums for finite grid sequences. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

theorem gridIndex_zeroPad (a j : ℤ) (n : ℕ) (v : List ℤ) :
    gridIndex a (List.replicate n 0++v) j = gridIndex (a+n) v j := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,coefficient_shift,ih]
    rw [show a+1+(n:ℤ) = a+((n+1:ℕ):ℤ) by omega]

theorem gridSeq_eval_poly (a : ℤ) (u : List ℤ) (D : ℕ) (x : ℝ) :
    eval (gridSeq a u D) x =
      poly (Finset.Icc a (a+(u.length:ℤ)-1)) (gridSeq a u D) x := by
  unfold eval poly
  apply tsum_eq_sum
  intro j hj
  simp [gridSeq,gridIndex_zero hj]

theorem integer_power_sum (u : List ℤ) (k : ℕ) :
    (∑ n ∈ Finset.range u.length, |coefficient u n|^k) = (u.map fun x => |x|^k).sum := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.length_cons,Finset.sum_range_succ',coefficient_cons_zero,List.map_cons,List.sum_cons]
    simp_rw [coefficient_cons_succ]
    rw [ih,add_comm]

theorem gridSeq_norm_power_sum (a : ℤ) (u : List ℤ) {D : ℕ} (_hD : 0 < D) (k : ℕ) :
    (∑ j ∈ Finset.Icc a (a+(u.length:ℤ)-1), ‖gridSeq a u D j‖^k) =
      (((u.map fun x => |x|^k).sum:ℤ):ℝ)/(D:ℝ)^k := by
  have he : (∑ j ∈ Finset.Icc a (a+(u.length:ℤ)-1), ‖gridSeq a u D j‖^k) =
      ∑ n ∈ Finset.range u.length, (|(coefficient u n:ℝ)|^k)/(D:ℝ)^k := by
    symm
    apply Finset.sum_bij (fun (n : ℕ) _ => a+n)
    · intro n hn
      have h := Finset.mem_range.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro n _ q _ h
      omega
    · intro j hj
      have h := Finset.mem_Icc.mp hj
      let n := (j-a).toNat
      have hn : (n:ℤ) = j-a := Int.toNat_of_nonneg (by omega)
      exact ⟨n,Finset.mem_range.mpr (by omega),by omega⟩
    · intro n _
      unfold gridSeq gridIndex coefficient
      rw [if_pos (by omega : a ≤ a+(n:ℤ)),show (a+(n:ℤ)-a).toNat = n by omega,
        norm_div,Complex.norm_intCast,Complex.norm_natCast,div_pow]
  rw [he,← Finset.sum_div]
  have h := congrArg (fun z : ℤ => (z:ℝ)) (integer_power_sum u k)
  push_cast at h
  rw [h]
  have cast_sum (xs : List ℤ) : (xs.map (Int.cast : ℤ → ℝ)).sum = (xs.sum:ℝ) := by
    induction xs with
    | nil => simp
    | cons x xs ih => rw [List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,ih]
  rw [cast_sum]

theorem gridSeq_size_eq (a : ℤ) (u : List ℤ) {D : ℕ} (hD : 0 < D) :
    size 0 (gridSeq a u D) = (((u.map fun x => |x|).sum:ℤ):ℝ)/(D:ℝ) := by
  rw [← l1_eq_size]
  rw [tsum_eq_sum (s:=Finset.Icc a (a+(u.length:ℤ)-1)) (fun j hj => by
    rw [gridSeq,gridIndex_zero (a:=a) (v:=u) hj,Int.cast_zero,zero_div,norm_zero])]
  simpa using gridSeq_norm_power_sum a u hD 1

end KAM.III.Profile.Certificate

