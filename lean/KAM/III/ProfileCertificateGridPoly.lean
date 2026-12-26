import KAM.III.ProfileCertificateRounded

/-! Finite grid sequences and a coefficientwise residual bound. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

def gridIndex (a : ℤ) (v : List ℤ) (j : ℤ) : ℤ :=
  if a ≤ j then v[(j-a).toNat]?.getD 0 else 0

def gridSeq (a : ℤ) (v : List ℤ) (den : ℕ) : Seq :=
  fun j => (gridIndex a v j:ℂ)/(den:ℂ)

theorem gridIndex_zero {a j : ℤ} {v : List ℤ}
    (h : j ∉ Finset.Icc a (a+(v.length:ℤ)-1)) : gridIndex a v j = 0 := by
  unfold gridIndex
  by_cases hj : a ≤ j
  · rw [if_pos hj]
    have hb : v.length ≤ (j-a).toNat := by
      simp only [Finset.mem_Icc] at h
      omega
    simp [List.getElem?_eq_none hb]
  · rw [if_neg hj]

theorem gridSeq_mem (a : ℤ) (v : List ℤ) (den : ℕ) : Mem 0 (gridSeq a v den) := by
  apply summable_of_ne_finset_zero (s:=Finset.Icc a (a+(v.length:ℤ)-1))
  intro j hj
  simp [KAM.I.Strip.mass,gridSeq,gridIndex_zero hj]

theorem wiener_bound_of_finite (f : Seq) (S : Finset ℤ) {E : ℝ}
    (h : ∀ j ∈ S, ‖f j‖ ≤ E) (hS : ∀ j ∉ S, f j = 0) :
    size 0 f ≤ (S.card:ℝ)*E := by
  rw [← l1_eq_size,tsum_eq_sum (s:=S) (fun j hj => by rw [hS j hj,norm_zero])]
  exact (Finset.sum_le_sum h).trans_eq (by simp)

theorem grid_distance {i j : ℤ} {D : ℕ} (hD : 0 < D) {E : ℝ}
    (h : |((i-j:ℤ):ℝ)| ≤ E*(D:ℝ)) :
    ‖((i:ℂ)/(D:ℂ))-((j:ℂ)/(D:ℂ))‖ ≤ E := by
  rw [← sub_div,norm_div,← Int.cast_sub,Complex.norm_intCast,
    Complex.norm_natCast]
  exact (div_le_iff₀ (by exact_mod_cast hD : (0:ℝ) < D)).2 h

end KAM.III.Profile.Certificate
