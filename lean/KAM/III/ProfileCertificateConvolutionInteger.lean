import KAM.III.ProfileCertificateGridPoly

/-! Exact integer computation of a coefficient before rounding. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

def convolutionInteger (a b j : ℤ) (v u : List ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc b (b+(u.length:ℤ)-1), gridIndex b u i*gridIndex a v (j-i)

theorem convolution_integer (a b j : ℤ) (v u : List ℤ) {D E : ℕ}
    (_hD : 0 < D) (_hE : 0 < E) :
    conv (gridSeq a v D) (gridSeq b u E) j =
      ((convolutionInteger a b j v u:ℂ)/((D*E:ℕ):ℂ)) := by
  rw [conv_comm,conv,tsum_eq_sum (s:=Finset.Icc b (b+(u.length:ℤ)-1)) (fun i hi => ?_)]
  · unfold convolutionInteger gridSeq
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [div_mul_div_comm,mul_comm (E:ℂ)])
  · unfold gridSeq
    rw [gridIndex_zero hi,Int.cast_zero,zero_div,zero_mul]

theorem convolution_integer_support {a b j : ℤ} (v u : List ℤ)
    (h : j ∉ Finset.Icc (a+b) (a+b+(v.length:ℤ)+(u.length:ℤ)-2)) :
    convolutionInteger a b j v u = 0 := by
  unfold convolutionInteger
  apply Finset.sum_eq_zero
  intro i hi
  have hs := Finset.mem_Icc.mp hi
  have hh : j-i ∉ Finset.Icc a (a+(v.length:ℤ)-1) := by
    intro h'
    have h₁ := Finset.mem_Icc.mp h'
    exact h (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [gridIndex_zero hh,mul_zero]

theorem rounded_integer_residual {a b : ℤ} (v u w : List ℤ) {D E : ℕ}
    (hD : 0 < D) (hE : 0 < E) {S : Finset ℤ}
    (hS₁ : Finset.Icc (a+b) (a+b+(v.length:ℤ)+(u.length:ℤ)-2) ⊆ S)
    (hS₂ : Finset.Icc (a+b) (a+b+(w.length:ℤ)-1) ⊆ S)
    (hcheck : ∀ j ∈ S,
      2*|gridIndex (a+b) w j*(E:ℤ)-convolutionInteger a b j v u| ≤ E) :
    size 0 (gridSeq (a+b) w D-conv (gridSeq a v D) (gridSeq b u E)) ≤
      (S.card:ℝ)/(2*D) := by
  let q := gridSeq (a+b) w D-conv (gridSeq a v D) (gridSeq b u E)
  have hD' : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hE' : (E:ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have he (j : ℤ) : gridSeq (a+b) w D j =
      ((gridIndex (a+b) w j*(E:ℤ):ℤ):ℂ)/((D*E:ℕ):ℂ) := by
    unfold gridSeq
    push_cast
    field_simp [hD',hE']
  have hin (j) (hj : j ∈ S) : ‖q j‖ ≤ 1/(2*(D:ℝ)) := by
    unfold q
    rw [Pi.sub_apply,he,convolution_integer a b j v u hD hE]
    have hcast : (2:ℝ)*|((gridIndex (a+b) w j*(E:ℤ)-convolutionInteger a b j v u:ℤ):ℝ)| ≤ E :=
      by exact_mod_cast hcheck j hj
    have hEE : 0 < D*E := Nat.mul_pos hD hE
    apply grid_distance hEE
    push_cast at hcast ⊢
    have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
    have hiden : 1/(2*(D:ℝ))*((D:ℝ)*(E:ℝ)) = (E:ℝ)/2 := by field_simp
    rw [hiden]
    linarith
  have hout (j) (hj : j ∉ S) : q j = 0 := by
    unfold q
    rw [Pi.sub_apply,he,convolution_integer a b j v u hD hE,
      gridIndex_zero (fun h => hj (hS₂ h)),convolution_integer_support v u (fun h => hj (hS₁ h))]
    simp
  exact (wiener_bound_of_finite q S hin hout).trans_eq (by ring)

end KAM.III.Profile.Certificate

