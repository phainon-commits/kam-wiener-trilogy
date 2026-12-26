import KAM.III.ProfileCertificateVerify

/-! Soundness of checking the factorization by its lower triangular entries. -/
noncomputable section
namespace KAM.III.Profile.Certificate

theorem form_positive_of_factor
    (hrows : ∀ i < 30, rowValid i = true)
    (hpivots : ∀ i < 30, pivotValid i = true) (x : ℕ → ℝ) :
    0 ≤ quadratic 30 (fun i j => (form i j:ℝ)) x := by
  let S := Finset.range 30
  let G : ℝ := grid
  let L := fun i k => (factor i k:ℝ)*x i
  let D := fun k => (denominator k:ℝ)⁻¹
  have hG : 0 < G := by norm_num [G,grid]
  have hD (k : ℕ) (hk : k ∈ S) : 0 ≤ D k := by
    apply inv_nonneg.mpr
    exact_mod_cast (pivotValid_sound (hpivots k (Finset.mem_range.mp hk))).1.le
  have hfactor (i j : ℕ) (hi : i < 30) (hj : j < 30) :
      reconstruction i j = (grid:ℚ)*form i j := by
    rcases le_total j i with h|h
    · rw [← formSparse_eq hi hj]
      exact rowValid_sound h (hrows i hi)
    · rw [reconstruction_symm,form_symmetric,← formSparse_eq hj hi]
      exact rowValid_sound h (hrows j hj)
  have hsum (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) :
      (G*(form i j:ℝ))*x i*x j = ∑ k ∈ S, D k*L i k*L j k := by
    have he := hfactor i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    rw [reconstruction_full (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)] at he
    have he' := congrArg (fun q : ℚ => (q:ℝ)) he
    push_cast at he'
    change (∑ k ∈ S, (factorEntry i j k:ℝ)) = G*(form i j:ℝ) at he'
    rw [← he',Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      unfold factorEntry D L
      push_cast
      simp only [div_eq_mul_inv]
      ring
  have hquad : G*quadratic 30 (fun i j => (form i j:ℝ)) x =
      ∑ k ∈ S, D k*(∑ i ∈ S, L i k)^2 := by
    unfold quadratic
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hmove : ∀ i ∈ S, ∀ j ∈ S, G*((form i j:ℝ)*x i*x j) =
        ∑ k ∈ S, D k*L i k*L j k := by
      intro i hi j hj
      rw [← hsum i j hi hj]
      ring
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hmove i hi j hj))]
    have he (i k : ℕ) :
        (∑ j ∈ S, D k*L i k*L j k) = D k*L i k*(∑ j ∈ S, L j k) := by
      rw [Finset.mul_sum]
    have he' (k : ℕ) :
        (∑ i ∈ S, D k*L i k*(∑ j ∈ S, L j k)) = D k*(∑ i ∈ S, L i k)^2 := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      ring
    simp_rw [Finset.sum_comm (s:=S) (t:=S) (f:=fun j k =>
      D k*L _ k*L j k),he]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => he' k)
  apply nonneg_of_mul_nonneg_right _ hG
  rw [hquad]
  exact Finset.sum_nonneg (fun k hk => mul_nonneg (hD k hk) (sq_nonneg _))

end KAM.III.Profile.Certificate

