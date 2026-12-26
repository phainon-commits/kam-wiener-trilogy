import KAM.III.ProfileCertificateEdges

/-! Eliminate the two anchored coordinates exactly. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def vertexIndex (j : ℤ) : ℕ :=
  if j < 0 then 2*(j.natAbs-1) else 2*((j-2).toNat)+1

theorem index_of_vertex (i : ℕ) : vertexIndex (vertex i) = i := by
  unfold vertex vertexIndex
  split_ifs <;> omega

theorem vertex_of_index {j : ℤ} (h : j ≠ 0) (h' : j ≠ 1) :
    vertex (vertexIndex j) = j := by
  unfold vertexIndex vertex
  split_ifs <;> omega

theorem index_range {j : ℤ} (hl : -15 ≤ j) (hu : j ≤ 16) (_h : j ≠ 0) (_h' : j ≠ 1) :
    vertexIndex j < 30 := by
  unfold vertexIndex
  split_ifs <;> omega

theorem vertex_ne_zero (i : ℕ) : vertex i ≠ 0 := by
  unfold vertex
  split_ifs <;> omega

theorem vertex_ne_one (i : ℕ) : vertex i ≠ 1 := by
  unfold vertex
  split_ifs <;> omega

theorem pairs_first_bounds {v : ℤ × ℤ} (hv : v ∈ pairs) : -15 ≤ v.1 ∧ v.1 ≤ 16 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hi,_⟩ := Finset.mem_filter.mp hi
  have h := Finset.mem_range.mp (Finset.mem_product.mp hi).1
  norm_num
  omega

theorem pairs_second_bounds {v : ℤ × ℤ} (hv : v ∈ pairs) : -15 ≤ v.2 ∧ v.2 ≤ 16 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hi,_⟩ := Finset.mem_filter.mp hi
  have h := Finset.mem_range.mp (Finset.mem_product.mp hi).2
  norm_num
  omega

theorem vertex_sum (u : ℤ → ℂ) (h₀ : u 0 = 0) (h₁ : u 1 = 0) {j : ℤ}
    (hl : -15 ≤ j) (hu : j ≤ 16) :
    (∑ i ∈ Finset.range 30, if j=vertex i then u (vertex i) else 0) = u j := by
  by_cases h0 : j=0
  · subst j
    simp [h₀,show ∀ i, (0:ℤ) ≠ vertex i from fun i => (vertex_ne_zero i).symm]
  by_cases h1 : j=1
  · subst j
    simp [h₁,show ∀ i, (1:ℤ) ≠ vertex i from fun i => (vertex_ne_one i).symm]
  have h (i : ℕ) : j = vertex i ↔ i = vertexIndex j := by
    constructor
    · intro he
      rw [he,index_of_vertex]
    · intro he
      rw [he,vertex_of_index h0 h1]
  simp_rw [h]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (index_range hl hu h0 h1)),
    vertex_of_index h0 h1]

theorem incidence_sum (u : ℤ → ℂ) (h₀ : u 0 = 0) (h₁ : u 1 = 0)
    {v : ℤ × ℤ} (hv : v ∈ pairs) :
    (∑ i ∈ Finset.range 30, (incidence v i:ℂ)*u (vertex i)) = u v.1-u v.2 := by
  unfold incidence
  push_cast
  simp only [apply_ite (fun q : ℚ => (q:ℂ)),Rat.cast_zero,Rat.cast_one,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib]
  rw [vertex_sum u h₀ h₁ (pairs_first_bounds hv).1 (pairs_first_bounds hv).2,
    vertex_sum u h₀ h₁ (pairs_second_bounds hv).1 (pairs_second_bounds hv).2]

theorem anchored_finite_edges (hp : ∀ x, 0 ≤ quadratic 30 (fun i j => (form i j:ℝ)) x)
    (u : ℤ → ℂ) (h₀ : u 0 = 0) (h₁ : u 1 = 0) :
    0 ≤ ∑ v ∈ pairs, actualEdge v.1 v.2*‖u v.1-u v.2‖^2 := by
  refine (actual_form_nonneg hp (fun i => u (vertex i))).trans_eq ?_
  exact Finset.sum_congr rfl (fun v hv => by rw [incidence_sum u h₀ h₁ hv])

end KAM.III.Profile.Certificate


