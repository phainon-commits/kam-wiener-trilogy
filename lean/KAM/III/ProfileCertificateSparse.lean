import KAM.III.ProfileCertificateCompute
import KAM.III.ProfileCertificateAnchor

/-! Sparse entry formulas for checking the integer factorization. -/
namespace KAM.III.Profile.Certificate

def position (i : ℕ) : ℕ := (vertex i+15).toNat

theorem position_cast {i : ℕ} (hi : i < 30) :
    (position i:ℤ) = vertex i+15 := by
  unfold position
  apply Int.toNat_of_nonneg
  unfold vertex
  split_ifs <;> omega

theorem position_lt {i : ℕ} (hi : i < 30) : position i < 32 := by
  have h := position_cast hi
  unfold vertex at h
  split_ifs at h <;> omega

theorem position_inj {i j : ℕ} (hi : i < 30) (hj : j < 30) (h : position i = position j) :
    i = j := by
  have hi' := position_cast hi
  have hj' := position_cast hj
  have h' : vertex i = vertex j := by omega
  have he := congrArg vertexIndex h'
  simpa only [index_of_vertex] using he

theorem edgeTerm_support_left {a b i j : ℕ} (hi : i < 30)
    (ha : a ≠ position i) (hb : b ≠ position i) : edgeTerm a b i j = 0 := by
  have hc := position_cast hi
  have h₁ : (a:ℤ)-15 ≠ vertex i := by omega
  have h₂ : (b:ℤ)-15 ≠ vertex i := by omega
  simp [edgeTerm,incidence,h₁,h₂]

theorem edgeTerm_support_right {a b i j : ℕ} (hj : j < 30)
    (ha : a ≠ position j) (hb : b ≠ position j) : edgeTerm a b i j = 0 := by
  have hc := position_cast hj
  have h₁ : (a:ℤ)-15 ≠ vertex j := by omega
  have h₂ : (b:ℤ)-15 ≠ vertex j := by omega
  by_cases h : a < b ∧ b-a ≤ 12 ∧ (a,b) ≠ (15,16)
  · simp [edgeTerm,incidence,h,h₁,h₂]
  · exact if_neg h

def formSparse (i j : ℕ) : ℚ :=
  if i=j then tally 32 (fun b => edgeTerm (position i) b i j+edgeTerm b (position i) i j)
  else edgeTerm (position i) (position j) i j + edgeTerm (position j) (position i) i j

theorem formSparse_eq {i j : ℕ} (hi : i < 30) (hj : j < 30) :
    formSparse i j = form i j := by
  classical
  rw [← formLoop_eq]
  let S := Finset.range 32
  let a := position i
  let b := position j
  have ha : a ∈ S := Finset.mem_range.mpr (position_lt hi)
  have hb : b ∈ S := Finset.mem_range.mpr (position_lt hj)
  by_cases h : i=j
  · subst j
    rw [formSparse,if_pos rfl,formLoop]
    simp_rw [tally_eq]
    change (∑ n ∈ S, (edgeTerm a n i i+edgeTerm n a i i)) = _
    have he (x y : ℕ) : edgeTerm x y i i =
        (if x=a then edgeTerm a y i i else 0)+(if y=a then edgeTerm x a i i else 0) := by
      by_cases hx : x=a <;> by_cases hy : y=a
      · subst x; subst y; simp [edgeTerm]
      · simp [hx,hy]
      · simp [hx,hy]
      · simp [hx,hy,edgeTerm_support_left hi hx hy]
    have hsum : (∑ x ∈ S, ∑ y ∈ S, edgeTerm x y i i) =
        ∑ x ∈ S, ∑ y ∈ S, ((if x=a then edgeTerm a y i i else 0)+
          (if y=a then edgeTerm x a i i else 0)) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => he x y))
    rw [hsum]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s:=S) (t:=S) (f:=fun x y =>
      if x=a then edgeTerm a y i i else 0)]
    simp only [Finset.sum_ite_eq',ha,if_true]
  · rw [formSparse,if_neg h,formLoop]
    simp_rw [tally_eq]
    change edgeTerm a b i j + edgeTerm b a i j = ∑ x ∈ S, ∑ y ∈ S, _
    have hab : a ≠ b := fun h' => h (position_inj hi hj h')
    have he (x y : ℕ) : edgeTerm x y i j =
        (if x=a then if y=b then edgeTerm a b i j else 0 else 0)+
        (if x=b then if y=a then edgeTerm b a i j else 0 else 0) := by
      by_cases hx : x=a
      · subst x
        by_cases hy : y=b
        · simp [hy,hab]
        · simp [hy,hab,edgeTerm_support_right hj hab hy]
      · by_cases hy : y=a
        · subst y
          by_cases hz : x=b
          · simp [hz,hab.symm]
          · simp [hx,hz,edgeTerm_support_right hj hz hab]
        · simp [hx,hy,edgeTerm_support_left hi hx hy]
    have hsum : (∑ x ∈ S, ∑ y ∈ S, edgeTerm x y i j) =
        ∑ x ∈ S, ∑ y ∈ S, ((if x=a then if y=b then edgeTerm a b i j else 0 else 0)+
          (if x=b then if y=a then edgeTerm b a i j else 0 else 0)) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => he x y))
    rw [hsum]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s:=S) (t:=S) (f:=fun x y =>
      if x=a then if y=b then edgeTerm a b i j else 0 else 0),
      Finset.sum_comm (s:=S) (t:=S) (f:=fun x y =>
      if x=b then if y=a then edgeTerm b a i j else 0 else 0)]
    simp only [Finset.sum_ite_eq',ha,hb,if_true]

end KAM.III.Profile.Certificate

