import KAM.I.FormalMomentumClosure
import KAM.I.FormalMaskBound

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

/-- A product only sees the first-factor rows attached to complementary
splits of the selected labels. -/
theorem product_row_zero_outside {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (g : Modes (Jet ℂ n))
    (S : Mask n) (i j : ℤ)
    (h : ∀ T V, (T,V) ∈ S.splits → i ≠ T.momentum k) :
    S.coefficient (f.coeff i*g.coeff (j-i))=0 := by
  rw [S.coefficient_mul]
  apply S.splitProduct_zero
  intro T V hTV
  rw [hf T i (h T V hTV),zero_mul]


/-- Uniform split estimates give a concrete coefficient bound for the
Laurent product. The number of candidate Fourier rows is bounded by the
number of label splits, independent of the ambient Fourier bandwidth. -/
theorem product_row_norm {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (g : Modes (Jet ℂ n))
    (S : Mask n) (j : ℤ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ T V, (T,V) ∈ S.splits → ∀ i : ℤ,
      ‖T.coefficient (f.coeff i)*V.coefficient (g.coeff (j-i))‖ ≤ B) :
    ‖S.coefficient ((f*g).coeff j)‖ ≤ (2 : ℝ)^(2*S.weight)*B := by
  classical
  let rows := (S.splits.map (fun p => p.1.momentum k)).toFinset
  let I := f.coeff.support.filter (· ∈ rows)
  let c := fun i : ℤ => S.coefficient (f.coeff i*g.coeff (j-i))
  have he : S.coefficient ((f*g).coeff j) = ∑ i ∈ I, c i := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    change componentAddHom S (∑ i ∈ f.coeff.support, f.coeff i*g.coeff (-i+j))=_
    rw [map_sum]
    simp only [componentAddHom_apply, neg_add_eq_sub]
    change (∑ i ∈ f.coeff.support, c i) = _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hi' : i ∉ rows := fun him => hn (Finset.mem_filter.mpr ⟨hi,him⟩)
    unfold c
    apply product_row_zero_outside hf g
    intro T V hv e
    apply hi'
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(T,V),hv,e.symm⟩)
  have hc : ∀ i, ‖c i‖ ≤ (2 : ℝ)^S.weight*B := by
    intro i
    unfold c
    rw [S.coefficient_mul]
    exact S.norm_splitProduct_le _ _ B (fun T V ht => h T V ht i)
  have hI : I.card ≤ 2^S.weight := by
    calc
      I.card ≤ rows.card := Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ (S.splits.map (fun p => p.1.momentum k)).length := List.toFinset_card_le _
      _ = _ := by rw [List.length_map,S.splits_length]
  rw [he]
  calc
    _ ≤ ∑ i ∈ I, ‖c i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ I, (2 : ℝ)^S.weight*B := Finset.sum_le_sum (fun i _ => hc i)
    _ = (I.card : ℝ)*((2 : ℝ)^S.weight*B) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ)^S.weight*((2 : ℝ)^S.weight*B) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ = _ := by rw [two_mul,pow_add,mul_assoc]

end KAM.I.Coeff.Laurent

