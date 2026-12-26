import KAM.III.CellField

/-! Keep the real parts until the cell sum and the common fast integral have both been taken. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

private theorem balance {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖^2 ≤ (s.card:ℝ)*(∑ i ∈ s, ‖a i‖^2) := by
  have hn := norm_sum_le s a
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖a i‖)
  simpa using h

theorem shifted_cells_real {ι : Type*} {a : ℤ → ℂ} {S T : Finset ℤ}
    (J : ι → ℤ) (I : Finset ι) (ha : ∀ i ∉ S, a i = 0)
    (hT : ∀ k ∈ I, S.map (shiftEmbedding (J k)) ⊆ T) :
    (I.card:ℝ)^2*‖∑ j ∈ S, a j‖^2 ≤
      (T.card:ℝ)*(∑ k ∈ I, ∑ l ∈ I, (cellCorrelation a S (J k-J l)).re) := by
  let b := fun i => ∑ k ∈ I, a (i+J k)
  have hsum : ∑ i ∈ T, b i = (I.card:ℂ)*(∑ j ∈ S, a j) := by
    unfold b
    rw [sum_comm]
    rw [show (∑ k ∈ I, ∑ i ∈ T, a (i+J k)) = ∑ _ ∈ I, ∑ j ∈ S, a j from
      sum_congr rfl (fun k hk => sum_shifted_cells (J k) ha (hT k hk))]
    simp [nsmul_eq_mul]
  have hsq : ‖∑ i ∈ T, b i‖^2 = (I.card:ℝ)^2*‖∑ j ∈ S, a j‖^2 := by
    rw [hsum,norm_mul,norm_natCast,mul_pow]
  have hdiag (i : ℤ) : ‖b i‖^2 =
      ∑ k ∈ I, ∑ l ∈ I, (a (i+J k)*conj (a (i+J l))).re := by
    have h : (b i*conj (b i)).re = ‖b i‖^2 := by rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    rw [← h]
    unfold b
    rw [map_sum]
    simp only [sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
  rw [← hsq]
  refine (balance T b).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp_rw [hdiag]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [sum_comm]
  refine sum_le_sum fun l hl => ?_
  rw [← Complex.re_sum,sum_shifted_correlation (J k) (J l) ha (hT l hl)]





variable {S : Finset ℤ} {A : ℤ → ℝ → ℂ}

def lag (S : Finset ℤ) (A : ℤ → ℝ → ℂ) (ν : ℤ) (x : ℝ) :=
  cellCorrelation (fun i => A i x) S ν

theorem lag_field (ha : ∀ i, Field (A i)) (S : Finset ℤ) (ν : ℤ) :
    Field (lag S A ν) :=
  Field.total (J:=S) (f:=fun j x => A (j+ν) x*conj (A j x))
    (fun j _ => (ha _).product (ha j).conjugate)

theorem lag_symm (hs : ∀ i ∉ S, ∀ x, A i x = 0) (ν : ℤ) (x : ℝ) :
    lag S A (-ν) x = conj (lag S A ν x) := by
  let a := fun i => A i x
  let T := S ∪ S.map (shiftEmbedding ν)
  have ha : ∀ i ∉ S, a i = 0 := fun i hi => hs i hi x
  have h₁ : S.map (shiftEmbedding ν) ⊆ T := subset_union_right
  have h₂ : S.map (shiftEmbedding 0) ⊆ T := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change j-0 ∈ T
    rw [sub_zero]
    exact mem_union_left _ hj
  change cellCorrelation a S (-ν) = conj (cellCorrelation a S ν)
  have hu := sum_shifted_correlation 0 ν ha h₁
  have hv := sum_shifted_correlation ν 0 ha h₂
  rw [zero_sub] at hu
  rw [sub_zero] at hv
  rw [← hu,← hv,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul,starRingEnd_self_apply,mul_comm]

end KAM.III.Cells
