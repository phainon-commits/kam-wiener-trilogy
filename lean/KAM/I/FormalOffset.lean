import KAM.I.FormalWeights

namespace KAM.I.Coeff.Laurent

/-- A Laurent column carrying an extra marked frequency m. -/
def HasOffset (k : Fin n → ℤ) (m : ℤ) (f : Modes (Jet ℂ n)) : Prop :=
  ∀ S : Mask n, ∀ j : ℤ, j ≠ m+S.momentum k → S.coefficient (f.coeff j)=0

theorem HasOffset.mul {k : Fin n → ℤ} {m l : ℤ} {f g : Modes (Jet ℂ n)}
    (hf : HasOffset k m f) (hg : HasOffset k l g) : HasOffset k (m+l) (f*g) := by
  intro S j hj
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  change componentAddHom S (∑ i ∈ f.coeff.support, f.coeff i*g.coeff (-i+j)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [componentAddHom_apply,S.coefficient_mul]
  apply S.splitProduct_zero
  intro T V h
  have hM := S.momentum_split h k
  by_cases hi : i=m+T.momentum k
  · have hzero : -i+j ≠ l+V.momentum k := by omega
    rw [hg V _ hzero,mul_zero]
  · rw [hf T _ hi,zero_mul]

theorem HasMomentum.offset_zero {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) : HasOffset k 0 f := by
  intro S j hj
  exact hf S j (by simpa using hj)

theorem HasOffset.embed_multiplier {k : Fin n → ℤ} {m : ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasOffset k m f) (s : ℤ → ℂ) :
    HasOffset k m (multiplier (fun j => embedScalar n (s j)) f) := by
  intro S j hj
  rw [multiplier_coeff,S.coefficient_scalar_mul,hf S j hj,mul_zero]

theorem HasOffset.mean_mode {k : Fin n → ℤ} {m : ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasOffset k m f) :
    HasOffset k m (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (mean f)) := by
  intro S j hj
  rw [scalar_single, AddMonoidAlgebra.coeff_single]
  by_cases hj0 : j=0
  · subst j
    rw [Finsupp.single_eq_same,mean_apply]
    exact hf S 0 hj
  · rw [Finsupp.single_eq_of_ne hj0,S.coefficient_zero]

theorem HasOffset.multiplier_budget {k : Fin n → ℤ} {m : ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasOffset k m f) (w : Fin n → ℝ) (C D : ℝ)
    (hC : WeightedRows w C f) (hD : 0 ≤ D)
    (s : ℤ → ℂ) (hs : ∀ S : Mask n, ‖s (m+S.momentum k)‖ ≤ D) :
    WeightedRows w (D*C) (multiplier (fun j => embedScalar n (s j)) f) := by
  intro S j
  rw [multiplier_coeff,S.coefficient_scalar_mul,norm_mul,mul_assoc]
  by_cases hj : j=m+S.momentum k
  · rw [hj]
    exact mul_le_mul (hs S) (hC S _) (norm_nonneg _) hD
  · rw [hf S j hj,norm_zero,mul_zero]
    exact mul_nonneg hD ((norm_nonneg _).trans (hC S j))


theorem WeightedRows.add {w : Fin n → ℝ} {A B : ℝ} {f g : Modes (Jet ℂ n)}
    (hf : WeightedRows w A f) (hg : WeightedRows w B g) : WeightedRows w (A+B) (f+g) := by
  intro S j
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Mask.coefficient_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf S j) (hg S j))

theorem WeightedRows.neg {w : Fin n → ℝ} {A : ℝ} {f : Modes (Jet ℂ n)}
    (hf : WeightedRows w A f) : WeightedRows w A (-f) := by
  intro S j
  simpa only [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,Mask.coefficient_neg,norm_neg] using hf S j

theorem HasOffset.add {k : Fin n → ℤ} {m : ℤ} {f g : Modes (Jet ℂ n)}
    (hf : HasOffset k m f) (hg : HasOffset k m g) : HasOffset k m (f+g) := by
  intro S j hj
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Mask.coefficient_add,hf S j hj,hg S j hj,add_zero]

theorem HasOffset.neg {k : Fin n → ℤ} {m : ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasOffset k m f) : HasOffset k m (-f) := by
  intro S j hj
  simp only [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,Mask.coefficient_neg,hf S j hj,neg_zero]

theorem WeightedRows.mean_mode {w : Fin n → ℝ} {A : ℝ} {f : Modes (Jet ℂ n)}
    (hf : WeightedRows w A f) : WeightedRows w A (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (mean f)) := by
  intro S j
  rw [scalar_single,AddMonoidAlgebra.coeff_single]
  by_cases h : j=0
  · subst j
    simpa only [Finsupp.single_eq_same,mean_apply] using hf S 0
  · rw [Finsupp.single_eq_of_ne h,S.coefficient_zero,norm_zero]
    exact (norm_nonneg _).trans (hf S j)

end KAM.I.Coeff.Laurent

