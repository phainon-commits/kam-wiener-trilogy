import KAM.I.FormalMaskZero
import KAM.I.FormalMaskScalars
import KAM.I.FormalFourier

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

/-- The component of a label monomial is supported on its physical
Fourier momentum, including when different labels carry the same mode. -/
def HasMomentum (k : Fin n → ℤ) (f : Modes (Jet ℂ n)) : Prop :=
  ∀ S : Mask n, ∀ j : ℤ, j ≠ S.momentum k → S.coefficient (f.coeff j)=0

def componentAddHom (S : Mask n) : Jet ℂ n →+ ℂ where
  toFun := S.coefficient
  map_zero' := S.coefficient_zero
  map_add' := S.coefficient_add

@[simp] theorem componentAddHom_apply (S : Mask n) (v : Jet ℂ n) :
    componentAddHom S v = S.coefficient v := rfl

theorem hasMomentum_zero (k : Fin n → ℤ) : HasMomentum k 0 := by
  intro S j _
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Mask.coefficient_zero]

theorem HasMomentum.add {k : Fin n → ℤ} {f g : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (hg : HasMomentum k g) : HasMomentum k (f+g) := by
  intro S j hj
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Mask.coefficient_add,
    hf S j hj, hg S j hj, add_zero]

theorem HasMomentum.mul {k : Fin n → ℤ} {f g : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (hg : HasMomentum k g) : HasMomentum k (f*g) := by
  intro S j hj
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  change componentAddHom S (∑ i ∈ f.coeff.support, f.coeff i*g.coeff (-i+j)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [componentAddHom_apply, S.coefficient_mul]
  apply S.splitProduct_zero
  intro T V h
  have hM := S.momentum_split h k
  by_cases hi : i=T.momentum k
  · have hzero : -i+j ≠ V.momentum k := by omega
    rw [hg V _ hzero, mul_zero]
  · rw [hf T _ hi, zero_mul]

theorem HasMomentum.embed_multiplier {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (s : ℤ → ℂ) :
    HasMomentum k (multiplier (fun j => embedScalar n (s j)) f) := by
  intro S j hj
  rw [multiplier_coeff, S.coefficient_scalar_mul, hf S j hj, mul_zero]

end KAM.I.Coeff.Laurent

