import KAM.I.FormalFourier
import KAM.I.CoeffJacobi

namespace KAM.I.Coeff.Laurent

variable {K : Type*} [CommRing K]

noncomputable def Character.plus (z : Character K) : Modes K →ₗ[K] Modes K :=
  z.shift - LinearMap.id

noncomputable def Character.minus (z : Character K) : Modes K →ₗ[K] Modes K :=
  LinearMap.id - z.backward.shift

noncomputable def Character.delta (z : Character K) : Modes K →ₗ[K] Modes K :=
  z.minus.comp z.plus

theorem Character.delta_apply (z : Character K) (u : Modes K) :
    z.delta u = z.shift u + z.backward.shift u - 2*u := by
  simp only [Character.delta, Character.minus, Character.plus, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub, z.backward_shift]
  ring

theorem Character.plus_mul_symbol (z : Character K) :
    z.plus = multiplier (fun k => z.phase k - 1) := by
  apply LinearMap.ext
  intro f
  apply AddMonoidAlgebra.coeff_injective
  ext k
  simp only [Character.plus, Character.shift, LinearMap.sub_apply, LinearMap.id_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, multiplier_coeff, sub_mul, one_mul]

theorem Character.minus_mul_symbol (z : Character K) :
    z.minus = multiplier (fun k => 1-z.phase (-k)) := by
  apply LinearMap.ext
  intro f
  apply AddMonoidAlgebra.coeff_injective
  ext k
  simp only [Character.minus, Character.shift, Character.backward, LinearMap.sub_apply,
    LinearMap.id_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, multiplier_coeff,
    sub_mul, one_mul]

noncomputable def multiplication (p : Modes K) : Modes K →ₗ[K] Modes K where
  toFun f := p*f
  map_add' f g := mul_add p f g
  map_smul' a f := by rw [mul_smul_comm]; rfl

noncomputable def Character.jacobi (z : Character K) (p : Modes K) :
    Modes K →ₗ[K] Modes K := z.delta - multiplication p

theorem Character.flux_factor (z : Character K) (h p w : Modes K)
    (kernel : z.delta h = p*h) :
    h*z.jacobi p (h*w) = z.minus ((h*z.shift h)*z.plus w) := by
  have hk : z.shift h + z.backward.shift h - 2*h - p*h = 0 := by
    rw [← z.delta_apply, kernel, sub_self]
  calc
    _ = jacobiWeighted h (z.shift h) (z.backward.shift h) p w
          (z.shift w) (z.backward.shift w) := by
      simp only [Character.jacobi, LinearMap.sub_apply, multiplication, LinearMap.coe_mk,
        AddHom.coe_mk, Character.delta_apply, Character.shift_mul, jacobiWeighted]
    _ = flux h (z.shift h) (z.backward.shift h) w (z.shift w) (z.backward.shift w) :=
      jacobi_factorization _ _ _ _ _ _ _ hk
    _ = _ := by
      simp only [Character.minus, Character.plus, LinearMap.sub_apply, LinearMap.id_apply,
        Character.shift_mul, map_sub, z.backward_shift, flux]
      ring

end KAM.I.Coeff.Laurent

