import KAM.I.FormalDegree
import KAM.I.FormalMomentumClosure

open scoped BigOperators
namespace KAM.I.Coeff

/-- Each stage is recovered from its unmarked and marked coordinates. -/
theorem Mask.coefficients_injective {R : Type*} [CommRing R] (n : ℕ)
    (x y : Jet R n) (h : ∀ S : Mask n, S.coefficient x=S.coefficient y) : x=y := by
  induction n with
  | zero => exact h .empty
  | succ n ih =>
    let a : TrivSqZeroExt (Jet R n) (Jet R n) := x
    let b : TrivSqZeroExt (Jet R n) (Jet R n) := y
    change a=b
    apply TrivSqZeroExt.ext
    · apply ih
      intro S
      exact h (.snoc S false)
    · apply ih
      intro S
      exact h (.snoc S true)

namespace Laurent

def RowVanishing (p : ℕ) (f : Modes (Jet ℂ n)) : Prop :=
  ∀ j : ℤ, Mask.Vanishing p (f.coeff j)

theorem rowVanishing_one {f : Modes (Jet ℂ n)} (h : body n f=0) :
    RowVanishing 1 f := by
  intro j
  apply Mask.vanishing_one_of_constant_zero
  have hj := congrArg (fun u : Modes ℂ => u.coeff j) h
  simpa only [scalarMap_coeff, bodyScalar_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] using hj

theorem RowVanishing.mul {a b : ℕ} {f g : Modes (Jet ℂ n)}
    (hf : RowVanishing a f) (hg : RowVanishing b g) : RowVanishing (a+b) (f*g) := by
  intro j S hS
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  change componentAddHom S (∑ i ∈ f.coeff.support, f.coeff i*g.coeff (-i+j)) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i _ => (hf i).mul (hg (-i+j)) S hS)

theorem RowVanishing.pow {f : Modes (Jet ℂ n)} (hf : RowVanishing 1 f) (p : ℕ) :
    RowVanishing p (f^p) := by
  induction p with
  | zero => intro j S hS; omega
  | succ p ih => rw [pow_succ]; exact ih.mul hf

theorem RowVanishing.eq_zero {f : Modes (Jet ℂ n)} (h : RowVanishing (n+1) f) : f=0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext j
  apply Mask.coefficients_injective n
  intro S
  rw [h j S (S.weight_le.trans_lt (Nat.lt_succ_self n)), AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply,S.coefficient_zero]

/-- The body ideal in the actual finite Fourier jet has nilpotence
order at most n+1, independently of Fourier support. -/
theorem body_zero_pow {f : Modes (Jet ℂ n)} (hf : body n f=0) : f^(n+1)=0 :=
  ((rowVanishing_one hf).pow (n+1)).eq_zero

end Laurent
end KAM.I.Coeff

