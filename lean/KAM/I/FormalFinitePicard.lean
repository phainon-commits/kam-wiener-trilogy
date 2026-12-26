import KAM.I.FormalMarkedStep

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

/-- The actual Fourier Picard step for a finitely supported force in
the square-zero coefficient ring. -/
noncomputable def finitePicard (z : ℂˣ) (a : ℂ) (F : Finset ℤ)
    (g : ℤ → Jet ℂ n) (u : Modes (Jet ℂ n)) : Modes (Jet ℂ n) :=
  multiplier (fun j => embedScalar n (forwardSymbol z j*backwardSymbol z j))
    (∑ q ∈ F, AddMonoidAlgebra.single q (g q) *
      jetExp (expCoefficients (embedScalar n) (a*(q : ℂ))) (n+1) u)

end KAM.I.Coeff.Laurent
