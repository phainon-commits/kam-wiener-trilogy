import KAM.I.FormalComposition
import KAM.I.FormalSolveAbstract

namespace KAM.I.Coeff.Laurent

variable {K : Type*} [CommRing K]

/-- Marked-mode correction with the algebraic implementation of both
first-difference inverses and the two constant adjustments. -/
noncomputable def markedSolution (aInv : Modes K) (aMeanInv : K)
    (bPlus bMinus : ℤ → K) (h g : Modes K) : Modes K :=
  normalizedMarkedVector mean (offZeroInverse bPlus) (offZeroInverse bMinus) aInv aMeanInv h g

set_option maxHeartbeats 25000 in
/-- Realization of the formally differentiated equation in the Laurent ring.
Both scalar obstructions are handled even for a coefficient ring with
nilpotents. -/
theorem markedSolution_spec (z : Character K)
    (bPlus bMinus : ℤ → K)
    (iPlus : ∀ k ≠ 0, (z.phase k-1)*bPlus k=1)
    (iMinus : ∀ k ≠ 0, (1-z.phase (-k))*bMinus k=1)
    (h hInv p aInv g : Modes K) (aMeanInv : K)
    (hunit : hInv*h=1) (hM : mean h=1) (ha : (h*z.shift h)*aInv=1)
    (hmeanUnit : aMeanInv*mean aInv=1)
    (hs : z.delta h = p*h) (hg : mean (h*g)=0) :
    mean (markedSolution aInv aMeanInv bPlus bMinus h g)=0 ∧
      z.jacobi p (markedSolution aInv aMeanInv bPlus bMinus h g)=g := by
  have iP : ∀ f : Modes K, z.plus (offZeroInverse bPlus f) = project mean f := by
    rw [z.plus_mul_symbol]
    exact multiplier_inv_project _ _ iPlus
  have iM : ∀ f : Modes K, z.minus (offZeroInverse bMinus f) = project mean f := by
    rw [z.minus_mul_symbol]
    exact multiplier_inv_project _ _ iMinus
  have cP : ∀ c : K, z.plus (algebraMap K (Modes K) c) = 0 := by
    rw [z.plus_mul_symbol]
    exact multiplier_constant _ (by simp [z.zero])
  have cM : ∀ c : K, z.minus (algebraMap K (Modes K) c) = 0 := by
    rw [z.minus_mul_symbol]
    exact multiplier_constant _ (by simp [z.zero])
  exact normalizedMarkedVector_spec (K := K) (R := Modes K)
    mean (z.jacobi p) z.plus z.minus (offZeroInverse bPlus) (offZeroInverse bMinus)
    iP iM cP cM h hInv g (h*z.shift h) aInv aMeanInv ha hmeanUnit hM hunit hg
    (fun w => z.flux_factor h p w hs)
/-- A valid nonzero marked wave has no missing zero Fourier row in its
derivative source. -/
theorem marked_source_has_mean_zero (a : K) (u : Modes K) (k : ℤ) (b : K)
    (c : ℕ → K) (ν : K) (N : ℕ) (hn : u^N=0)
    (hν : ν*(a*(k:K))=1) (hc : ∀ n, c (n+1)*(n+1 : K)=(a*(k:K))*c n) :
    mean ((1+derivative a u)*(AddMonoidAlgebra.single k b*jetExp c N u)) = 0 := by
  apply jet_marked_mean_zero (derivative a) mean (derivative_one a) (derivative_product a)
    (mean_derivative a) c (a*(k:K)) ν hν hc _ u
  · rw [derivative, multiplier_single, scalar_single, AddMonoidAlgebra.single_mul_single,
      zero_add]
  · exact hn

end KAM.I.Coeff.Laurent

